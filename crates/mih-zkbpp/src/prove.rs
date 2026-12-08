//! The prover.
//!
//! One call, no moves. Phase 1 split the prover into `commit` and `respond` and
//! used the type system to stop the two from happening in the wrong order,
//! because the whole soundness argument rested on the commitments being fixed
//! before the challenge existed. Here that ordering is not enforced, it is
//! arithmetic: the challenge is a hash of the commitments, so there is no state
//! in which the prover knows the challenge and can still choose them.
//!
//! The shape of the function says it. A `Committed` value cannot exist, because
//! there is nothing to wait for.
//!
//! # The order of work
//!
//! Every repetition is run first, to the point where its commitments and output
//! shares exist. Only then is the challenge derived, over all repetitions at
//! once, and only then does the prover decide what to open. Running them one at
//! a time and opening as it goes would be wrong in a way that is easy to miss:
//! the challenge for repetition 0 depends on the commitments of repetition 218.
//!
//! # Randomness
//!
//! One `Prg`, as in Phase 1, and nothing from the operating system. Proofs are
//! reproducible and failures debuggable. The seed must be fresh per proof, and
//! here the reason is sharper than before: two proofs of the same statement from
//! the same stream are byte-identical, and two proofs of *different* statements
//! from the same stream share their seeds while the hash gives them different
//! challenges, which between them opens all three views of some repetition.

use mih_circuit::Circuit;
use mih_core::{Position, Prg, Seed};
use mih_zkboo::decompose::{execute, DecomposeError, Tapes};
use mih_zkboo::params::{Parameters, PARTIES};
use mih_zkboo::share::Sharing;

use crate::challenge;
use crate::proof::{Proof, Round};
use crate::share::{auxiliary_is_opened, PartyRandomness, SeededSharing};
use crate::view::{prover_views, Binding, Opened};

/// Why a proof could not be produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The witness did not match the circuit's arity.
    WitnessLength { expected: u32, got: usize },
    /// The decomposition could not run.
    Decompose(DecomposeError),
}

impl From<DecomposeError> for ProveError {
    fn from(error: DecomposeError) -> Self {
        ProveError::Decompose(error)
    }
}

impl core::fmt::Display for ProveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProveError::WitnessLength { expected, got } => {
                write!(f, "circuit expects {expected} witness bits, got {got}")
            }
            ProveError::Decompose(error) => write!(f, "{error}"),
        }
    }
}

/// One repetition, run but not yet opened.
struct RoundState {
    seeds: [Seed; PARTIES],
    auxiliary: Vec<bool>,
    and_outputs: [Vec<bool>; PARTIES],
    binding: Binding,
}

/// A prover bound to one circuit and one parameter set.
#[derive(Clone, Copy, Debug)]
pub struct Prover<'a> {
    circuit: &'a Circuit,
    parameters: Parameters,
}

impl<'a> Prover<'a> {
    pub fn new(circuit: &'a Circuit, parameters: Parameters) -> Self {
        Prover {
            circuit,
            parameters,
        }
    }

    pub fn parameters(&self) -> Parameters {
        self.parameters
    }

    /// Produce a non-interactive proof that the circuit maps `witness` to
    /// something, and that the prover knows the witness.
    ///
    /// `prg` must be freshly seeded for every proof.
    pub fn prove(&self, witness: &[bool], prg: &mut Prg) -> Result<Proof, ProveError> {
        if witness.len() != self.circuit.arity() as usize {
            return Err(ProveError::WitnessLength {
                expected: self.circuit.arity(),
                got: witness.len(),
            });
        }
        let and_gates = self.circuit.and_gates() as usize;
        let repetitions = self.parameters.repetitions() as usize;

        let mut states = Vec::with_capacity(repetitions);
        let mut output = None;

        for repetition in 0..repetitions {
            let seeds: [Seed; PARTIES] = [prg.next_seed(), prg.next_seed(), prg.next_seed()];
            let sharing = SeededSharing::split(witness, &seeds, and_gates);
            let tapes = Tapes::from_bits([
                PartyRandomness::expand(&seeds[0], 0, and_gates, witness.len()).tape,
                PartyRandomness::expand(&seeds[1], 1, and_gates, witness.len()).tape,
                PartyRandomness::expand(&seeds[2], 2, and_gates, witness.len()).tape,
            ]);
            // The decomposition is Phase 1's, unchanged. Only the sharing that
            // feeds it and the transmission that follows it are different.
            let zkboo_sharing = Sharing::from_shares([
                sharing.share(0).to_vec(),
                sharing.share(1).to_vec(),
                sharing.share(2).to_vec(),
            ]);
            let execution = execute(self.circuit, &zkboo_sharing, &tapes)?;
            let views = prover_views(&sharing, &seeds, &execution);

            let commitments = [0usize, 1, 2].map(|party| {
                views[party].commit(Position {
                    repetition: repetition as u32,
                    party: party as u32,
                })
            });
            let output_shares = [
                execution.output_share(0).to_vec(),
                execution.output_share(1).to_vec(),
                execution.output_share(2).to_vec(),
            ];
            let and_outputs = [
                execution.and_outputs(0).to_vec(),
                execution.and_outputs(1).to_vec(),
                execution.and_outputs(2).to_vec(),
            ];

            let reconstructed = execution.output();
            match &output {
                None => output = Some(reconstructed),
                Some(previous) => debug_assert_eq!(
                    previous, &reconstructed,
                    "repetitions disagreed about the circuit output"
                ),
            }

            states.push(RoundState {
                seeds,
                auxiliary: sharing.auxiliary().to_vec(),
                and_outputs,
                binding: Binding {
                    output_shares,
                    commitments,
                },
            });
        }

        let output = output.unwrap_or_default();

        // Every repetition is in hand before any challenge exists. This is the
        // step that replaces Phase 1's second move.
        let bindings: Vec<Binding> = states.iter().map(|s| s.binding.clone()).collect();
        let challenges = challenge::derive(self.circuit, &output, &bindings);

        let rounds = states
            .into_iter()
            .zip(challenges)
            .map(|(state, challenge)| {
                let parties = Opened::parties(challenge);
                let sealed = Opened::sealed_party(challenge);
                Round {
                    challenge,
                    opened: Opened {
                        seeds: [state.seeds[parties[0]], state.seeds[parties[1]]],
                        auxiliary: if auxiliary_is_opened(challenge) {
                            Some(state.auxiliary)
                        } else {
                            None
                        },
                        second_and_outputs: state.and_outputs[parties[1]].clone(),
                        sealed_commitment: state.binding.commitments[sealed],
                    },
                }
            })
            .collect();

        Ok(Proof::new(output, rounds))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::ProofShape;
    use mih_circuit::CircuitBuilder;
    use mih_core::SEED_LEN;

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(8);
        let mut acc = b.and(inputs[0], inputs[1]);
        for input in inputs.iter().skip(2) {
            let t = b.and(acc, *input);
            acc = b.xor(t, *input);
            acc = b.and(acc, inputs[0]);
        }
        b.output(acc);
        let n = b.not(acc);
        b.output(n);
        b.build()
    }

    fn witness(byte: u8) -> Vec<bool> {
        (0..8).map(|i| (byte >> i) & 1 == 1).collect()
    }

    fn params() -> Parameters {
        Parameters::with_repetitions(8, 14)
    }

    // What a prover can be held to on its own. Whether a proof is *correct* is
    // not one of those things: there is no intermediate state to inspect, and
    // the only honest judge is a verifier. Those tests live next door.

    #[test]
    fn the_claimed_output_is_the_circuit_output() {
        let c = circuit();
        for byte in [0u8, 1, 0x5a, 0xff] {
            let w = witness(byte);
            let proof = Prover::new(&c, params()).prove(&w, &mut prg(1)).unwrap();
            assert_eq!(proof.output(), c.evaluate(&w).unwrap());
        }
    }

    #[test]
    fn the_proof_has_the_shape_its_parameters_demand() {
        let c = circuit();
        let p = params();
        let proof = Prover::new(&c, p).prove(&witness(3), &mut prg(2)).unwrap();
        proof.check_shape(ProofShape::new(&c, p)).unwrap();
        assert_eq!(proof.repetitions(), 14);
    }

    #[test]
    fn the_auxiliary_share_is_attached_exactly_where_the_challenge_opens_it() {
        // The prover's one real decision after the challenge arrives.
        let c = circuit();
        let proof = Prover::new(&c, params())
            .prove(&witness(0x3c), &mut prg(3))
            .unwrap();
        for round in proof.rounds() {
            assert_eq!(
                round.opened.auxiliary.is_some(),
                auxiliary_is_opened(round.challenge)
            );
        }
    }

    #[test]
    fn the_opened_seeds_belong_to_the_pair_the_challenge_names() {
        let c = circuit();
        let p = params();
        let w = witness(0x19);
        let proof = Prover::new(&c, p).prove(&w, &mut prg(4)).unwrap();
        // Reproduce the prover's seed stream and check the selection.
        let mut stream = prg(4);
        for round in proof.rounds() {
            let seeds: [Seed; PARTIES] =
                [stream.next_seed(), stream.next_seed(), stream.next_seed()];
            let parties = Opened::parties(round.challenge);
            assert_eq!(round.opened.seeds[0], seeds[parties[0]]);
            assert_eq!(round.opened.seeds[1], seeds[parties[1]]);
            // And the sealed seed never leaves.
            let sealed = Opened::sealed_party(round.challenge);
            assert_ne!(round.opened.seeds[0], seeds[sealed]);
            assert_ne!(round.opened.seeds[1], seeds[sealed]);
        }
    }

    #[test]
    fn every_repetition_uses_fresh_seeds() {
        // Two repetitions sharing a seed would let one challenge's opening
        // unlock the other's sealed view.
        let c = circuit();
        let proof = Prover::new(&c, params())
            .prove(&witness(0x27), &mut prg(5))
            .unwrap();
        let mut seen = Vec::new();
        for round in proof.rounds() {
            for seed in &round.opened.seeds {
                assert!(!seen.contains(seed), "a seed was reused across repetitions");
                seen.push(*seed);
            }
        }
    }

    #[test]
    fn proving_is_deterministic_in_the_seed() {
        let c = circuit();
        let w = witness(0x44);
        let a = Prover::new(&c, params()).prove(&w, &mut prg(6)).unwrap();
        let b = Prover::new(&c, params()).prove(&w, &mut prg(6)).unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn a_fresh_stream_gives_a_different_proof_of_the_same_statement() {
        let c = circuit();
        let w = witness(0x44);
        let a = Prover::new(&c, params()).prove(&w, &mut prg(7)).unwrap();
        let b = Prover::new(&c, params()).prove(&w, &mut prg(8)).unwrap();
        assert_ne!(a, b);
        assert_eq!(a.output(), b.output());
    }

    #[test]
    fn a_witness_of_the_wrong_length_is_refused() {
        let c = circuit();
        assert_eq!(
            Prover::new(&c, params())
                .prove(&[true, false], &mut prg(9))
                .unwrap_err(),
            ProveError::WitnessLength {
                expected: 8,
                got: 2
            }
        );
    }
}
