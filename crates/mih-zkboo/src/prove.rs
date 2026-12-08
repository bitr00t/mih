//! The prover.
//!
//! Three moves, and the type system is used to enforce their order. Calling
//! [`Prover::commit`] runs the decomposition and hands back the commitments,
//! consuming nothing; the challenges can only be supplied afterwards, to
//! [`Committed::respond`]. There is no way to reach a [`Proof`] without having
//! produced commitments first.
//!
//! That is not decoration. The entire soundness argument rests on the
//! commitments being fixed before the challenge is known: a prover who learns
//! the challenge first simply arranges for the two views it will have to open to
//! be consistent with each other and lets the third contain nonsense. Phase 1 is
//! interactive, so the ordering lives in the API; Phase 2 derives the challenge
//! from the commitments and the ordering becomes a property of the construction
//! instead.
//!
//! # Randomness
//!
//! Everything the prover needs comes from one [`Prg`], and nothing from the
//! operating system. That is a deliberate choice for a learning implementation:
//! proofs are reproducible, failures are debuggable, and tests can pin exact
//! bytes. It also means a caller who reuses a seed produces the same proof
//! twice, which for this construction leaks the witness once two different
//! challenges land on it. The seed must be fresh per proof, and there is a
//! warning on [`Prover::commit`] saying so.

use mih_core::{Commitment, Position, Prg, Seed};

use crate::decompose::{execute, DecomposeError, Tapes};
use crate::params::{Parameters, CHALLENGES, OPENED_VIEWS, PARTIES};
use crate::proof::{Proof, Round};
use crate::share::Sharing;
use crate::view::{PartyRandomness, View};

/// Why a proof could not be produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The witness did not match the circuit's arity.
    WitnessLength { expected: u32, got: usize },
    /// The decomposition could not run.
    Decompose(DecomposeError),
    /// The number of challenges did not match the number of repetitions.
    ChallengeCount { expected: usize, got: usize },
    /// A challenge named no party.
    ChallengeOutOfRange { repetition: usize, challenge: u32 },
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
            ProveError::ChallengeCount { expected, got } => {
                write!(f, "expected {expected} challenges, got {got}")
            }
            ProveError::ChallengeOutOfRange {
                repetition,
                challenge,
            } => write!(
                f,
                "challenge {challenge} for repetition {repetition} names no party"
            ),
        }
    }
}

/// One repetition, after committing and before the challenge arrives.
#[derive(Clone, Debug)]
struct RoundState {
    views: [View; PARTIES],
    commitments: [Commitment; PARTIES],
    output_shares: [Vec<bool>; PARTIES],
}

/// A prover bound to one circuit and one parameter set.
#[derive(Clone, Copy, Debug)]
pub struct Prover<'a> {
    circuit: &'a mih_circuit::Circuit,
    parameters: Parameters,
}

impl<'a> Prover<'a> {
    pub fn new(circuit: &'a mih_circuit::Circuit, parameters: Parameters) -> Self {
        Prover {
            circuit,
            parameters,
        }
    }

    pub fn parameters(&self) -> Parameters {
        self.parameters
    }

    /// Run every repetition and commit to all three views of each.
    ///
    /// The `prg` must be freshly seeded for every proof. Two proofs of the same
    /// statement from the same stream are identical, and two *different*
    /// challenges against the same commitments would between them open all three
    /// views, which is the witness.
    pub fn commit(&self, witness: &[bool], prg: &mut Prg) -> Result<Committed, ProveError> {
        if witness.len() != self.circuit.arity() as usize {
            return Err(ProveError::WitnessLength {
                expected: self.circuit.arity(),
                got: witness.len(),
            });
        }
        let and_gates = self.circuit.and_gates() as usize;
        let mut rounds = Vec::with_capacity(self.parameters.repetitions() as usize);
        let mut output = None;

        for repetition in 0..self.parameters.repetitions() {
            // One seed per party. Each expands to that party's tape and to the
            // randomness hiding its commitment; see `view::PartyRandomness`.
            let seeds: [Seed; PARTIES] = [prg.next_seed(), prg.next_seed(), prg.next_seed()];
            let randomness: [PartyRandomness; PARTIES] = [
                PartyRandomness::expand(&seeds[0], and_gates),
                PartyRandomness::expand(&seeds[1], and_gates),
                PartyRandomness::expand(&seeds[2], and_gates),
            ];
            let tapes = Tapes::from_bits([
                randomness[0].tape.clone(),
                randomness[1].tape.clone(),
                randomness[2].tape.clone(),
            ]);

            // A fresh sharing per repetition. Reusing one across repetitions
            // would mean two challenges could reveal all three shares of the
            // same split.
            let sharing = Sharing::split(witness, prg);
            let execution = execute(self.circuit, &sharing, &tapes)?;

            let views: [View; PARTIES] = [
                View::new(
                    seeds[0],
                    sharing.share(0).to_vec(),
                    execution.and_outputs(0).to_vec(),
                ),
                View::new(
                    seeds[1],
                    sharing.share(1).to_vec(),
                    execution.and_outputs(1).to_vec(),
                ),
                View::new(
                    seeds[2],
                    sharing.share(2).to_vec(),
                    execution.and_outputs(2).to_vec(),
                ),
            ];
            let commitments = [
                views[0].commit(Position {
                    repetition,
                    party: 0,
                }),
                views[1].commit(Position {
                    repetition,
                    party: 1,
                }),
                views[2].commit(Position {
                    repetition,
                    party: 2,
                }),
            ];
            let output_shares = [
                execution.output_share(0).to_vec(),
                execution.output_share(1).to_vec(),
                execution.output_share(2).to_vec(),
            ];

            // Every repetition computes the same function of the same witness,
            // so every repetition must agree on the output. Disagreement would
            // be a bug in the decomposition, not a possible state of the world.
            let reconstructed = execution.output();
            match &output {
                None => output = Some(reconstructed),
                Some(previous) => debug_assert_eq!(
                    previous, &reconstructed,
                    "repetitions disagreed about the circuit output"
                ),
            }

            rounds.push(RoundState {
                views,
                commitments,
                output_shares,
            });
        }

        Ok(Committed {
            output: output.unwrap_or_default(),
            rounds,
        })
    }
}

/// The prover's state between the first and third move.
#[derive(Clone, Debug)]
pub struct Committed {
    output: Vec<bool>,
    rounds: Vec<RoundState>,
}

impl Committed {
    /// The first move: three commitments per repetition, and the output shares.
    ///
    /// These go to the verifier before any challenge exists.
    pub fn commitments(&self) -> Vec<[Commitment; PARTIES]> {
        self.rounds.iter().map(|r| r.commitments).collect()
    }

    /// The circuit output the prover claims.
    pub fn output(&self) -> &[bool] {
        &self.output
    }

    pub fn repetitions(&self) -> usize {
        self.rounds.len()
    }

    /// The third move: open the two views each challenge selects.
    ///
    /// Consumes the state, so the same commitments cannot be answered twice.
    /// Answering two different challenge vectors against one commitment set
    /// would open all three views of some repetition, and three views are the
    /// witness.
    pub fn respond(self, challenges: &[u32]) -> Result<Proof, ProveError> {
        if challenges.len() != self.rounds.len() {
            return Err(ProveError::ChallengeCount {
                expected: self.rounds.len(),
                got: challenges.len(),
            });
        }
        let mut rounds = Vec::with_capacity(self.rounds.len());
        for (repetition, (state, &challenge)) in self.rounds.into_iter().zip(challenges).enumerate()
        {
            if challenge >= CHALLENGES {
                return Err(ProveError::ChallengeOutOfRange {
                    repetition,
                    challenge,
                });
            }
            let first = challenge as usize % PARTIES;
            let second = (first + 1) % PARTIES;
            let opened: [View; OPENED_VIEWS] =
                [state.views[first].clone(), state.views[second].clone()];
            rounds.push(Round::new(
                state.commitments,
                state.output_shares,
                challenge,
                opened,
            ));
        }
        Ok(Proof::new(self.output, rounds))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_circuit::{Circuit, CircuitBuilder};
    use mih_core::SEED_LEN;

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn small_circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.input();
        let xy = b.and(x, y);
        let n = b.not(z);
        let out = b.and(xy, n);
        b.output(out);
        b.output(xy);
        b.build()
    }

    fn params() -> Parameters {
        Parameters::with_repetitions(8, 14)
    }

    #[test]
    fn the_claimed_output_is_the_circuit_output() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        for bits in 0..8u32 {
            let witness = vec![bits & 1 == 1, bits >> 1 & 1 == 1, bits >> 2 & 1 == 1];
            let committed = prover.commit(&witness, &mut prg(1)).unwrap();
            assert_eq!(committed.output(), circuit.evaluate(&witness).unwrap());
        }
    }

    #[test]
    fn there_is_one_commitment_triple_per_repetition() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let committed = prover.commit(&[true, true, false], &mut prg(2)).unwrap();
        assert_eq!(committed.commitments().len(), 14);
        assert_eq!(committed.repetitions(), 14);
    }

    #[test]
    fn a_witness_of_the_wrong_length_is_refused() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        assert_eq!(
            prover.commit(&[true], &mut prg(3)).unwrap_err(),
            ProveError::WitnessLength {
                expected: 3,
                got: 1
            }
        );
    }

    #[test]
    fn commitments_come_before_challenges_can_be_supplied() {
        // Not a runtime check but a type-level one: `commit` returns a
        // `Committed`, `respond` consumes it, and there is no other route to a
        // `Proof`. The test exists so that a future refactor adding a
        // one-shot `prove(witness, challenges)` has to delete it deliberately.
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let committed = prover.commit(&[true, true, false], &mut prg(4)).unwrap();
        let commitments = committed.commitments();
        assert_eq!(commitments.len(), 14);
        let proof = committed.respond(&vec![0; 14]).unwrap();
        // The commitments in the proof are the ones published beforehand.
        for (round, published) in proof.rounds().iter().zip(&commitments) {
            assert_eq!(round.commitments(), published);
        }
    }

    #[test]
    fn the_opened_pair_is_the_one_the_challenge_names() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let challenges: Vec<u32> = (0..14).map(|i| i % CHALLENGES).collect();
        let committed = prover.commit(&[true, true, false], &mut prg(5)).unwrap();
        let proof = committed.respond(&challenges).unwrap();
        for (round, &challenge) in proof.rounds().iter().zip(&challenges) {
            assert_eq!(round.challenge(), challenge);
            let [first, second] = round.opened_parties();
            assert_eq!(first, challenge as usize);
            assert_eq!(second, (challenge as usize + 1) % PARTIES);
        }
    }

    #[test]
    fn every_view_opens_its_own_commitment() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let committed = prover.commit(&[true, false, false], &mut prg(6)).unwrap();
        let commitments = committed.commitments();
        let proof = committed.respond(&vec![1; 14]).unwrap();
        for (repetition, round) in proof.rounds().iter().enumerate() {
            let parties = round.opened_parties();
            for slot in 0..OPENED_VIEWS {
                let position = Position {
                    repetition: repetition as u32,
                    party: parties[slot] as u32,
                };
                assert!(
                    round.opened()[slot].verify_commitment(round.commitment_for(slot), position)
                );
                assert_eq!(
                    round.commitment_for(slot),
                    &commitments[repetition][parties[slot]]
                );
            }
        }
    }

    #[test]
    fn output_shares_reconstruct_to_the_claimed_output() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let witness = vec![true, true, false];
        let committed = prover.commit(&witness, &mut prg(7)).unwrap();
        let expected = committed.output().to_vec();
        let proof = committed.respond(&vec![2; 14]).unwrap();
        for round in proof.rounds() {
            let s = round.output_shares();
            assert_eq!(crate::share::reconstruct(&s[0], &s[1], &s[2]), expected);
        }
    }

    #[test]
    fn wrong_challenge_counts_and_values_are_refused() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let committed = prover.commit(&[true, true, true], &mut prg(8)).unwrap();
        assert_eq!(
            committed.clone().respond(&[0, 1]).unwrap_err(),
            ProveError::ChallengeCount {
                expected: 14,
                got: 2
            }
        );
        let mut bad = vec![0u32; 14];
        bad[5] = 3;
        assert_eq!(
            committed.respond(&bad).unwrap_err(),
            ProveError::ChallengeOutOfRange {
                repetition: 5,
                challenge: 3
            }
        );
    }

    #[test]
    fn proving_is_deterministic_in_the_seed() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let witness = vec![true, true, false];
        let challenges = vec![1u32; 14];
        let a = prover
            .commit(&witness, &mut prg(9))
            .unwrap()
            .respond(&challenges)
            .unwrap();
        let b = prover
            .commit(&witness, &mut prg(9))
            .unwrap()
            .respond(&challenges)
            .unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn a_fresh_seed_gives_a_different_proof_of_the_same_statement() {
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let witness = vec![true, true, false];
        let challenges = vec![1u32; 14];
        let a = prover
            .commit(&witness, &mut prg(10))
            .unwrap()
            .respond(&challenges)
            .unwrap();
        let b = prover
            .commit(&witness, &mut prg(11))
            .unwrap()
            .respond(&challenges)
            .unwrap();
        assert_ne!(a, b);
        assert_eq!(a.output(), b.output());
    }

    #[test]
    fn repetitions_use_independent_sharings() {
        // Reusing one sharing across repetitions would mean two challenges on
        // two different repetitions could between them reveal all three shares
        // of the same split.
        let circuit = small_circuit();
        let prover = Prover::new(&circuit, params());
        let committed = prover.commit(&[true, true, false], &mut prg(12)).unwrap();
        let proof = committed.respond(&vec![0; 14]).unwrap();
        let first = proof.rounds()[0].opened()[0].input_share().to_vec();
        let second = proof.rounds()[1].opened()[0].input_share().to_vec();
        assert_ne!(first, second);
    }
}
