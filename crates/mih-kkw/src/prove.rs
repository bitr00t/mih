//! The prover.
//!
//! Three steps, and the middle one is where the cost of this phase sits.
//!
//! 1. Run all `M` instances: preprocessing and online phase both. That gives
//!    two commitments per instance.
//! 2. Derive the challenge from all `2M` commitments: which `tau` instances go
//!    online, and which party is sealed in each.
//! 3. Open accordingly. The opened instances give up their master seeds through
//!    the cut-and-choose tree; the online instances give up `N - 1` party seeds,
//!    the sealed party's two commitments, `aux` when it travels, the masked
//!    input, and the sealed party's broadcast and output-mask share.
//!
//! # Why step 1 runs all `M`
//!
//! Because both challenges come out of one hash, everything the prover could
//! otherwise choose afterwards has to exist before it — the online transcripts
//! included. The prover therefore does `M` instances' worth of work to use
//! `tau` of them, and at the parameters the search likes that is most of the
//! running time. The alternative, chaining two hashes so the online phase runs
//! only for the chosen `tau`, is a different protocol with a different
//! soundness analysis, and the expression this phase's parameters come from was
//! proved for this one.
//!
//! # Randomness
//!
//! One `Prg`, as in both earlier phases, and nothing from the operating system.
//! The seed must be fresh per proof. Here the reason is the sharpest it has
//! been: the whole instance tree grows from one root, so two proofs from the
//! same root share every preprocessing instance, and two different challenges
//! against the same instances would between them open every party of some
//! instance — which is the witness.

use mih_circuit::Circuit;
use mih_core::{Commitment, Prg, Seed};

use crate::instance::{self, aux_travels, RunError};
use crate::params::Parameters;
use crate::proof::{self, Binding, Proof};
use crate::tree::SeedTree;

/// Why a proof could not be produced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The witness did not match the circuit's arity.
    WitnessLength { expected: u32, got: usize },
    /// An instance could not be built or run.
    Instance { instance: usize, error: RunError },
}

impl core::fmt::Display for ProveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProveError::WitnessLength { expected, got } => {
                write!(f, "circuit expects {expected} witness bits, got {got}")
            }
            ProveError::Instance { instance, error } => {
                write!(f, "instance {instance}: {error}")
            }
        }
    }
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

    /// Produce a non-interactive proof of knowledge of `witness`.
    ///
    /// `prg` must be freshly seeded for every proof.
    pub fn prove(&self, witness: &[bool], prg: &mut Prg) -> Result<Proof, ProveError> {
        self.prove_in_context(witness, &[], prg)
    }

    /// Produce a proof whose challenge also binds `context`.
    ///
    /// See [`proof::derive_in_context`] for what the context is for. The
    /// prover's work is identical either way; the context only changes which
    /// instances the challenge selects, which is the point.
    pub fn prove_in_context(
        &self,
        witness: &[bool],
        context: &[u8],
        prg: &mut Prg,
    ) -> Result<Proof, ProveError> {
        if witness.len() != self.circuit.arity() as usize {
            return Err(ProveError::WitnessLength {
                expected: self.circuit.arity(),
                got: witness.len(),
            });
        }
        let instances = self.parameters.instances();
        let parties = self.parameters.parties();

        // One root for the whole cut-and-choose tree, so that opening
        // `M - tau` instances costs a logarithmic number of nodes.
        let root: Seed = prg.next_seed();
        let instance_tree = SeedTree::from_root(root, instances);

        let mut ran = Vec::with_capacity(instances);
        let mut bindings = Vec::with_capacity(instances);
        let mut output: Option<Vec<bool>> = None;

        for index in 0..instances {
            let run = instance::run(
                self.circuit,
                parties,
                index,
                instance_tree.leaf(index),
                witness,
            )
            .map_err(|error| ProveError::Instance {
                instance: index,
                error,
            })?;

            // Every instance computes the same function of the same witness, so
            // disagreement would be a bug rather than a possible state.
            let produced = run.execution.output();
            match &output {
                None => output = Some(produced),
                Some(previous) => debug_assert_eq!(
                    previous, &produced,
                    "instances disagreed about the circuit output"
                ),
            }

            bindings.push(Binding {
                commitment: run.built.commitment,
                online_commitment: run.online_commitment,
            });
            ran.push(run);
        }

        let output = output.unwrap_or_default();
        let (online_indices, sealed) =
            proof::derive_in_context(self.circuit, &self.parameters, &output, &bindings, context);

        // The cut-and-choose reveals the instances that did *not* go online.
        let mut revealed = vec![true; instances];
        for &index in &online_indices {
            revealed[index] = false;
        }
        let cut_and_choose = instance_tree.open_subset(&revealed);
        let opened_online_commitments: Vec<Commitment> = (0..instances)
            .filter(|index| revealed[*index])
            .map(|index| ran[index].online_commitment)
            .collect();

        let online = online_indices
            .iter()
            .zip(&sealed)
            .map(|(&index, &party)| {
                let run = &ran[index];
                let party_tree = SeedTree::from_root(*instance_tree.leaf(index), parties);
                instance::Online {
                    party_opening: party_tree.open_all_but_one(party),
                    sealed_commitment: run.built.party_commitments[party],
                    sealed_online_commitment: run.party_online_commitments[party],
                    aux: if aux_travels(party, parties) {
                        Some(run.built.preprocessing.aux().to_vec())
                    } else {
                        None
                    },
                    masked_input: run.masked_input.clone(),
                    sealed_broadcast: run.execution.broadcast(party).to_vec(),
                    sealed_output_share: run.execution.output_share(party).to_vec(),
                }
            })
            .collect();

        Ok(Proof::new(
            output,
            online_indices,
            sealed,
            cut_and_choose,
            opened_online_commitments,
            online,
        ))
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
        let one = b.constant(true);
        let mut acc = b.and(inputs[0], inputs[1]);
        for input in inputs.iter().skip(2) {
            let x = b.xor(acc, *input);
            let n = b.not(x);
            acc = b.and(n, *input);
            acc = b.xor(acc, one);
        }
        b.output(acc);
        let n = b.not(acc);
        b.output(n);
        b.build()
    }

    fn witness(byte: u8) -> Vec<bool> {
        (0..8).map(|i| (byte >> i) & 1 == 1).collect()
    }

    /// A small, fast parameter set. Soundness is the parameter module's
    /// business and is tested there against the published sets.
    fn params() -> Parameters {
        Parameters::new(8, 4, 24, 6)
    }

    // What a prover can be held to without a verifier: shape, the challenge it
    // obeyed, and what it chose to open. Whether the proof is *correct* needs a
    // verifier, and those tests live next door.

    #[test]
    fn the_proof_size_is_not_fixed_by_the_parameters() {
        // Worth knowing before trusting any single measurement of a proof.
        //
        // The last party's `aux` only travels when that party is not the sealed
        // one, which the challenge decides. So the number of `aux` blocks in a
        // proof is a binomial draw around `tau * (N - 1) / N`, and each block is
        // one bit per AND gate. On SHA-256 at `tau = 33` that is 2.8 KB a block
        // and a spread of several KB between seeds, which is wide enough to
        // reverse a comparison between two nearby parameter sets. The size
        // model estimates the mean and cannot do better.
        let c = circuit();
        let p = Parameters::new(8, 4, 24, 12);
        let sizes: Vec<usize> = (0..8)
            .map(|seed| {
                Prover::new(&c, p)
                    .prove(&witness(0x5a), &mut prg(seed))
                    .unwrap()
                    .encoded_len()
            })
            .collect();
        let min = *sizes.iter().min().unwrap();
        let max = *sizes.iter().max().unwrap();
        assert!(
            min < max,
            "same parameters, same witness, one size for every seed: {sizes:?}"
        );
        // The spread is whole `aux` blocks *plus* whole tree nodes: the
        // cut-and-choose cover's size depends on which instances the challenge
        // picked, not only on how many. This test asserted `aux` blocks alone
        // when it was written, which held for these parameters by luck —
        // `mih-sig`'s vectors are where it stopped holding.
        let aux_bytes = c.and_gates().div_ceil(8) as usize;
        let spread = max - min;
        let explained =
            (0..=spread / aux_bytes).any(|blocks| (spread - blocks * aux_bytes) % SEED_LEN == 0);
        assert!(
            explained,
            "a spread of {spread} bytes is neither aux blocks ({aux_bytes}) nor tree nodes ({SEED_LEN}): {sizes:?}"
        );
    }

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
        proof.check_shape(ProofShape::new(&c, &p)).unwrap();
        assert_eq!(proof.online().len(), p.online());
        assert_eq!(proof.opened_online_commitments().len(), p.opened());
    }

    #[test]
    fn the_prover_opens_exactly_what_the_challenge_asked_for() {
        // The one thing a prover can get wrong on its own: obeying its own
        // challenge. Recomputing the challenge here would just repeat the
        // implementation, so what is checked is the shape of the obedience —
        // tau online instances, sorted and distinct, and the complement
        // reflected in the opened online commitments.
        let c = circuit();
        let p = params();
        let proof = Prover::new(&c, p)
            .prove(&witness(0x19), &mut prg(3))
            .unwrap();
        let online = proof.online_indices();
        assert_eq!(online.len(), p.online());
        for pair in online.windows(2) {
            assert!(pair[0] < pair[1]);
        }
        assert!(online.iter().all(|&i| i < p.instances()));
        assert_eq!(
            proof.opened_online_commitments().len(),
            p.instances() - online.len()
        );
    }

    #[test]
    fn aux_is_attached_exactly_where_the_sealed_party_demands_it() {
        let c = circuit();
        let p = params();
        let proof = Prover::new(&c, p)
            .prove(&witness(0x3c), &mut prg(4))
            .unwrap();
        for (position, instance) in proof.online().iter().enumerate() {
            assert_eq!(
                instance.aux.is_some(),
                aux_travels(proof.sealed()[position], p.parties()),
                "slot {position}"
            );
        }
    }

    #[test]
    fn the_sealed_party_seed_never_leaves() {
        // The property the 1-in-N rests on. Each online instance opens N-1 of
        // its N party seeds, and the one left out is the sealed party's.
        let c = circuit();
        let p = params();
        let proof = Prover::new(&c, p)
            .prove(&witness(0x27), &mut prg(5))
            .unwrap();
        for (position, instance) in proof.online().iter().enumerate() {
            let index = proof.online_indices()[position];
            let sealed = proof.sealed()[position];
            let leaves =
                crate::tree::reconstruct_all_but_one(&instance.party_opening, p.parties(), sealed)
                    .unwrap();
            assert_eq!(leaves[sealed], None, "slot {position} of instance {index}");
            assert_eq!(
                leaves.iter().filter(|l| l.is_some()).count(),
                p.parties() - 1
            );
        }
    }

    #[test]
    fn every_instance_uses_its_own_seeds() {
        // Two instances sharing a master seed would let one challenge's opening
        // unlock another instance's sealed party.
        let c = circuit();
        let p = params();
        let proof = Prover::new(&c, p)
            .prove(&witness(0x44), &mut prg(6))
            .unwrap();
        let mut seen: Vec<&[u8; SEED_LEN]> = Vec::new();
        for instance in proof.online() {
            for seed in instance.party_opening.seeds() {
                assert!(!seen.contains(&seed), "a seed was reused across instances");
                seen.push(seed);
            }
        }
    }

    #[test]
    fn the_masked_input_differs_per_instance() {
        // Each instance has its own masks, so the same witness is masked
        // differently every time. Equal masked inputs would mean equal masks,
        // which would mean two instances sharing randomness.
        let c = circuit();
        let p = params();
        let proof = Prover::new(&c, p)
            .prove(&witness(0x55), &mut prg(7))
            .unwrap();
        let inputs: Vec<&Vec<bool>> = proof.online().iter().map(|i| &i.masked_input).collect();
        for i in 0..inputs.len() {
            for j in (i + 1)..inputs.len() {
                assert_ne!(inputs[i], inputs[j], "instances {i} and {j} masked alike");
            }
        }
    }

    #[test]
    fn proving_is_deterministic_in_the_seed() {
        let c = circuit();
        let w = witness(0x2c);
        let a = Prover::new(&c, params()).prove(&w, &mut prg(8)).unwrap();
        let b = Prover::new(&c, params()).prove(&w, &mut prg(8)).unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn a_fresh_seed_gives_a_different_proof_of_the_same_statement() {
        let c = circuit();
        let w = witness(0x2d);
        let a = Prover::new(&c, params()).prove(&w, &mut prg(9)).unwrap();
        let b = Prover::new(&c, params()).prove(&w, &mut prg(10)).unwrap();
        assert_ne!(a, b);
        assert_eq!(a.output(), b.output());
        // Different roots mean a different challenge, so even the instances
        // that go online will usually differ.
        assert_ne!(a.online_indices(), b.online_indices());
    }

    #[test]
    fn a_witness_of_the_wrong_length_is_refused() {
        let c = circuit();
        assert_eq!(
            Prover::new(&c, params())
                .prove(&[true, false], &mut prg(11))
                .unwrap_err(),
            ProveError::WitnessLength {
                expected: 8,
                got: 2
            }
        );
    }
}
