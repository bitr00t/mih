//! The verifier.
//!
//! Phase 1 made four checks per repetition. Here they collapse into one, and
//! the collapse is worth understanding rather than just using.
//!
//! The verifier rebuilds each repetition from what was transmitted. That gives
//! it two commitments it recomputed, one it received, and three output shares,
//! two recomputed and one inferred from the statement. It then hashes all of
//! that and compares the result against the challenges the proof claims.
//!
//! Every one of Phase 1's checks is inside that comparison:
//!
//! - A substituted view changes its recomputed commitment, so the hash moves.
//! - A view inconsistent with the AND rule is not the view the verifier
//!   rebuilds, because the rebuild replays the rule rather than trusting what
//!   it was handed. The prover's own commitment was to its inconsistent view;
//!   the verifier recomputes a different one, and the hash moves.
//! - An output share the prover would like to adjust is bound into the hash,
//!   including the sealed one.
//! - The statement is bound in at the start, and the sealed output share is
//!   *derived* from it, so a proof about one output cannot be read as a proof
//!   about another.
//!
//! So the check is: does this proof hash to the challenges it claims. Anything
//! wrong anywhere moves the hash, and a prover who wants a particular challenge
//! has to find commitments that produce it, which is the work the soundness
//! bound counts.
//!
//! # What this costs
//!
//! Precision in the failure message. Phase 1 could say which AND gate first
//! disagreed; here every deviation arrives as the same mismatch.
//!
//! And the repetition in that error is not where the fault is. The challenges
//! are one hash over every repetition at once, so damage anywhere moves all of
//! them, and the first index at which the two vectors differ is usually zero no
//! matter where the proof was tampered with. The field says where the vectors
//! part, which is the most that can honestly be claimed; the fingerprint is
//! there to compare that round's data against a prover's, which is what
//! actually helps when debugging a disagreement.

use mih_circuit::Circuit;
use mih_zkboo::params::Parameters;

use crate::challenge;
use crate::proof::{Proof, ProofError, ProofShape};
use crate::view::{rebuild, Binding, RebuildError};

/// Why a proof was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The proof did not have the shape the circuit and parameters demand.
    Shape(ProofError),
    /// The proof claims an output other than the one being asked about.
    WrongStatement,
    /// A repetition could not be rebuilt at all.
    Rebuild {
        repetition: usize,
        error: RebuildError,
    },
    /// The recomputed challenges disagree with the ones the proof carries.
    ///
    /// `repetition` is the first that differs. `claimed` and `derived` are that
    /// repetition's two values, and the fingerprints identify the round data the
    /// two sides disagreed about.
    ChallengeMismatch {
        repetition: usize,
        claimed: u32,
        derived: u32,
        fingerprint: [u8; 8],
    },
}

impl From<ProofError> for VerifyError {
    fn from(error: ProofError) -> Self {
        VerifyError::Shape(error)
    }
}

impl core::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VerifyError::Shape(error) => write!(f, "{error}"),
            VerifyError::WrongStatement => write!(f, "the proof is about a different output"),
            VerifyError::Rebuild { repetition, error } => {
                write!(f, "repetition {repetition}: {error}")
            }
            VerifyError::ChallengeMismatch {
                repetition,
                claimed,
                derived,
                fingerprint,
            } => write!(
                f,
                "repetition {repetition} claims challenge {claimed} but the transcript gives \
                 {derived} (round fingerprint {})",
                hex8(fingerprint)
            ),
        }
    }
}

fn hex8(bytes: &[u8; 8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Verify a non-interactive proof that `circuit` maps some witness to
/// `claimed_output`.
pub fn verify(
    circuit: &Circuit,
    parameters: Parameters,
    claimed_output: &[bool],
    proof: &Proof,
) -> Result<(), VerifyError> {
    let shape = ProofShape::new(circuit, parameters);
    proof.check_shape(shape)?;

    if proof.output() != claimed_output {
        return Err(VerifyError::WrongStatement);
    }

    let mut bindings: Vec<Binding> = Vec::with_capacity(proof.repetitions());
    for (repetition, round) in proof.rounds().iter().enumerate() {
        let rebuilt = rebuild(
            circuit,
            repetition as u32,
            round.challenge,
            &round.opened,
            claimed_output,
        )
        .map_err(|error| VerifyError::Rebuild { repetition, error })?;
        bindings.push(rebuilt.binding);
    }

    let derived = challenge::derive(circuit, claimed_output, &bindings);
    let claimed = proof.challenges();

    // The whole verification, in one comparison.
    if let Some(repetition) = claimed.iter().zip(&derived).position(|(a, b)| a != b) {
        return Err(VerifyError::ChallengeMismatch {
            repetition,
            claimed: claimed[repetition],
            derived: derived[repetition],
            fingerprint: challenge::round_fingerprint(&bindings[repetition]),
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prove::Prover;
    use crate::share::auxiliary_is_opened;
    use mih_circuit::CircuitBuilder;
    use mih_core::{Commitment, Prg, COMMITMENT_LEN, SEED_LEN};
    use mih_sym::lowmc::{LowMcInstance, LowMcParams};
    use mih_sym::sha256::{pad_message, sha256_block_circuit};

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(8);
        let mut acc = b.and(inputs[0], inputs[1]);
        for pair in inputs[2..].chunks(2) {
            let t = b.and(pair[0], pair[1]);
            acc = b.xor(acc, t);
            acc = b.and(acc, pair[0]);
            let n = b.not(acc);
            acc = b.xor(acc, n);
            acc = b.and(acc, pair[1]);
        }
        b.output(acc);
        let one = b.constant(true);
        let other = b.xor(acc, one);
        b.output(other);
        b.build()
    }

    fn witness(byte: u8) -> Vec<bool> {
        (0..8).map(|i| (byte >> i) & 1 == 1).collect()
    }

    fn params() -> Parameters {
        Parameters::with_repetitions(8, 14)
    }

    #[test]
    fn an_honest_proof_verifies() {
        let c = circuit();
        let p = params();
        for byte in [0u8, 1, 0x5a, 0xa5, 0xff] {
            let w = witness(byte);
            let y = c.evaluate(&w).unwrap();
            let proof = Prover::new(&c, p).prove(&w, &mut prg(byte ^ 0x3c)).unwrap();
            verify(&c, p, &y, &proof).unwrap();
        }
    }

    #[test]
    fn a_proof_at_the_full_security_level_verifies() {
        let c = circuit();
        let p = Parameters::default();
        let w = witness(0x42);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(20)).unwrap();
        assert_eq!(proof.repetitions(), 219);
        verify(&c, p, &y, &proof).unwrap();
    }

    #[test]
    fn a_sha256_preimage_proof_verifies() {
        let c = sha256_block_circuit();
        let p = Parameters::with_repetitions(8, 14);
        let w = pad_message(b"the witness");
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(21)).unwrap();
        verify(&c, p, &y, &proof).unwrap();
    }

    #[test]
    fn a_lowmc_preimage_proof_verifies() {
        let params = LowMcParams {
            n: 24,
            k: 24,
            m: 4,
            r: 5,
        };
        let instance = LowMcInstance::generate(params, [3; 32]);
        let c = instance.owf_circuit(&vec![false; params.n]);
        let p = Parameters::default();
        let key: Vec<bool> = (0..params.k).map(|i| i % 3 == 0).collect();
        let y = c.evaluate(&key).unwrap();
        let proof = Prover::new(&c, p).prove(&key, &mut prg(22)).unwrap();
        verify(&c, p, &y, &proof).unwrap();
    }

    #[test]
    fn a_proof_round_trips_through_its_encoding_and_still_verifies() {
        let c = circuit();
        let p = params();
        let w = witness(0x19);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(23)).unwrap();
        let shape = ProofShape::new(&c, p);
        let decoded = Proof::decode(&proof.encode(), shape).unwrap();
        assert_eq!(decoded, proof);
        verify(&c, p, &y, &decoded).unwrap();
    }

    #[test]
    fn a_proof_of_a_different_statement_is_rejected() {
        let c = circuit();
        let p = params();
        let w = witness(0x24);
        let proof = Prover::new(&c, p).prove(&w, &mut prg(24)).unwrap();
        let wrong: Vec<bool> = c.evaluate(&w).unwrap().iter().map(|b| !b).collect();
        assert_eq!(
            verify(&c, p, &wrong, &proof),
            Err(VerifyError::WrongStatement)
        );
    }

    #[test]
    fn tampering_with_the_second_view_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x25);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(25)).unwrap();

        let mut rounds = proof.rounds().to_vec();
        rounds[3].opened.second_and_outputs[0] = !rounds[3].opened.second_and_outputs[0];
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert!(matches!(
            verify(&c, p, &y, &tampered),
            Err(VerifyError::ChallengeMismatch { .. })
        ));
    }

    #[test]
    fn tampering_with_the_sealed_commitment_is_caught() {
        // The one value the verifier cannot recompute, and therefore the one a
        // prover might hope to choose freely. It is bound into the hash.
        let c = circuit();
        let p = params();
        let w = witness(0x26);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(26)).unwrap();

        let mut rounds = proof.rounds().to_vec();
        rounds[0].opened.sealed_commitment = Commitment([0xaa; COMMITMENT_LEN]);
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert!(matches!(
            verify(&c, p, &y, &tampered),
            Err(VerifyError::ChallengeMismatch { .. })
        ));
    }

    #[test]
    fn tampering_with_a_seed_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x27);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(27)).unwrap();

        let mut rounds = proof.rounds().to_vec();
        rounds[5].opened.seeds[0] = [0x5e; SEED_LEN];
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert!(matches!(
            verify(&c, p, &y, &tampered),
            Err(VerifyError::ChallengeMismatch { .. })
        ));
    }

    #[test]
    fn tampering_with_the_auxiliary_share_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x28);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(28)).unwrap();

        let mut rounds = proof.rounds().to_vec();
        let index = rounds
            .iter()
            .position(|r| r.opened.auxiliary.is_some())
            .unwrap();
        let aux = rounds[index].opened.auxiliary.as_mut().unwrap();
        aux[0] = !aux[0];
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert!(matches!(
            verify(&c, p, &y, &tampered),
            Err(VerifyError::ChallengeMismatch { .. })
        ));
    }

    #[test]
    fn relabelling_a_challenge_is_caught() {
        // The challenge is in the proof so the verifier can parse it, and is
        // then checked by recomputation. Changing it alone must fail.
        let c = circuit();
        let p = params();
        let w = witness(0x29);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(29)).unwrap();

        let mut rounds = proof.rounds().to_vec();
        let original = rounds[2].challenge;
        let relabelled = (original + 1) % 3;
        rounds[2].challenge = relabelled;
        // Keep the shape legal so the failure is the hash, not the structure.
        if auxiliary_is_opened(relabelled) && rounds[2].opened.auxiliary.is_none() {
            rounds[2].opened.auxiliary = Some(vec![false; w.len()]);
        }
        if !auxiliary_is_opened(relabelled) {
            rounds[2].opened.auxiliary = None;
        }
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert!(matches!(
            verify(&c, p, &y, &tampered),
            Err(VerifyError::ChallengeMismatch { .. })
        ));
    }

    #[test]
    fn the_reported_repetition_is_the_first_mismatch_not_the_fault() {
        // Worth pinning because the error reads like a location and is not one.
        // The challenges are one hash over every repetition, so tampering with
        // the last round moves the challenge of the first. The number in the
        // error is where the vectors start to differ, which for a tampered
        // proof is almost always repetition 0 regardless of where the damage
        // is.
        let c = circuit();
        let p = params();
        let w = witness(0x3a);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(40)).unwrap();

        let last = proof.repetitions() - 1;
        let mut rounds = proof.rounds().to_vec();
        rounds[last].opened.second_and_outputs[0] = !rounds[last].opened.second_and_outputs[0];
        let tampered = Proof::new(proof.output().to_vec(), rounds);

        match verify(&c, p, &y, &tampered) {
            Err(VerifyError::ChallengeMismatch { repetition, .. }) => {
                assert!(
                    repetition < last,
                    "the damage was at {last} and the report came from {repetition}, \
                     which is the point: it is not a location"
                );
            }
            other => panic!("expected a challenge mismatch, got {other:?}"),
        }
    }

    #[test]
    fn reordering_repetitions_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x2a);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(30)).unwrap();
        let mut rounds = proof.rounds().to_vec();
        rounds.swap(1, 9);
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert!(verify(&c, p, &y, &tampered).is_err());
    }

    #[test]
    fn a_proof_for_another_circuit_is_rejected() {
        let c = circuit();
        let p = params();
        let w = witness(0x2b);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(31)).unwrap();

        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(8);
        let mut acc = b.and(inputs[0], inputs[1]);
        for input in inputs.iter().skip(2) {
            acc = b.and(acc, *input);
        }
        b.output(acc);
        let n = b.not(acc);
        b.output(n);
        let other = b.build();
        assert!(verify(&other, p, &y, &proof).is_err());
    }

    #[test]
    fn proving_is_deterministic_in_the_seed() {
        let c = circuit();
        let p = params();
        let w = witness(0x2c);
        let a = Prover::new(&c, p).prove(&w, &mut prg(32)).unwrap();
        let b = Prover::new(&c, p).prove(&w, &mut prg(32)).unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn a_fresh_seed_gives_a_different_proof_of_the_same_statement() {
        let c = circuit();
        let p = params();
        let w = witness(0x2d);
        let y = c.evaluate(&w).unwrap();
        let a = Prover::new(&c, p).prove(&w, &mut prg(33)).unwrap();
        let b = Prover::new(&c, p).prove(&w, &mut prg(34)).unwrap();
        assert_ne!(a, b);
        verify(&c, p, &y, &a).unwrap();
        verify(&c, p, &y, &b).unwrap();
    }

    #[test]
    fn the_challenges_are_spread_across_the_three_values() {
        // Not a uniformity test of the hash, a sanity check that the derivation
        // is actually being consulted rather than a constant being returned.
        let c = circuit();
        let p = Parameters::default();
        let w = witness(0x2e);
        let proof = Prover::new(&c, p).prove(&w, &mut prg(35)).unwrap();
        for value in 0..3u32 {
            let count = proof.challenges().iter().filter(|&&e| e == value).count();
            assert!(
                (40..=110).contains(&count),
                "value {value} appeared {count} times"
            );
        }
    }

    #[test]
    fn a_witness_of_the_wrong_length_is_refused() {
        let c = circuit();
        let p = params();
        assert_eq!(
            Prover::new(&c, p).prove(&[true], &mut prg(36)).unwrap_err(),
            crate::prove::ProveError::WitnessLength {
                expected: 8,
                got: 1
            }
        );
    }
}
