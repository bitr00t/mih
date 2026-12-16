//! The verifier.
//!
//! Two kinds of work, and then one comparison.
//!
//! For each of the `M - tau` opened instances: expand its master seed from the
//! cut-and-choose tree, rebuild the whole preprocessing, recompute `aux` and
//! check it, and take the resulting commitment. Its online commitment is read
//! out of the proof rather than recomputed, because the masked input of an
//! opened instance never travels.
//!
//! For each of the `tau` online instances: expand the `N - 1` opened party
//! seeds, recompute their preprocessing commitments, replay the online phase
//! and recompute their online commitments, and fold each with the sealed
//! party's transmitted one.
//!
//! Then all `2M` commitments go into the hash, the challenge comes out, and it
//! is compared against the one the proof claims. As in Phase 2, that single
//! comparison subsumes the separate checks an interactive verifier would make:
//! a substituted seed moves a commitment, an online transcript inconsistent
//! with the opened parties moves an online commitment, and a preprocessing
//! instance whose `aux` was tampered with fails its own check before the hash
//! is reached.
//!
//! # The one check that is not a hash
//!
//! `aux` for the opened instances. The verifier holds every seed of such an
//! instance, so it recomputes `aux` and compares directly, gate by gate. That
//! is the only place in three phases where a mismatch comes with a real
//! location rather than a hash that moved, and it is worth knowing which error
//! is which when something fails.
//!
//! # What the output check is for
//!
//! Each online instance yields a circuit output, and all of them must equal the
//! statement. One wrong instance is enough to reject, and the check is cheap;
//! the subtlety is that it is not redundant with the challenge. The challenge
//! binds the commitments, and the output falls out of the replay rather than
//! out of a commitment, so nothing in the hash forces it to be the claimed one.

use mih_circuit::Circuit;

use crate::instance::{self, RebuildError};
use crate::params::Parameters;
use crate::preprocess::PreprocessError;
use crate::proof::{self, Binding, Proof, ProofError, ProofShape};
use crate::tree::{self, TreeError};

/// Why a proof was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The proof did not have the shape the circuit and parameters demand.
    Shape(ProofError),
    /// The proof claims an output other than the one being asked about.
    WrongStatement,
    /// The cut-and-choose opening did not fit the revealed set.
    Tree(TreeError),
    /// An opened instance failed its preprocessing check.
    ///
    /// The one failure in this phase that names a real location.
    Preprocessing {
        instance: usize,
        error: PreprocessError,
    },
    /// An online instance could not be rebuilt.
    Rebuild {
        instance: usize,
        error: RebuildError,
    },
    /// An online instance produced an output other than the claimed one.
    OutputMismatch { instance: usize },
    /// The recomputed challenge disagrees with the one the proof carries.
    ChallengeMismatch,
}

impl From<ProofError> for VerifyError {
    fn from(error: ProofError) -> Self {
        VerifyError::Shape(error)
    }
}

impl From<TreeError> for VerifyError {
    fn from(error: TreeError) -> Self {
        VerifyError::Tree(error)
    }
}

impl core::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VerifyError::Shape(error) => write!(f, "{error}"),
            VerifyError::WrongStatement => write!(f, "the proof is about a different output"),
            VerifyError::Tree(error) => write!(f, "{error}"),
            VerifyError::Preprocessing { instance, error } => {
                write!(f, "opened instance {instance}: {error}")
            }
            VerifyError::Rebuild { instance, error } => {
                write!(f, "online instance {instance}: {error}")
            }
            VerifyError::OutputMismatch { instance } => write!(
                f,
                "online instance {instance} produced an output other than the claimed one"
            ),
            VerifyError::ChallengeMismatch => {
                write!(f, "the proof does not hash to the challenge it claims")
            }
        }
    }
}

/// Verify a proof that `circuit` maps some witness to `claimed_output`.
pub fn verify(
    circuit: &Circuit,
    parameters: Parameters,
    claimed_output: &[bool],
    proof: &Proof,
) -> Result<(), VerifyError> {
    verify_in_context(circuit, parameters, claimed_output, proof, &[])
}

/// Verify a proof whose challenge binds `context`.
///
/// The context has to be the one the prover used, byte for byte. A proof is
/// rejected with [`VerifyError::ChallengeMismatch`] under any other, which is
/// how a signature stops being a signature for a different message.
pub fn verify_in_context(
    circuit: &Circuit,
    parameters: Parameters,
    claimed_output: &[bool],
    proof: &Proof,
    context: &[u8],
) -> Result<(), VerifyError> {
    let shape = ProofShape::new(circuit, &parameters);
    proof.check_shape(shape)?;

    if proof.output() != claimed_output {
        return Err(VerifyError::WrongStatement);
    }

    let instances = parameters.instances();
    let parties = parameters.parties();

    // Which instances the proof says went online. Checked by recomputation at
    // the end; needed now because an instance cannot be rebuilt without it.
    let mut is_online = vec![false; instances];
    for &index in proof.online_indices() {
        is_online[index] = true;
    }
    let revealed: Vec<bool> = is_online.iter().map(|online| !online).collect();

    // The opened instances' master seeds.
    let masters = tree::reconstruct(proof.cut_and_choose(), &revealed)?;

    let mut bindings: Vec<Option<Binding>> = vec![None; instances];

    // The cut-and-choose: rebuild each opened instance and check its aux.
    let mut opened_position = 0usize;
    for index in 0..instances {
        if is_online[index] {
            continue;
        }
        let master = masters[index].expect("the tree opening covers every opened instance");
        let commitment =
            instance::check_opened(circuit, parties, index, &master).map_err(|error| {
                VerifyError::Preprocessing {
                    instance: index,
                    error,
                }
            })?;
        bindings[index] = Some(Binding {
            commitment,
            // Not recomputable: this instance's masked input never travelled.
            online_commitment: proof.opened_online_commitments()[opened_position],
        });
        opened_position += 1;
    }

    // The online instances: replay each and recompute both commitments.
    for (position, &index) in proof.online_indices().iter().enumerate() {
        let sealed = proof.sealed()[position];
        let rebuilt = instance::rebuild(circuit, parties, index, sealed, &proof.online()[position])
            .map_err(|error| VerifyError::Rebuild {
                instance: index,
                error,
            })?;

        if rebuilt.output != claimed_output {
            return Err(VerifyError::OutputMismatch { instance: index });
        }
        bindings[index] = Some(Binding {
            commitment: rebuilt.commitment,
            online_commitment: rebuilt.online_commitment,
        });
    }

    let bindings: Vec<Binding> = bindings
        .into_iter()
        .map(|binding| binding.expect("every instance is either opened or online"))
        .collect();

    let (derived_online, derived_sealed) =
        proof::derive_in_context(circuit, &parameters, claimed_output, &bindings, context);

    if derived_online != proof.online_indices() || derived_sealed != proof.sealed() {
        return Err(VerifyError::ChallengeMismatch);
    }
    Ok(())
}

/// A compact fingerprint of the bindings, for debugging a challenge mismatch.
///
/// A mismatch says only that the proof does not hash to its own challenge, and
/// the first thing anyone then wants is to compare the two sides' inputs
/// without printing `2M` commitments.
pub fn binding_fingerprint(bindings: &[Binding]) -> [u8; 8] {
    let mut transcript = mih_core::Transcript::new("mih/kkw/fingerprint");
    for binding in bindings {
        transcript.absorb("commitment", binding.commitment.as_bytes());
        transcript.absorb("online", binding.online_commitment.as_bytes());
    }
    transcript.challenge_array::<8>("fingerprint")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prove::Prover;
    use crate::tree::Opening;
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

    fn params() -> Parameters {
        Parameters::new(8, 4, 24, 6)
    }

    #[test]
    fn a_proof_does_not_carry_from_one_context_to_another() {
        // The whole of what Phase 4 needs from this crate. A proof carries a
        // statement, and a statement alone is transferable: anyone holding a
        // proof that some key maps to some image can present it again. Binding
        // external bytes into the challenge is what ties one proof to one
        // occasion, and the tie has to be checked, not merely offered.
        let c = circuit();
        let p = Parameters::new(8, 4, 24, 12);
        let w = witness(0x3c);
        let y = c.evaluate(&w).expect("the witness fits");

        let proof = Prover::new(&c, p)
            .prove_in_context(&w, b"first occasion", &mut prg(4))
            .expect("the witness fits the circuit");

        verify_in_context(&c, p, &y, &proof, b"first occasion").expect("its own context");
        assert_eq!(
            verify_in_context(&c, p, &y, &proof, b"second occasion"),
            Err(VerifyError::ChallengeMismatch)
        );
        assert_eq!(
            verify_in_context(&c, p, &y, &proof, b"first occasion "),
            Err(VerifyError::ChallengeMismatch),
            "a trailing byte is a different context"
        );
        assert_eq!(
            verify(&c, p, &y, &proof),
            Err(VerifyError::ChallengeMismatch),
            "and the context-free verifier is not a way around it"
        );
    }

    #[test]
    fn an_empty_context_is_what_a_plain_proof_uses() {
        // So that the context parameter is additive rather than a second
        // protocol: a proof made by `prove` must verify under `verify`, and
        // equally under an explicitly empty context.
        let c = circuit();
        let p = Parameters::new(8, 4, 24, 12);
        let w = witness(0x3c);
        let y = c.evaluate(&w).expect("the witness fits");

        let proof = Prover::new(&c, p)
            .prove(&w, &mut prg(5))
            .expect("the witness fits the circuit");
        verify(&c, p, &y, &proof).expect("the plain verifier");
        verify_in_context(&c, p, &y, &proof, &[]).expect("an empty context is the same thing");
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
    fn an_honest_proof_verifies_at_several_party_counts() {
        // N matters more here than anywhere earlier: it decides how many
        // parties are opened, whether aux travels, and the shape of both trees.
        let c = circuit();
        for parties in [2usize, 3, 4, 8, 16] {
            let online = crate::params::minimal_online(parties, 40, 8).unwrap();
            let p = Parameters::new(8, parties, 40, online);
            let w = witness(0x42);
            let y = c.evaluate(&w).unwrap();
            let proof = Prover::new(&c, p)
                .prove(&w, &mut prg((parties as u8).wrapping_add(20)))
                .unwrap();
            verify(&c, p, &y, &proof).unwrap_or_else(|e| panic!("N={parties}: {e}"));
        }
    }

    #[test]
    fn a_proof_at_a_published_parameter_set_verifies() {
        // N=4, M=218, tau=65 at 128-bit, from the paper's own table. Slow
        // enough to be the only full-strength case here, and worth having: the
        // small sets above could hide an error that only appears when tau and
        // M are far apart.
        let c = circuit();
        let p = Parameters::new(128, 4, 218, 65);
        let w = witness(0x11);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(21)).unwrap();
        verify(&c, p, &y, &proof).unwrap();
    }

    #[test]
    fn a_sha256_preimage_proof_verifies() {
        let c = sha256_block_circuit();
        let p = Parameters::new(8, 4, 24, 6);
        let w = pad_message(b"the witness");
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(22)).unwrap();
        verify(&c, p, &y, &proof).unwrap();
    }

    #[test]
    fn a_lowmc_preimage_proof_verifies() {
        let lowmc = LowMcParams {
            n: 24,
            k: 24,
            m: 4,
            r: 5,
        };
        let inst = LowMcInstance::generate(lowmc, [3; 32]);
        let c = inst.owf_circuit(&vec![false; lowmc.n]);
        let p = params();
        let key: Vec<bool> = (0..lowmc.k).map(|i| i % 3 == 0).collect();
        let y = c.evaluate(&key).unwrap();
        let proof = Prover::new(&c, p).prove(&key, &mut prg(23)).unwrap();
        verify(&c, p, &y, &proof).unwrap();
    }

    #[test]
    fn a_proof_round_trips_through_its_encoding_and_still_verifies() {
        let c = circuit();
        let p = params();
        let w = witness(0x19);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(24)).unwrap();
        let decoded = Proof::decode(&proof.encode(), ProofShape::new(&c, &p)).unwrap();
        assert_eq!(decoded, proof);
        verify(&c, p, &y, &decoded).unwrap();
    }

    #[test]
    fn a_proof_of_a_different_statement_is_rejected() {
        let c = circuit();
        let p = params();
        let w = witness(0x24);
        let proof = Prover::new(&c, p).prove(&w, &mut prg(25)).unwrap();
        let wrong: Vec<bool> = c.evaluate(&w).unwrap().iter().map(|b| !b).collect();
        assert_eq!(
            verify(&c, p, &wrong, &proof),
            Err(VerifyError::WrongStatement)
        );
    }

    #[test]
    fn a_tampered_cut_and_choose_seed_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x25);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(26)).unwrap();

        let mut seeds = proof.cut_and_choose().seeds().to_vec();
        seeds[0] = [0x9e; SEED_LEN];
        let tampered = Proof::new(
            proof.output().to_vec(),
            proof.online_indices().to_vec(),
            proof.sealed().to_vec(),
            Opening::from_seeds(seeds),
            proof.opened_online_commitments().to_vec(),
            proof.online().to_vec(),
        );
        assert!(
            verify(&c, p, &y, &tampered).is_err(),
            "a changed master seed must be caught"
        );
    }

    #[test]
    fn a_tampered_opened_online_commitment_is_caught() {
        // These are read out of the proof rather than recomputed, so the hash
        // is the only thing standing behind them. Worth its own test.
        let c = circuit();
        let p = params();
        let w = witness(0x26);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(27)).unwrap();

        let mut commitments = proof.opened_online_commitments().to_vec();
        commitments[3] = Commitment([0xaa; COMMITMENT_LEN]);
        let tampered = Proof::new(
            proof.output().to_vec(),
            proof.online_indices().to_vec(),
            proof.sealed().to_vec(),
            proof.cut_and_choose().clone(),
            commitments,
            proof.online().to_vec(),
        );
        assert_eq!(
            verify(&c, p, &y, &tampered),
            Err(VerifyError::ChallengeMismatch)
        );
    }

    #[test]
    fn a_tampered_sealed_commitment_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x27);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(28)).unwrap();

        for which in 0..2 {
            let mut online = proof.online().to_vec();
            if which == 0 {
                online[0].sealed_commitment = Commitment([0xbb; COMMITMENT_LEN]);
            } else {
                online[0].sealed_online_commitment = Commitment([0xcc; COMMITMENT_LEN]);
            }
            let tampered = Proof::new(
                proof.output().to_vec(),
                proof.online_indices().to_vec(),
                proof.sealed().to_vec(),
                proof.cut_and_choose().clone(),
                proof.opened_online_commitments().to_vec(),
                online,
            );
            assert_eq!(
                verify(&c, p, &y, &tampered),
                Err(VerifyError::ChallengeMismatch),
                "sealed commitment {which}"
            );
        }
    }

    #[test]
    fn a_tampered_party_seed_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x28);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(29)).unwrap();

        let mut online = proof.online().to_vec();
        let mut seeds = online[1].party_opening.seeds().to_vec();
        seeds[0] = [0x5e; SEED_LEN];
        online[1].party_opening = Opening::from_seeds(seeds);
        let tampered = Proof::new(
            proof.output().to_vec(),
            proof.online_indices().to_vec(),
            proof.sealed().to_vec(),
            proof.cut_and_choose().clone(),
            proof.opened_online_commitments().to_vec(),
            online,
        );
        assert!(verify(&c, p, &y, &tampered).is_err());
    }

    #[test]
    fn a_tampered_aux_is_caught() {
        let c = circuit();
        let p = params();
        let w = witness(0x29);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(30)).unwrap();

        let mut online = proof.online().to_vec();
        let position = online
            .iter()
            .position(|i| i.aux.is_some())
            .expect("some instance seals a party other than the last");
        let aux = online[position].aux.as_mut().unwrap();
        aux[0] = !aux[0];
        let tampered = Proof::new(
            proof.output().to_vec(),
            proof.online_indices().to_vec(),
            proof.sealed().to_vec(),
            proof.cut_and_choose().clone(),
            proof.opened_online_commitments().to_vec(),
            online,
        );
        assert!(verify(&c, p, &y, &tampered).is_err());
    }

    #[test]
    fn relabelling_the_challenge_is_caught() {
        // The challenge is in the proof so the verifier can rebuild, and is
        // then checked by recomputation.
        let c = circuit();
        let p = params();
        let w = witness(0x2a);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(31)).unwrap();

        let mut sealed = proof.sealed().to_vec();
        sealed[0] = (sealed[0] + 1) % p.parties();
        let mut online = proof.online().to_vec();
        // Keep the shape legal so the failure is the hash and not the structure.
        if crate::instance::aux_travels(sealed[0], p.parties()) && online[0].aux.is_none() {
            online[0].aux = Some(vec![false; c.and_gates() as usize]);
        }
        if !crate::instance::aux_travels(sealed[0], p.parties()) {
            online[0].aux = None;
        }
        let tampered = Proof::new(
            proof.output().to_vec(),
            proof.online_indices().to_vec(),
            sealed,
            proof.cut_and_choose().clone(),
            proof.opened_online_commitments().to_vec(),
            online,
        );
        assert!(verify(&c, p, &y, &tampered).is_err());
    }

    #[test]
    fn a_proof_for_another_circuit_is_rejected() {
        let c = circuit();
        let p = params();
        let w = witness(0x2b);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(32)).unwrap();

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
    fn a_proof_at_different_parameters_is_rejected() {
        let c = circuit();
        let p = params();
        let w = witness(0x2c);
        let y = c.evaluate(&w).unwrap();
        let proof = Prover::new(&c, p).prove(&w, &mut prg(33)).unwrap();
        let other = Parameters::new(8, 4, 25, 6);
        assert!(verify(&c, other, &y, &proof).is_err());
    }

    #[test]
    fn the_sealed_parties_spread_across_the_party_count() {
        // Not a uniformity test of the hash. It checks that the sealed party is
        // actually drawn rather than fixed, which a broken derivation would
        // make invisible — every instance would still verify.
        let c = circuit();
        let p = Parameters::new(8, 4, 218, 65);
        let proof = Prover::new(&c, p)
            .prove(&witness(0x2e), &mut prg(34))
            .unwrap();
        let mut seen = vec![false; p.parties()];
        for &sealed in proof.sealed() {
            seen[sealed] = true;
        }
        assert!(
            seen.iter().all(|s| *s),
            "some party was never sealed: {seen:?}"
        );
    }

    #[test]
    fn the_fingerprint_separates_differing_bindings() {
        let a = Binding {
            commitment: Commitment([1; COMMITMENT_LEN]),
            online_commitment: Commitment([2; COMMITMENT_LEN]),
        };
        let mut b = a.clone();
        assert_eq!(
            binding_fingerprint(&[a.clone()]),
            binding_fingerprint(&[b.clone()])
        );
        b.online_commitment = Commitment([9; COMMITMENT_LEN]);
        assert_ne!(binding_fingerprint(&[a]), binding_fingerprint(&[b]));
    }
}
