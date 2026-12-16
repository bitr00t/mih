//! The proof: structure, challenge derivation, encoding, and where the bytes
//! go.
//!
//! # Five rounds, two challenges
//!
//! Phases 1 to 4 had one challenge. This protocol has two, and that is not a
//! detail of presentation. It's why [`crate::params`] can't use
//! `lambda / log2(N)`.
//!
//! 1. The prover commits to every party's share of the witness, of `Q` and `P`,
//!    and of the multiplication triples.
//! 2. The verifier draws `t` evaluation points and `t` masks.
//! 3. The prover broadcasts every party's `(alpha, beta, v)` at every point.
//! 4. The verifier draws one party per repetition to stay sealed.
//! 5. The prover opens every party but that one.
//!
//! The broadcast in round three is the whole simulated transcript, all `N`
//! parties at once, because the prover simulates all of them and the verifier
//! will recompute all but one of them.
//!
//! # What the verifier recomputes and what it is given
//!
//! Per repetition the proof carries four things: the sealed party's index, its
//! commitment, the all-but-one seed tree opening, and the sealed party's
//! broadcast. Plus the correction share, unless the sealed party is the one
//! holding it.
//!
//! Everything else the verifier rebuilds. From the opening it gets `N - 1`
//! seeds, from each seed that party's shares, from the shares that party's
//! commitment and its broadcast. The sealed party's commitment and broadcast
//! come from the proof. That is enough to re-derive both challenges and compare
//! the second against the transmitted index.
//!
//! # Only the second challenge is transmitted
//!
//! Phases 2 and 3 transmitted the whole challenge and then checked it by
//! recomputation, for a circularity reason: the verifier cannot rebuild without
//! knowing the challenge and cannot compute the challenge without rebuilding.
//!
//! Here the circle is smaller. The first challenge is a hash of the salt, the
//! statement and the `N` party commitments, and the verifier can assemble those
//! `N` commitments as soon as it knows which party is sealed. So the sealed
//! index alone breaks the circle; the points and the masks are derived rather
//! than carried, and the proof is `t` field elements per repetition lighter than
//! the mechanical translation of Phase 3 would have been.
//!
//! # What is bound where
//!
//! The first hash covers the salt, the parameters, the public key, and all `N`
//! party commitments in order. The second covers the first hash and the full
//! broadcast transcript, every party, every point.
//!
//! The second is the one the `1/N` rests on. A prover with a bad witness must
//! fix all `N` parties' broadcasts before learning which stays sealed. Its
//! broadcast transcript does not satisfy `sum v_i = 0`, so it has to lie about
//! one party's `v`, and the lie is caught unless that party is the sealed one.
//! If the broadcast were bound after the sealed index were known, the prover
//! would simply put the discrepancy wherever it was safe.
//!
//! # Size accounting
//!
//! [`SizeBreakdown`] splits the encoded proof by purpose, and a test asserts
//! its total equals the encoded length. Phase 2 established why: a size claim
//! that cannot be checked against a file is not a measurement.

use mih_core::codec::{CodecError, Decoder, Encoder};
use mih_core::commit::{Commitment, COMMITMENT_LEN};
use mih_core::prg::{Seed, SEED_LEN};
use mih_core::transcript::Transcript;
use mih_kkw::tree::Opening;

use crate::field::{Gf256, Gf256Ext};
use crate::instance::{PublicKey, SdParams};
use crate::params::MpcParams;

/// Domain string for the Fiat-Shamir transcript.
pub const PROTOCOL: &str = "mih/sdith/v1";

/// Bytes of salt.
pub const SALT_LEN: usize = 32;

/// Bytes an extension element takes on the wire.
pub const EXT_LEN: usize = 4;

/// Everything both sides need to agree on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// The syndrome decoding instance.
    pub sd: SdParams,
    /// The MPC protocol on top of it.
    pub mpc: MpcParams,
}

impl Params {
    /// Base field elements in one party's share.
    ///
    /// The free part of the witness, then `Q` without its leading one, then
    /// `P`. `S` is not among them: sharing is linear and interpolation is
    /// linear, so each party computes its share of `S` from its share of the
    /// witness. That is what [`crate::share`]'s linearity test is for.
    pub fn base_width(&self) -> usize {
        self.sd.k + 2 * self.sd.w
    }

    /// Extension field elements in one party's share: `a`, `b` and `c` per
    /// evaluation point.
    pub fn ext_width(&self) -> usize {
        3 * self.mpc.points
    }

    /// Where `Q`'s coefficients start in a share.
    pub fn q_offset(&self) -> usize {
        self.sd.k
    }

    /// Where `P`'s coefficients start in a share.
    pub fn p_offset(&self) -> usize {
        self.sd.k + self.sd.w
    }

    /// Check the combination is a protocol at all.
    pub fn validate(&self) {
        self.sd.validate();
        assert!(
            self.mpc.parties >= 2,
            "a sealed party needs someone to hide among"
        );
        assert!(
            self.mpc.parties.is_power_of_two(),
            "the seed tree wants a power of two"
        );
        assert!(self.mpc.points >= 1, "at least one evaluation point");
        assert!(self.mpc.repetitions >= 1, "at least one repetition");
    }
}

/// One party's contribution at one evaluation point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct PartyBroadcast {
    /// `epsilon * S(r) + a`.
    pub alpha: Gf256Ext,
    /// `Q(r) + b`.
    pub beta: Gf256Ext,
    /// The sacrificing residual, which sums to zero over honest parties.
    pub v: Gf256Ext,
}

/// One party's share vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareVector {
    /// Witness, `Q` and `P` coefficients.
    pub base: Vec<Gf256>,
    /// Triple elements, `a`, `b`, `c` per point.
    pub ext: Vec<Gf256Ext>,
}

impl ShareVector {
    /// An all-zero share vector of the right shape.
    pub fn zeros(params: &Params) -> Self {
        ShareVector {
            base: vec![Gf256::ZERO; params.base_width()],
            ext: vec![Gf256Ext::ZERO; params.ext_width()],
        }
    }

    /// Bytes this takes on the wire.
    pub fn encoded_len(params: &Params) -> usize {
        params.base_width() + params.ext_width() * EXT_LEN
    }
}

/// What one repetition carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repetition {
    /// Which party stays sealed. Transmitted, then checked by recomputation.
    pub sealed: u32,
    /// The sealed party's commitment, which the verifier cannot rebuild.
    pub sealed_commitment: Commitment,
    /// The seeds of every party but the sealed one, as a tree opening.
    pub opening: Opening,
    /// The correction share, present unless the sealed party holds it.
    pub correction: Option<ShareVector>,
    /// The sealed party's broadcast, one entry per evaluation point.
    pub sealed_broadcast: Vec<PartyBroadcast>,
}

/// A proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    /// Per-proof salt, so two proofs of the same statement do not collide and
    /// so a multi-target attack cannot amortise. Phase 4 learned this the hard
    /// way from the attack on a saltless relative.
    pub salt: [u8; SALT_LEN],
    /// One entry per repetition.
    pub repetitions: Vec<Repetition>,
}

/// The two challenges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Challenge {
    /// Evaluation points, `points` per repetition.
    pub points: Vec<Vec<Gf256Ext>>,
    /// Masks, `points` per repetition.
    pub masks: Vec<Vec<Gf256Ext>>,
}

/// Start the transcript and bind the statement into it.
pub fn bind_statement(params: &Params, public: &PublicKey, salt: &[u8; SALT_LEN]) -> Transcript {
    let mut transcript = Transcript::new(PROTOCOL);
    transcript.absorb("salt", salt);
    transcript.absorb_u64("m", params.sd.m as u64);
    transcript.absorb_u64("k", params.sd.k as u64);
    transcript.absorb_u64("w", params.sd.w as u64);
    transcript.absorb_u64("d", params.sd.d as u64);
    transcript.absorb_u64("parties", params.mpc.parties as u64);
    transcript.absorb_u64("points", params.mpc.points as u64);
    transcript.absorb_u64("repetitions", params.mpc.repetitions as u64);
    transcript.absorb("seed", public.seed());
    let syndrome: Vec<u8> = public.syndrome().iter().map(|e| e.0).collect();
    transcript.absorb("syndrome", &syndrome);
    transcript
}

/// Derive the first challenge: the evaluation points and the masks.
///
/// Called with every party commitment of every repetition, in order. A point is
/// drawn as four bytes of hash and read as an extension element; a mask the
/// same way. Neither is rejected for being zero.
///
/// A zero mask would make the check vacuous and a zero point would evaluate `F`
/// at a non-root, which is harmless. Rejection sampling here would buy nothing
/// and cost both sides an agreement about how to count attempts, so the
/// probability of a zero mask (`2^-32` per point, `2^-27` across a whole proof)
/// is instead charged to the soundness, where [`crate::params`] already
/// counts a `1/|K|` term per point that dominates it.
pub fn derive_first(
    transcript: &mut Transcript,
    params: &Params,
    commitments: &[Vec<Commitment>],
) -> Challenge {
    assert_eq!(commitments.len(), params.mpc.repetitions);
    for (repetition, per_party) in commitments.iter().enumerate() {
        assert_eq!(per_party.len(), params.mpc.parties);
        transcript.absorb_u64("repetition", repetition as u64);
        for commitment in per_party {
            transcript.absorb("party-commitment", commitment.as_bytes());
        }
    }

    let mut points = Vec::with_capacity(params.mpc.repetitions);
    let mut masks = Vec::with_capacity(params.mpc.repetitions);
    for _ in 0..params.mpc.repetitions {
        let mut these_points = Vec::with_capacity(params.mpc.points);
        let mut these_masks = Vec::with_capacity(params.mpc.points);
        for _ in 0..params.mpc.points {
            these_points.push(draw_ext(transcript, "point"));
            these_masks.push(draw_ext(transcript, "mask"));
        }
        points.push(these_points);
        masks.push(these_masks);
    }
    Challenge { points, masks }
}

/// Derive the second challenge: which party stays sealed, per repetition.
///
/// Called with the whole broadcast transcript. The order is fixed: repetition,
/// then party, then point. Both sides follow it, because two
/// orders would be two protocols.
pub fn derive_second(
    transcript: &mut Transcript,
    params: &Params,
    broadcasts: &[Vec<Vec<PartyBroadcast>>],
) -> Vec<u32> {
    assert_eq!(broadcasts.len(), params.mpc.repetitions);
    for (repetition, per_party) in broadcasts.iter().enumerate() {
        assert_eq!(per_party.len(), params.mpc.parties);
        transcript.absorb_u64("broadcast-repetition", repetition as u64);
        for per_point in per_party {
            assert_eq!(per_point.len(), params.mpc.points);
            for entry in per_point {
                transcript.absorb("alpha", &entry.alpha.to_bytes());
                transcript.absorb("beta", &entry.beta.to_bytes());
                transcript.absorb("v", &entry.v.to_bytes());
            }
        }
    }

    let modulus = u32::try_from(params.mpc.parties).expect("party count fits in u32");
    transcript.challenge_indices("sealed", modulus, params.mpc.repetitions)
}

fn draw_ext(transcript: &mut Transcript, label: &str) -> Gf256Ext {
    let bytes: [u8; EXT_LEN] = transcript.challenge_array(label);
    Gf256Ext::from_bytes(bytes)
}

/// What can be wrong with the bytes of a proof.
///
/// `CodecError` covers running out of input; everything else here is a
/// structural claim the bytes make that the parameters contradict. They are
/// separated because the second kind is attacker-chosen: a sealed index outside
/// the party count, or a seed count that does not match the tree, is a crafted
/// proof rather than a damaged one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// The byte string ended early, or had bytes left over.
    Codec(CodecError),
    /// A sealed party index at or above the party count.
    SealedOutOfRange { sealed: u32, parties: usize },
    /// A tree opening of the wrong length for this party count.
    OpeningLength { got: usize, expected: usize },
    /// A correction flag that was neither present nor absent.
    CorrectionFlag(u8),
    /// Bytes left after the last repetition.
    TrailingBytes(usize),
}

impl From<CodecError> for DecodeError {
    fn from(error: CodecError) -> Self {
        DecodeError::Codec(error)
    }
}

impl core::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DecodeError::Codec(error) => write!(f, "{error}"),
            DecodeError::SealedOutOfRange { sealed, parties } => {
                write!(f, "sealed party {sealed} with only {parties} parties")
            }
            DecodeError::OpeningLength { got, expected } => {
                write!(f, "tree opening of {got} seeds, expected {expected}")
            }
            DecodeError::CorrectionFlag(byte) => {
                write!(f, "correction flag {byte} is neither 0 nor 1")
            }
            DecodeError::TrailingBytes(remaining) => {
                write!(f, "{remaining} bytes left after the last repetition")
            }
        }
    }
}

impl std::error::Error for DecodeError {}

/// Where the bytes of an encoded proof go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeBreakdown {
    /// The salt.
    pub salt: usize,
    /// Sealed party indices.
    pub indices: usize,
    /// Sealed party commitments.
    pub commitments: usize,
    /// Seed tree openings.
    pub openings: usize,
    /// Correction shares.
    pub corrections: usize,
    /// Sealed party broadcasts.
    pub broadcasts: usize,
}

impl SizeBreakdown {
    /// The total, which a test asserts equals the encoded length.
    pub fn total(&self) -> usize {
        self.salt
            + self.indices
            + self.commitments
            + self.openings
            + self.corrections
            + self.broadcasts
    }
}

/// The size breakdown of a proof.
pub fn breakdown(params: &Params, proof: &Proof) -> SizeBreakdown {
    let openings: usize = proof
        .repetitions
        .iter()
        .map(|r| 8 + r.opening.len() * SEED_LEN)
        .sum();
    let corrections = proof
        .repetitions
        .iter()
        .filter(|r| r.correction.is_some())
        .count()
        * (1 + ShareVector::encoded_len(params));
    let present = proof
        .repetitions
        .iter()
        .filter(|r| r.correction.is_none())
        .count();
    SizeBreakdown {
        salt: SALT_LEN,
        indices: 4 * proof.repetitions.len(),
        commitments: COMMITMENT_LEN * proof.repetitions.len(),
        openings,
        corrections: corrections + present,
        broadcasts: proof.repetitions.len() * params.mpc.points * 3 * EXT_LEN,
    }
}

/// The size a proof with these parameters takes, without building one.
///
/// Every repetition is assumed to carry a correction, which is true for all but
/// the `1/N` fraction whose sealed party is the one holding it.
pub fn expected_size(params: &Params) -> usize {
    let per_repetition = 4
        + COMMITMENT_LEN
        + 8
        + log2_parties(params.mpc.parties) * SEED_LEN
        + 1
        + ShareVector::encoded_len(params)
        + params.mpc.points * 3 * EXT_LEN;
    SALT_LEN + params.mpc.repetitions * per_repetition
}

fn log2_parties(parties: usize) -> usize {
    parties.trailing_zeros() as usize
}

/// Encode a proof.
pub fn encode(params: &Params, proof: &Proof) -> Vec<u8> {
    let mut encoder = Encoder::new();
    encoder.write_fixed(&proof.salt);
    for repetition in &proof.repetitions {
        encoder.write_u32(repetition.sealed);
        encoder.write_fixed(repetition.sealed_commitment.as_bytes());
        encoder.write_u64(repetition.opening.len() as u64);
        for seed in repetition.opening.seeds() {
            encoder.write_fixed(seed);
        }
        match &repetition.correction {
            Some(correction) => {
                encoder.write_u8(1);
                write_shares(&mut encoder, correction);
            }
            None => encoder.write_u8(0),
        }
        for entry in &repetition.sealed_broadcast {
            encoder.write_fixed(&entry.alpha.to_bytes());
            encoder.write_fixed(&entry.beta.to_bytes());
            encoder.write_fixed(&entry.v.to_bytes());
        }
    }
    let bytes = encoder.finish();
    debug_assert_eq!(bytes.len(), breakdown(params, proof).total());
    bytes
}

fn write_shares(encoder: &mut Encoder, shares: &ShareVector) {
    for element in &shares.base {
        encoder.write_u8(element.0);
    }
    for element in &shares.ext {
        encoder.write_fixed(&element.to_bytes());
    }
}

/// Decode a proof.
///
/// The parameters say what shape to expect, so a truncated or padded proof is
/// rejected rather than reinterpreted. Nothing here is checked for being a
/// *valid* proof; that is [`crate::verify`]'s job.
pub fn decode(params: &Params, bytes: &[u8]) -> Result<Proof, DecodeError> {
    let mut decoder = Decoder::new(bytes);
    let salt: [u8; SALT_LEN] = decoder.read_fixed()?;
    let expected_opening = log2_parties(params.mpc.parties);

    let mut repetitions = Vec::with_capacity(params.mpc.repetitions);
    for _ in 0..params.mpc.repetitions {
        let sealed = decoder.read_u32()?;
        if sealed as usize >= params.mpc.parties {
            return Err(DecodeError::SealedOutOfRange {
                sealed,
                parties: params.mpc.parties,
            });
        }
        let commitment: [u8; COMMITMENT_LEN] = decoder.read_fixed()?;
        let seed_count = decoder.read_u64()?;
        if seed_count as usize != expected_opening {
            return Err(DecodeError::OpeningLength {
                got: seed_count as usize,
                expected: expected_opening,
            });
        }
        let mut seeds = Vec::with_capacity(expected_opening);
        for _ in 0..expected_opening {
            let seed: Seed = decoder.read_fixed()?;
            seeds.push(seed);
        }
        let correction = match decoder.read_u8()? {
            0 => None,
            1 => Some(read_shares(&mut decoder, params)?),
            other => return Err(DecodeError::CorrectionFlag(other)),
        };
        let mut sealed_broadcast = Vec::with_capacity(params.mpc.points);
        for _ in 0..params.mpc.points {
            let alpha: [u8; EXT_LEN] = decoder.read_fixed()?;
            let beta: [u8; EXT_LEN] = decoder.read_fixed()?;
            let v: [u8; EXT_LEN] = decoder.read_fixed()?;
            sealed_broadcast.push(PartyBroadcast {
                alpha: Gf256Ext::from_bytes(alpha),
                beta: Gf256Ext::from_bytes(beta),
                v: Gf256Ext::from_bytes(v),
            });
        }
        repetitions.push(Repetition {
            sealed,
            sealed_commitment: Commitment(commitment),
            opening: Opening::from_seeds(seeds),
            correction,
            sealed_broadcast,
        });
    }

    if decoder.remaining() != 0 {
        return Err(DecodeError::TrailingBytes(decoder.remaining()));
    }
    Ok(Proof { salt, repetitions })
}

fn read_shares(decoder: &mut Decoder<'_>, params: &Params) -> Result<ShareVector, DecodeError> {
    let mut base = Vec::with_capacity(params.base_width());
    for _ in 0..params.base_width() {
        base.push(Gf256(decoder.read_u8()?));
    }
    let mut ext = Vec::with_capacity(params.ext_width());
    for _ in 0..params.ext_width() {
        let bytes: [u8; EXT_LEN] = decoder.read_fixed()?;
        ext.push(Gf256Ext::from_bytes(bytes));
    }
    Ok(ShareVector { base, ext })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::{SDITH_L1_GF256, TEST_PLAIN};
    use mih_core::prg::Prg;

    fn test_params() -> Params {
        Params {
            sd: TEST_PLAIN,
            mpc: MpcParams {
                parties: 8,
                points: 2,
                repetitions: 3,
            },
        }
    }

    fn sample_proof(params: &Params) -> Proof {
        let mut prg = Prg::from_seed([7u8; SEED_LEN]);
        let mut repetitions = Vec::new();
        for index in 0..params.mpc.repetitions {
            let sealed = (index % params.mpc.parties) as u32;
            let seeds: Vec<Seed> = (0..log2_parties(params.mpc.parties))
                .map(|_| prg.next_seed())
                .collect();
            let correction = if sealed as usize == params.mpc.parties - 1 {
                None
            } else {
                Some(ShareVector {
                    base: (0..params.base_width())
                        .map(|_| Gf256(prg.next_bytes::<1>()[0]))
                        .collect(),
                    ext: (0..params.ext_width())
                        .map(|_| Gf256Ext::from_bytes(prg.next_bytes::<4>()))
                        .collect(),
                })
            };
            let sealed_broadcast = (0..params.mpc.points)
                .map(|_| PartyBroadcast {
                    alpha: Gf256Ext::from_bytes(prg.next_bytes::<4>()),
                    beta: Gf256Ext::from_bytes(prg.next_bytes::<4>()),
                    v: Gf256Ext::from_bytes(prg.next_bytes::<4>()),
                })
                .collect();
            repetitions.push(Repetition {
                sealed,
                sealed_commitment: Commitment(prg.next_bytes::<32>()),
                opening: Opening::from_seeds(seeds),
                correction,
                sealed_broadcast,
            });
        }
        Proof {
            salt: prg.next_bytes::<32>(),
            repetitions,
        }
    }

    #[test]
    fn a_proof_survives_a_round_trip() {
        let params = test_params();
        let proof = sample_proof(&params);
        let bytes = encode(&params, &proof);
        let decoded = decode(&params, &bytes).expect("decodes");
        assert_eq!(decoded, proof);
    }

    #[test]
    fn the_breakdown_adds_up_to_the_encoded_length() {
        // The rule since Phase 2: a size figure that is not checked against the
        // bytes is a model, not a measurement.
        let params = test_params();
        let proof = sample_proof(&params);
        let bytes = encode(&params, &proof);
        let parts = breakdown(&params, &proof);
        assert_eq!(parts.total(), bytes.len());
    }

    #[test]
    fn the_predicted_size_matches_a_real_proof() {
        // `expected_size` assumes every repetition carries a correction. The
        // sample proof seals party 0, 1 and 2 of 8, so all three do, and the
        // prediction should be exact rather than approximately right.
        let params = test_params();
        let proof = sample_proof(&params);
        assert!(proof.repetitions.iter().all(|r| r.correction.is_some()));
        assert_eq!(expected_size(&params), encode(&params, &proof).len());
    }

    #[test]
    fn a_truncated_proof_is_refused_rather_than_reinterpreted() {
        let params = test_params();
        let proof = sample_proof(&params);
        let bytes = encode(&params, &proof);
        for cut in [1usize, 17, bytes.len() / 2, bytes.len() - 1] {
            assert!(
                decode(&params, &bytes[..cut]).is_err(),
                "a proof cut to {cut} bytes should not decode"
            );
        }
        let mut padded = bytes.clone();
        padded.push(0);
        assert!(
            decode(&params, &padded).is_err(),
            "trailing bytes should be refused, not ignored"
        );
    }

    #[test]
    fn a_sealed_index_outside_the_party_count_is_refused() {
        // The index is attacker-controlled and is used to pick which party to
        // skip. Decoding has to bound it, because every later use of it is an
        // index into a vector of that length.
        let params = test_params();
        let mut proof = sample_proof(&params);
        proof.repetitions[0].sealed = params.mpc.parties as u32;
        let bytes = encode(&params, &proof);
        assert!(decode(&params, &bytes).is_err());
    }

    #[test]
    fn the_challenge_depends_on_every_commitment() {
        // Flipping one bit of one party's commitment in one repetition has to
        // move the whole first challenge. If it did not, a prover could swap a
        // party's shares after the points were drawn.
        let params = test_params();
        let mut prg = Prg::from_seed([3u8; SEED_LEN]);
        let (_, public) = crate::instance::generate(params.sd, &mut prg);
        let salt = [1u8; SALT_LEN];

        let commitments: Vec<Vec<Commitment>> = (0..params.mpc.repetitions)
            .map(|_| {
                (0..params.mpc.parties)
                    .map(|_| Commitment(prg.next_bytes::<32>()))
                    .collect()
            })
            .collect();

        let mut transcript = bind_statement(&params, &public, &salt);
        let first = derive_first(&mut transcript, &params, &commitments);

        for repetition in 0..params.mpc.repetitions {
            for party in 0..params.mpc.parties {
                let mut altered = commitments.clone();
                altered[repetition][party].0[0] ^= 1;
                let mut other = bind_statement(&params, &public, &salt);
                let second = derive_first(&mut other, &params, &altered);
                assert_ne!(
                    first.points, second.points,
                    "repetition {repetition} party {party} did not move the challenge"
                );
            }
        }
    }

    #[test]
    fn the_salt_separates_two_proofs_of_the_same_statement() {
        let params = test_params();
        let mut prg = Prg::from_seed([9u8; SEED_LEN]);
        let (_, public) = crate::instance::generate(params.sd, &mut prg);
        let commitments: Vec<Vec<Commitment>> = (0..params.mpc.repetitions)
            .map(|_| {
                (0..params.mpc.parties)
                    .map(|_| Commitment([0u8; 32]))
                    .collect()
            })
            .collect();

        let mut a = bind_statement(&params, &public, &[1u8; SALT_LEN]);
        let mut b = bind_statement(&params, &public, &[2u8; SALT_LEN]);
        let first = derive_first(&mut a, &params, &commitments);
        let second = derive_first(&mut b, &params, &commitments);
        assert_ne!(first.points, second.points);
        assert_ne!(first.masks, second.masks);
    }

    #[test]
    fn the_points_and_the_masks_are_not_the_same_values() {
        // Drawn from the same transcript with different labels. If a refactor
        // ever made the mask equal the point, the check would still pass for
        // honest provers and lose the term `params` charges for guessing it.
        let params = Params {
            sd: TEST_PLAIN,
            mpc: MpcParams {
                parties: 8,
                points: 4,
                repetitions: 4,
            },
        };
        let mut prg = Prg::from_seed([11u8; SEED_LEN]);
        let (_, public) = crate::instance::generate(params.sd, &mut prg);
        let commitments: Vec<Vec<Commitment>> = (0..params.mpc.repetitions)
            .map(|_| {
                (0..params.mpc.parties)
                    .map(|_| Commitment([5u8; 32]))
                    .collect()
            })
            .collect();
        let mut transcript = bind_statement(&params, &public, &[0u8; SALT_LEN]);
        let challenge = derive_first(&mut transcript, &params, &commitments);

        for repetition in 0..params.mpc.repetitions {
            for point in 0..params.mpc.points {
                assert_ne!(
                    challenge.points[repetition][point], challenge.masks[repetition][point],
                    "repetition {repetition} point {point}"
                );
            }
        }
    }

    #[test]
    fn the_second_challenge_depends_on_every_partys_broadcast() {
        // This is the one the 1/N rests on. If a party's broadcast did not
        // reach the hash, the prover could put its lie there after seeing which
        // party was sealed, and the factor would be 1 rather than 1/N.
        let params = test_params();
        let mut prg = Prg::from_seed([13u8; SEED_LEN]);
        let (_, public) = crate::instance::generate(params.sd, &mut prg);
        let broadcasts: Vec<Vec<Vec<PartyBroadcast>>> = (0..params.mpc.repetitions)
            .map(|_| {
                (0..params.mpc.parties)
                    .map(|_| {
                        (0..params.mpc.points)
                            .map(|_| PartyBroadcast {
                                alpha: Gf256Ext::from_bytes(prg.next_bytes::<4>()),
                                beta: Gf256Ext::from_bytes(prg.next_bytes::<4>()),
                                v: Gf256Ext::from_bytes(prg.next_bytes::<4>()),
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();

        let mut transcript = bind_statement(&params, &public, &[0u8; SALT_LEN]);
        let sealed = derive_second(&mut transcript, &params, &broadcasts);
        assert_eq!(sealed.len(), params.mpc.repetitions);
        assert!(sealed.iter().all(|&s| (s as usize) < params.mpc.parties));

        for repetition in 0..params.mpc.repetitions {
            for party in 0..params.mpc.parties {
                let mut altered = broadcasts.clone();
                altered[repetition][party][0].v = altered[repetition][party][0].v + Gf256Ext::ONE;
                let mut other = bind_statement(&params, &public, &[0u8; SALT_LEN]);
                let moved = derive_second(&mut other, &params, &altered);
                assert_ne!(
                    sealed, moved,
                    "repetition {repetition} party {party} did not reach the hash"
                );
            }
        }
    }

    #[test]
    fn the_category_one_proof_is_the_size_the_structure_implies() {
        // Not a claim about the specification's proof size, since this is a
        // flat N-party protocol rather than the hypercube. It's the figure the structure
        // above produces, written down so a later change to the structure
        // cannot move it silently.
        let params = Params {
            sd: SDITH_L1_GF256,
            mpc: MpcParams {
                parties: 256,
                points: 3,
                repetitions: 17,
            },
        };
        params.validate();

        let size = expected_size(&params);
        assert_eq!(
            params.base_width(),
            126 + 2 * 79,
            "the witness free part, Q and P"
        );
        assert_eq!(
            params.ext_width(),
            9,
            "three triple elements at three points"
        );
        assert_eq!(size, 11_201);

        // Where it goes, so the next phase's table can say which part is worth
        // attacking. The seed tree is 256 bytes a repetition and the correction
        // share 320, and together they are most of the proof.
        let per_repetition = (size - SALT_LEN) / params.mpc.repetitions;
        assert_eq!(per_repetition, 657);
        assert!(
            8 * SEED_LEN + ShareVector::encoded_len(&params) > per_repetition / 2,
            "seeds and the correction share should dominate"
        );
    }
}
