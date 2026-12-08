//! The proof object: what the prover produces and the verifier consumes.
//!
//! ZKBoo in Phase 1 is a three-move protocol. The prover sends three
//! commitments per repetition, the verifier answers with one challenge per
//! repetition, and the prover opens the two views the challenge selects. The
//! type here bundles all three moves into one transmittable object.
//!
//! Bundling is a presentation choice and it has a cost worth naming: a
//! [`Proof`] cannot distinguish a prover who committed before seeing the
//! challenge from one who did not. That ordering is enforced by the protocol in
//! the prover and verifier modules, not by this type. Phase 2 removes the
//! question entirely by deriving the challenge from the commitments, at which
//! point the bundle is the honest representation rather than a convenient one.
//!
//! Everything here is about representation: structure, canonical bytes, and
//! bounds checking on decode. Nothing in this module knows whether a proof is
//! *correct*; that is the verifier's job.

use mih_core::{
    codec::{CodecError, Decoder, Encoder},
    Commitment, COMMITMENT_LEN,
};

use crate::params::{Parameters, CHALLENGES, OPENED_VIEWS, PARTIES};
use crate::view::{View, ViewError, ViewShape};

/// Why a proof could not be decoded or was structurally invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofError {
    /// The bytes were not a well-formed encoding.
    Malformed(CodecError),
    /// A view inside the proof was not well-formed.
    BadView(ViewError),
    /// The challenge did not name a party.
    ChallengeOutOfRange { repetition: usize, challenge: u32 },
    /// The proof carried a different number of repetitions than the parameters
    /// require.
    WrongRepetitionCount { expected: u32, got: usize },
    /// The claimed output had the wrong width for the circuit.
    WrongOutputLength { expected: usize, got: usize },
}

impl From<CodecError> for ProofError {
    fn from(error: CodecError) -> Self {
        ProofError::Malformed(error)
    }
}

impl From<ViewError> for ProofError {
    fn from(error: ViewError) -> Self {
        ProofError::BadView(error)
    }
}

impl core::fmt::Display for ProofError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProofError::Malformed(error) => write!(f, "malformed proof: {error}"),
            ProofError::BadView(error) => write!(f, "{error}"),
            ProofError::ChallengeOutOfRange {
                repetition,
                challenge,
            } => write!(
                f,
                "repetition {repetition} has challenge {challenge}, which names no party"
            ),
            ProofError::WrongRepetitionCount { expected, got } => write!(
                f,
                "parameters require {expected} repetitions, proof carries {got}"
            ),
            ProofError::WrongOutputLength { expected, got } => write!(
                f,
                "circuit produces {expected} output bits, proof claims {got}"
            ),
        }
    }
}

/// The shape a proof must have for a given circuit and parameter set.
///
/// The verifier builds this from the circuit and the parameters it already
/// holds, before it looks at the proof. Every length used while decoding comes
/// from here and none from the proof itself, because a length read out of an
/// untrusted encoding is a length an adversary picked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofShape {
    pub view: ViewShape,
    pub output_bits: usize,
    pub repetitions: u32,
}

impl ProofShape {
    pub fn new(circuit: &mih_circuit::Circuit, parameters: Parameters) -> Self {
        ProofShape {
            view: ViewShape::of(circuit),
            output_bits: circuit.outputs().len(),
            repetitions: parameters.repetitions(),
        }
    }

    /// Bytes a proof of this shape occupies once encoded.
    pub fn encoded_len(&self) -> usize {
        // Each opened view is embedded as a length-prefixed byte string, so it
        // costs its own encoding plus the eight-byte prefix.
        let round = PARTIES * COMMITMENT_LEN
            + PARTIES * (8 + (self.output_bits + 7) / 8)
            + 4
            + OPENED_VIEWS * (8 + self.view.encoded_len());
        // Claimed output, then the rounds.
        8 + (self.output_bits + 7) / 8 + self.repetitions as usize * round
    }
}

/// One repetition of the protocol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Round {
    commitments: [Commitment; PARTIES],
    /// Each party's share of the circuit output.
    ///
    /// All three, including the one whose view stays sealed. The verifier needs
    /// them to check two separate things: that the three shares reconstruct to
    /// the claimed output, and that the two opened views really do produce the
    /// shares attributed to them. Without the third share the first check is
    /// impossible; without the opened views the second is, and a prover could
    /// simply state whatever shares reconstruct to the answer.
    output_shares: [Vec<bool>; PARTIES],
    challenge: u32,
    /// The opened views, for party `challenge` and party `challenge + 1`.
    ///
    /// Only adjacent pairs ever appear, because the AND rule lets party `i` be
    /// checked exactly when `i` and `i + 1` are both open. Storing the pair in
    /// that order means the verifier never has to work out which is which.
    opened: [View; OPENED_VIEWS],
}

impl Round {
    pub fn new(
        commitments: [Commitment; PARTIES],
        output_shares: [Vec<bool>; PARTIES],
        challenge: u32,
        opened: [View; OPENED_VIEWS],
    ) -> Self {
        Round {
            commitments,
            output_shares,
            challenge,
            opened,
        }
    }

    pub fn commitments(&self) -> &[Commitment; PARTIES] {
        &self.commitments
    }

    pub fn output_shares(&self) -> &[Vec<bool>; PARTIES] {
        &self.output_shares
    }

    /// The output share attributed to one party.
    pub fn output_share(&self, party: usize) -> &[bool] {
        &self.output_shares[party % PARTIES]
    }

    /// Which party's computation this round lets the verifier check.
    pub fn challenge(&self) -> u32 {
        self.challenge
    }

    /// Party indices of the two opened views, in the order they are stored.
    pub fn opened_parties(&self) -> [usize; OPENED_VIEWS] {
        let first = self.challenge as usize % PARTIES;
        [first, (first + 1) % PARTIES]
    }

    /// The view of the party named by the challenge.
    pub fn first_view(&self) -> &View {
        &self.opened[0]
    }

    /// The view of its successor, whose values the AND rule also needs.
    pub fn second_view(&self) -> &View {
        &self.opened[1]
    }

    pub fn opened(&self) -> &[View; OPENED_VIEWS] {
        &self.opened
    }

    /// The commitment that the view at `slot` must open.
    pub fn commitment_for(&self, slot: usize) -> &Commitment {
        &self.commitments[self.opened_parties()[slot]]
    }

    fn encode_into(&self, encoder: &mut Encoder) {
        for commitment in &self.commitments {
            encoder.write_fixed(commitment.as_bytes());
        }
        for share in &self.output_shares {
            encoder.write_bits(share);
        }
        encoder.write_u32(self.challenge);
        for view in &self.opened {
            encoder.write_bytes(&view.encode());
        }
    }

    fn decode_from(
        decoder: &mut Decoder<'_>,
        shape: ViewShape,
        output_bits: usize,
        repetition: usize,
    ) -> Result<Self, ProofError> {
        let mut commitments = [Commitment([0u8; COMMITMENT_LEN]); PARTIES];
        for commitment in commitments.iter_mut() {
            *commitment = Commitment(decoder.read_fixed::<COMMITMENT_LEN>()?);
        }
        let mut output_shares = [Vec::new(), Vec::new(), Vec::new()];
        for share in output_shares.iter_mut() {
            *share = decoder.read_bits(output_bits)?;
            if share.len() != output_bits {
                return Err(ProofError::WrongOutputLength {
                    expected: output_bits,
                    got: share.len(),
                });
            }
        }
        let challenge = decoder.read_u32()?;
        if challenge >= CHALLENGES {
            return Err(ProofError::ChallengeOutOfRange {
                repetition,
                challenge,
            });
        }
        let first = View::decode(decoder.read_bytes(shape.encoded_len())?, shape)?;
        let second = View::decode(decoder.read_bytes(shape.encoded_len())?, shape)?;
        Ok(Round {
            commitments,
            output_shares,
            challenge,
            opened: [first, second],
        })
    }
}

/// A complete ZKBoo proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    output: Vec<bool>,
    rounds: Vec<Round>,
}

impl Proof {
    pub fn new(output: Vec<bool>, rounds: Vec<Round>) -> Self {
        Proof { output, rounds }
    }

    /// The circuit output the prover claims its witness produces.
    ///
    /// Part of the statement, not of the argument: the verifier compares this
    /// against the value it was asked about, and separately checks that the
    /// opened views reconstruct to it.
    pub fn output(&self) -> &[bool] {
        &self.output
    }

    pub fn rounds(&self) -> &[Round] {
        &self.rounds
    }

    pub fn repetitions(&self) -> usize {
        self.rounds.len()
    }

    /// Check the proof against the shape the verifier expects, without looking
    /// at whether any of it is correct.
    ///
    /// Separated from verification so that a malformed proof and a false proof
    /// are distinguishable. They are very different events: one is a bug or a
    /// truncated transmission, the other is an attack or a real disagreement.
    pub fn check_shape(&self, shape: ProofShape) -> Result<(), ProofError> {
        if self.rounds.len() != shape.repetitions as usize {
            return Err(ProofError::WrongRepetitionCount {
                expected: shape.repetitions,
                got: self.rounds.len(),
            });
        }
        if self.output.len() != shape.output_bits {
            return Err(ProofError::WrongOutputLength {
                expected: shape.output_bits,
                got: self.output.len(),
            });
        }
        for (index, round) in self.rounds.iter().enumerate() {
            if round.challenge >= CHALLENGES {
                return Err(ProofError::ChallengeOutOfRange {
                    repetition: index,
                    challenge: round.challenge,
                });
            }
            for share in &round.output_shares {
                if share.len() != shape.output_bits {
                    return Err(ProofError::WrongOutputLength {
                        expected: shape.output_bits,
                        got: share.len(),
                    });
                }
            }
            for view in &round.opened {
                if view.shape() != shape.view {
                    return Err(ProofError::BadView(ViewError::WrongLength {
                        field: "view",
                        expected: shape.view.and_gates,
                        got: view.shape().and_gates,
                    }));
                }
            }
        }
        Ok(())
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut encoder = Encoder::new();
        encoder.write_bits(&self.output);
        for round in &self.rounds {
            round.encode_into(&mut encoder);
        }
        encoder.finish()
    }

    pub fn decode(bytes: &[u8], shape: ProofShape) -> Result<Self, ProofError> {
        let mut decoder = Decoder::new(bytes);
        let output = decoder.read_bits(shape.output_bits)?;
        if output.len() != shape.output_bits {
            return Err(ProofError::WrongOutputLength {
                expected: shape.output_bits,
                got: output.len(),
            });
        }
        let mut rounds = Vec::with_capacity(shape.repetitions as usize);
        for repetition in 0..shape.repetitions as usize {
            rounds.push(Round::decode_from(
                &mut decoder,
                shape.view,
                shape.output_bits,
                repetition,
            )?);
        }
        decoder.finish()?;
        Ok(Proof { output, rounds })
    }

    /// Size of the encoded proof in bytes.
    pub fn encoded_len(&self) -> usize {
        self.encode().len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_core::{Seed, SEED_LEN};

    const SHAPE: ProofShape = ProofShape {
        view: ViewShape {
            input_bits: 11,
            and_gates: 17,
        },
        output_bits: 5,
        repetitions: 4,
    };

    fn seed(byte: u8) -> Seed {
        [byte; SEED_LEN]
    }

    fn view(byte: u8) -> View {
        View::new(
            seed(byte),
            (0..SHAPE.view.input_bits).map(|i| i % 3 == 0).collect(),
            (0..SHAPE.view.and_gates).map(|i| i % 4 < 2).collect(),
        )
    }

    fn output_share(byte: u8) -> Vec<bool> {
        (0..SHAPE.output_bits)
            .map(|i| (byte as usize + i) % 3 == 0)
            .collect()
    }

    fn round(index: u32) -> Round {
        let challenge = index % CHALLENGES;
        Round::new(
            [
                Commitment([index as u8; COMMITMENT_LEN]),
                Commitment([index as u8 + 1; COMMITMENT_LEN]),
                Commitment([index as u8 + 2; COMMITMENT_LEN]),
            ],
            [
                output_share(index as u8),
                output_share(index as u8 + 1),
                output_share(index as u8 + 2),
            ],
            challenge,
            [view(index as u8 * 2), view(index as u8 * 2 + 1)],
        )
    }

    fn proof() -> Proof {
        Proof::new(
            (0..SHAPE.output_bits).map(|i| i % 2 == 0).collect(),
            (0..SHAPE.repetitions).map(round).collect(),
        )
    }

    #[test]
    fn a_proof_round_trips() {
        let original = proof();
        let decoded = Proof::decode(&original.encode(), SHAPE).unwrap();
        assert_eq!(decoded, original);
    }

    #[test]
    fn encoded_length_is_predictable_from_the_shape() {
        assert_eq!(proof().encoded_len(), SHAPE.encoded_len());
    }

    #[test]
    fn a_well_formed_proof_passes_the_shape_check() {
        proof().check_shape(SHAPE).unwrap();
    }

    #[test]
    fn opened_parties_are_always_adjacent() {
        for challenge in 0..CHALLENGES {
            let r = Round::new(
                [Commitment([0; COMMITMENT_LEN]); PARTIES],
                [output_share(0), output_share(1), output_share(2)],
                challenge,
                [view(1), view(2)],
            );
            let [first, second] = r.opened_parties();
            assert_eq!(first, challenge as usize);
            assert_eq!(second, (challenge as usize + 1) % PARTIES);
            assert_ne!(first, second);
        }
    }

    #[test]
    fn each_opened_view_is_matched_with_its_own_commitment() {
        // The slot-to-party mapping is the thing a verifier gets wrong once and
        // then debugs for an hour, so it is pinned here.
        let r = Round::new(
            [
                Commitment([10; COMMITMENT_LEN]),
                Commitment([20; COMMITMENT_LEN]),
                Commitment([30; COMMITMENT_LEN]),
            ],
            [output_share(0), output_share(1), output_share(2)],
            2,
            [view(1), view(2)],
        );
        assert_eq!(r.commitment_for(0), &Commitment([30; COMMITMENT_LEN]));
        assert_eq!(r.commitment_for(1), &Commitment([10; COMMITMENT_LEN]));
    }

    #[test]
    fn an_out_of_range_challenge_is_rejected_on_decode_and_on_check() {
        let mut broken = proof();
        broken.rounds[1].challenge = 3;
        assert_eq!(
            broken.check_shape(SHAPE),
            Err(ProofError::ChallengeOutOfRange {
                repetition: 1,
                challenge: 3
            })
        );
        assert_eq!(
            Proof::decode(&broken.encode(), SHAPE),
            Err(ProofError::ChallengeOutOfRange {
                repetition: 1,
                challenge: 3
            })
        );
    }

    #[test]
    fn a_wrong_repetition_count_is_rejected() {
        let mut short = proof();
        short.rounds.pop();
        assert_eq!(
            short.check_shape(SHAPE),
            Err(ProofError::WrongRepetitionCount {
                expected: 4,
                got: 3
            })
        );
        // On decode the shortfall surfaces as a truncated encoding, because the
        // repetition count comes from the shape and never from the bytes.
        assert!(matches!(
            Proof::decode(&short.encode(), SHAPE),
            Err(ProofError::Malformed(CodecError::UnexpectedEnd { .. }))
        ));
    }

    #[test]
    fn a_wrong_output_width_is_rejected() {
        let mut wide = proof();
        wide.output.push(true);
        assert_eq!(
            wide.check_shape(SHAPE),
            Err(ProofError::WrongOutputLength {
                expected: 5,
                got: 6
            })
        );
    }

    #[test]
    fn views_of_the_wrong_circuit_are_rejected() {
        let mut wrong = proof();
        wrong.rounds[0].opened[0] = View::new(seed(1), vec![false; 11], vec![false; 16]);
        assert!(matches!(
            wrong.check_shape(SHAPE),
            Err(ProofError::BadView(ViewError::WrongLength { .. }))
        ));
    }

    #[test]
    fn trailing_bytes_are_rejected() {
        let mut bytes = proof().encode();
        bytes.push(0);
        assert!(matches!(
            Proof::decode(&bytes, SHAPE),
            Err(ProofError::Malformed(CodecError::TrailingBytes { .. }))
        ));
    }

    #[test]
    fn encoding_is_canonical() {
        // Two encodings of the same proof would make the Phase 2 challenge a
        // function of more than the proof.
        let p = proof();
        let once = p.encode();
        let twice = Proof::decode(&once, SHAPE).unwrap().encode();
        assert_eq!(once, twice);
    }

    #[test]
    fn a_real_sized_proof_is_smaller_than_the_naive_baseline() {
        // Phase 0 costed a view as the input share plus tape plus broadcast.
        // Carrying a seed instead of the tape is the one saving ZKBoo already
        // makes, and it should be worth roughly the tape.
        let shape = ProofShape {
            view: ViewShape {
                input_bits: 512,
                and_gates: 22_296,
            },
            output_bits: 256,
            repetitions: 219,
        };
        let naive_view_bits = 512 + 2 * 22_296;
        let naive = 219 * (2 * ((naive_view_bits + 7) / 8) + 3 * COMMITMENT_LEN);
        assert!(
            shape.encoded_len() < naive,
            "{} should be below the {naive} byte baseline",
            shape.encoded_len()
        );
        // Not a rounding artefact: the saving is close to one tape per view.
        let saved = naive - shape.encoded_len();
        let tapes = 219 * 2 * (22_296 / 8);
        assert!(saved > tapes * 9 / 10, "saved {saved}, tapes are {tapes}");
    }
}
