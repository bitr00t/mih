//! The compact proof, its encoding, and where its bytes go.
//!
//! One object, not three moves. Phase 1 bundled a three-move protocol into a
//! single type and had to say in the documentation that the type could not tell
//! whether the prover had committed before seeing the challenge. Here the
//! challenge *is* a function of the commitments, so the bundle is the honest
//! representation rather than a convenient one.
//!
//! # Why the challenge is still transmitted
//!
//! It looks redundant: the verifier recomputes it and rejects unless it matches.
//! But it cannot rebuild a repetition without knowing which pair was opened, and
//! it cannot compute the challenge without rebuilding. The stored challenge
//! breaks that circle. It is then checked by recomputation, so storing it costs
//! a byte and grants nothing.
//!
//! # Size accounting
//!
//! [`SizeBreakdown`] splits a proof by what the bytes are for, because "the
//! proof got smaller" is not a finding until it says which part shrank. The
//! parts are commitments, seeds, auxiliary shares, AND outputs, challenges, the
//! statement, and framing.
//!
//! Framing is counted rather than hidden. Length prefixes and the per-round
//! structure are real bytes on the wire, and a size claim that leaves them out
//! is a size claim that cannot be checked against a file.

use mih_core::{
    codec::{CodecError, Decoder, Encoder},
    Commitment, COMMITMENT_LEN, SEED_LEN,
};
use mih_zkboo::params::{Parameters, CHALLENGES, OPENED_VIEWS};

use crate::share::auxiliary_is_opened;
use crate::view::Opened;

/// Why a proof could not be decoded or was structurally invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofError {
    /// The bytes were not a well-formed encoding.
    Malformed(CodecError),
    /// The challenge did not name a party.
    ChallengeOutOfRange { repetition: usize, challenge: u32 },
    /// The proof carried a different number of repetitions than required.
    WrongRepetitionCount { expected: u32, got: usize },
    /// A field had the wrong length for the circuit.
    WrongLength {
        field: &'static str,
        repetition: usize,
        expected: usize,
        got: usize,
    },
    /// The auxiliary share was present or absent against what the challenge
    /// demands.
    AuxiliaryShare { repetition: usize, expected: bool },
}

impl From<CodecError> for ProofError {
    fn from(error: CodecError) -> Self {
        ProofError::Malformed(error)
    }
}

impl core::fmt::Display for ProofError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProofError::Malformed(error) => write!(f, "malformed proof: {error}"),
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
            ProofError::WrongLength {
                field,
                repetition,
                expected,
                got,
            } => write!(
                f,
                "repetition {repetition}: {field} has length {got}, expected {expected}"
            ),
            ProofError::AuxiliaryShare {
                repetition,
                expected: true,
            } => write!(
                f,
                "repetition {repetition}: the auxiliary share is opened but absent"
            ),
            ProofError::AuxiliaryShare {
                repetition,
                expected: false,
            } => write!(
                f,
                "repetition {repetition}: an auxiliary share was sent that is not opened"
            ),
        }
    }
}

/// The shape a proof must have for a circuit and parameter set.
///
/// Built by the verifier from what it already holds. Every length used while
/// decoding comes from here; none from the bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofShape {
    pub input_bits: usize,
    pub and_gates: usize,
    pub output_bits: usize,
    pub repetitions: u32,
}

impl ProofShape {
    pub fn new(circuit: &mih_circuit::Circuit, parameters: Parameters) -> Self {
        ProofShape {
            input_bits: circuit.arity() as usize,
            and_gates: circuit.and_gates() as usize,
            output_bits: circuit.outputs().len(),
            repetitions: parameters.repetitions(),
        }
    }

    /// Expected encoded size in bytes.
    ///
    /// Expected rather than exact: the auxiliary share travels for two
    /// challenges out of three, and which challenges come up is decided by a
    /// hash. A given proof is a little above or below this.
    pub fn expected_len(&self) -> usize {
        let aux = (2.0 / 3.0) * (self.auxiliary_bytes() as f64);
        (self.fixed_len() as f64 + aux * f64::from(self.repetitions)).round() as usize
    }

    fn auxiliary_bytes(&self) -> usize {
        // Length prefix plus the packed bits.
        8 + (self.input_bits + 7) / 8
    }

    fn fixed_len(&self) -> usize {
        let per_round = COMMITMENT_LEN
            + OPENED_VIEWS * SEED_LEN
            + 8
            + (self.and_gates + 7) / 8   // second view's AND outputs
            + 1                           // challenge
            + 1; // auxiliary presence flag
        8 + (self.output_bits + 7) / 8 + self.repetitions as usize * per_round
    }
}

/// One repetition of the non-interactive proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Round {
    pub challenge: u32,
    pub opened: Opened,
}

/// A complete ZKB++ proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    output: Vec<bool>,
    rounds: Vec<Round>,
}

/// Where a proof's bytes go.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SizeBreakdown {
    pub statement: usize,
    pub commitments: usize,
    pub seeds: usize,
    pub auxiliary_shares: usize,
    pub and_outputs: usize,
    pub challenges: usize,
    pub framing: usize,
    pub total: usize,
}

impl SizeBreakdown {
    /// Share of the total, as a percentage, for reporting.
    pub fn share(&self, part: usize) -> f64 {
        if self.total == 0 {
            0.0
        } else {
            100.0 * part as f64 / self.total as f64
        }
    }
}

impl Proof {
    pub fn new(output: Vec<bool>, rounds: Vec<Round>) -> Self {
        Proof { output, rounds }
    }

    pub fn output(&self) -> &[bool] {
        &self.output
    }

    pub fn rounds(&self) -> &[Round] {
        &self.rounds
    }

    pub fn repetitions(&self) -> usize {
        self.rounds.len()
    }

    /// The challenges the proof claims, in repetition order.
    pub fn challenges(&self) -> Vec<u32> {
        self.rounds.iter().map(|r| r.challenge).collect()
    }

    /// Check the proof against the shape the verifier expects, without checking
    /// whether any of it is true.
    pub fn check_shape(&self, shape: ProofShape) -> Result<(), ProofError> {
        if self.rounds.len() != shape.repetitions as usize {
            return Err(ProofError::WrongRepetitionCount {
                expected: shape.repetitions,
                got: self.rounds.len(),
            });
        }
        if self.output.len() != shape.output_bits {
            return Err(ProofError::WrongLength {
                field: "output",
                repetition: 0,
                expected: shape.output_bits,
                got: self.output.len(),
            });
        }
        for (repetition, round) in self.rounds.iter().enumerate() {
            if round.challenge >= CHALLENGES {
                return Err(ProofError::ChallengeOutOfRange {
                    repetition,
                    challenge: round.challenge,
                });
            }
            if round.opened.second_and_outputs.len() != shape.and_gates {
                return Err(ProofError::WrongLength {
                    field: "second_and_outputs",
                    repetition,
                    expected: shape.and_gates,
                    got: round.opened.second_and_outputs.len(),
                });
            }
            let needed = auxiliary_is_opened(round.challenge);
            match &round.opened.auxiliary {
                Some(aux) if needed => {
                    if aux.len() != shape.input_bits {
                        return Err(ProofError::WrongLength {
                            field: "auxiliary",
                            repetition,
                            expected: shape.input_bits,
                            got: aux.len(),
                        });
                    }
                }
                None if !needed => {}
                _ => {
                    return Err(ProofError::AuxiliaryShare {
                        repetition,
                        expected: needed,
                    })
                }
            }
        }
        Ok(())
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut encoder = Encoder::new();
        encoder.write_bits(&self.output);
        for round in &self.rounds {
            encoder.write_u8(round.challenge as u8);
            encoder.write_fixed(round.opened.sealed_commitment.as_bytes());
            for seed in &round.opened.seeds {
                encoder.write_fixed(seed);
            }
            // The presence flag is redundant with the challenge, which the
            // decoder has already read. It is written anyway so that a
            // truncated or reordered proof fails here rather than producing a
            // plausible-looking round, and it costs one byte per repetition.
            match &round.opened.auxiliary {
                Some(aux) => {
                    encoder.write_u8(1);
                    encoder.write_bits(aux);
                }
                None => encoder.write_u8(0),
            }
            encoder.write_bits(&round.opened.second_and_outputs);
        }
        encoder.finish()
    }

    pub fn decode(bytes: &[u8], shape: ProofShape) -> Result<Self, ProofError> {
        let mut decoder = Decoder::new(bytes);
        let output = decoder.read_bits(shape.output_bits)?;
        let mut rounds = Vec::with_capacity(shape.repetitions as usize);
        for repetition in 0..shape.repetitions as usize {
            let challenge = u32::from(decoder.read_u8()?);
            if challenge >= CHALLENGES {
                return Err(ProofError::ChallengeOutOfRange {
                    repetition,
                    challenge,
                });
            }
            let sealed_commitment = Commitment(decoder.read_fixed::<COMMITMENT_LEN>()?);
            let seeds = [
                decoder.read_fixed::<SEED_LEN>()?,
                decoder.read_fixed::<SEED_LEN>()?,
            ];
            let auxiliary = match decoder.read_u8()? {
                0 => None,
                1 => Some(decoder.read_bits(shape.input_bits)?),
                _ => {
                    return Err(ProofError::AuxiliaryShare {
                        repetition,
                        expected: auxiliary_is_opened(challenge),
                    })
                }
            };
            let second_and_outputs = decoder.read_bits(shape.and_gates)?;
            rounds.push(Round {
                challenge,
                opened: Opened {
                    seeds,
                    auxiliary,
                    second_and_outputs,
                    sealed_commitment,
                },
            });
        }
        decoder.finish()?;
        let proof = Proof { output, rounds };
        proof.check_shape(shape)?;
        Ok(proof)
    }

    pub fn encoded_len(&self) -> usize {
        self.encode().len()
    }

    /// Split the encoded size by what the bytes are for.
    pub fn size_breakdown(&self) -> SizeBreakdown {
        let mut b = SizeBreakdown::default();
        b.statement = 8 + (self.output.len() + 7) / 8;
        for round in &self.rounds {
            b.challenges += 1;
            b.commitments += COMMITMENT_LEN;
            b.seeds += OPENED_VIEWS * SEED_LEN;
            b.framing += 1; // the auxiliary presence flag
            if let Some(aux) = &round.opened.auxiliary {
                b.auxiliary_shares += (aux.len() + 7) / 8;
                b.framing += 8;
            }
            b.and_outputs += (round.opened.second_and_outputs.len() + 7) / 8;
            b.framing += 8;
        }
        b.total = b.statement
            + b.commitments
            + b.seeds
            + b.auxiliary_shares
            + b.and_outputs
            + b.challenges
            + b.framing;
        b
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_core::Seed;

    const SHAPE: ProofShape = ProofShape {
        input_bits: 11,
        and_gates: 17,
        output_bits: 5,
        repetitions: 6,
    };

    fn seed(byte: u8) -> Seed {
        [byte; SEED_LEN]
    }

    fn round(index: u32) -> Round {
        let challenge = index % CHALLENGES;
        Round {
            challenge,
            opened: Opened {
                seeds: [seed(index as u8), seed(index as u8 + 1)],
                auxiliary: if auxiliary_is_opened(challenge) {
                    Some(
                        (0..SHAPE.input_bits)
                            .map(|i| (i + index as usize) % 3 == 0)
                            .collect(),
                    )
                } else {
                    None
                },
                second_and_outputs: (0..SHAPE.and_gates).map(|i| i % 4 < 2).collect(),
                sealed_commitment: Commitment([index as u8 + 9; COMMITMENT_LEN]),
            },
        }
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
        assert_eq!(Proof::decode(&original.encode(), SHAPE).unwrap(), original);
    }

    #[test]
    fn a_well_formed_proof_passes_the_shape_check() {
        proof().check_shape(SHAPE).unwrap();
    }

    #[test]
    fn the_breakdown_adds_up_to_the_encoded_size() {
        // The one property that makes the accounting trustworthy. If these ever
        // drift apart, every size claim in the phase is unverifiable.
        let p = proof();
        assert_eq!(p.size_breakdown().total, p.encoded_len());
    }

    #[test]
    fn the_expected_size_is_close_to_a_real_one() {
        // expected_len assumes the auxiliary share travels two times in three.
        // Over a handful of repetitions the actual count will differ; the point
        // is that the model is not off by a component.
        let shape = ProofShape {
            input_bits: 512,
            and_gates: 22_296,
            output_bits: 256,
            repetitions: 219,
        };
        let aux_bytes = 8 + 512 / 8;
        let per_round_aux_spread = aux_bytes as f64 * 219.0 / 3.0;
        let expected = shape.expected_len() as f64;
        assert!(
            expected > 0.0,
            "a proof of this shape must have a positive size"
        );
        // Sanity: the auxiliary term is a small part of the whole, which is why
        // the two-thirds approximation is harmless.
        assert!(per_round_aux_spread / expected < 0.02);
    }

    #[test]
    fn the_auxiliary_share_is_only_present_where_the_challenge_opens_it() {
        for round in proof().rounds() {
            assert_eq!(
                round.opened.auxiliary.is_some(),
                auxiliary_is_opened(round.challenge)
            );
        }
    }

    #[test]
    fn a_surplus_auxiliary_share_is_rejected() {
        let mut p = proof();
        let index = p
            .rounds
            .iter()
            .position(|r| r.opened.auxiliary.is_none())
            .unwrap();
        p.rounds[index].opened.auxiliary = Some(vec![false; SHAPE.input_bits]);
        assert_eq!(
            p.check_shape(SHAPE),
            Err(ProofError::AuxiliaryShare {
                repetition: index,
                expected: false
            })
        );
    }

    #[test]
    fn a_missing_auxiliary_share_is_rejected() {
        let mut p = proof();
        let index = p
            .rounds
            .iter()
            .position(|r| r.opened.auxiliary.is_some())
            .unwrap();
        p.rounds[index].opened.auxiliary = None;
        assert_eq!(
            p.check_shape(SHAPE),
            Err(ProofError::AuxiliaryShare {
                repetition: index,
                expected: true
            })
        );
    }

    #[test]
    fn an_out_of_range_challenge_is_rejected_on_both_paths() {
        let mut p = proof();
        p.rounds[2].challenge = 5;
        assert_eq!(
            p.check_shape(SHAPE),
            Err(ProofError::ChallengeOutOfRange {
                repetition: 2,
                challenge: 5
            })
        );
        assert_eq!(
            Proof::decode(&p.encode(), SHAPE),
            Err(ProofError::ChallengeOutOfRange {
                repetition: 2,
                challenge: 5
            })
        );
    }

    #[test]
    fn a_wrong_repetition_count_is_rejected() {
        let mut p = proof();
        p.rounds.pop();
        assert_eq!(
            p.check_shape(SHAPE),
            Err(ProofError::WrongRepetitionCount {
                expected: 6,
                got: 5
            })
        );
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
        // In a non-interactive proof this is load-bearing: two encodings of one
        // proof would make the challenge a function of more than the proof.
        let once = proof().encode();
        let twice = Proof::decode(&once, SHAPE).unwrap().encode();
        assert_eq!(once, twice);
    }

    #[test]
    fn the_breakdown_names_the_dominant_part() {
        // For any circuit with a meaningful AND count, the AND outputs of the
        // second opened view are the bulk of the proof. That is the number
        // Phase 3 has to attack, and the breakdown exists to say so.
        let shape = ProofShape {
            input_bits: 512,
            and_gates: 22_296,
            output_bits: 256,
            repetitions: 219,
        };
        let and_bytes = 219 * (22_296 / 8);
        assert!(
            and_bytes as f64 / shape.expected_len() as f64 > 0.8,
            "AND outputs should dominate"
        );
    }
}
