//! Party views: what gets committed to, and what gets opened.
//!
//! A view is everything one simulated party saw. In ZKBoo that is its input
//! share, its randomness, and the value it produced at every AND gate. The
//! prover commits to all three views per repetition and opens two, so the view
//! is simultaneously the unit of commitment and the unit of disclosure.
//!
//! # What is stored and what is recomputed
//!
//! The randomness tape is not stored. It is expanded from a 32-byte seed, and
//! the seed is what the view carries. For SHA-256 that replaces 22,296 bits of
//! tape with 256 bits of seed, per party, per repetition. The same idea applied
//! to the rest of the view is what Phase 2 is largely about; here it is taken
//! only where ZKBoo already takes it.
//!
//! The output share is not stored either: it follows from the input share and
//! the AND outputs by rerunning the linear gates, which is exactly what the
//! verifier will do anyway.
//!
//! # What a seed unlocks
//!
//! One seed per party per repetition, and it has to yield two things: the tape,
//! and the randomness that hides the commitment. Both are drawn from the same
//! stream in a fixed order, tape first and opening second, and
//! [`PartyRandomness::expand`] is the only place that order is written down.
//!
//! This is why the expansion lives here rather than next to the gate rules. The
//! decomposition does not care where tapes come from; it takes the bits it is
//! given. What a seed unlocks is a property of the view, because the seed is in
//! the view, and revealing the view therefore reveals both the tape and the
//! opening. Keeping the layout in one place is what stops the prover and the
//! verifier from disagreeing about which bytes are which.

use mih_core::{
    codec::{CodecError, Decoder, Encoder},
    commit, verify, Commitment, Position, Prg, Seed, OPENING_LEN, SEED_LEN,
};

/// Everything a party seed expands to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartyRandomness {
    /// One bit per AND gate.
    pub tape: Vec<bool>,
    /// Hiding randomness for this party's commitment.
    pub opening: [u8; OPENING_LEN],
}

impl PartyRandomness {
    /// Expand a seed into a tape and an opening, in that order.
    ///
    /// The order is the contract. Drawing the opening first would silently
    /// shift every tape bit, and the symptom would be proofs that fail to
    /// verify with no indication why.
    pub fn expand(seed: &Seed, and_gates: usize) -> Self {
        let mut prg = Prg::from_seed(*seed);
        let tape = prg.tape(and_gates);
        let opening = prg.next_bytes::<OPENING_LEN>();
        PartyRandomness { tape, opening }
    }
}

/// Why a view could not be decoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewError {
    /// The bytes were not a well-formed encoding.
    Malformed(CodecError),
    /// A field had the wrong length for the circuit it claims to belong to.
    WrongLength {
        field: &'static str,
        expected: usize,
        got: usize,
    },
}

impl From<CodecError> for ViewError {
    fn from(error: CodecError) -> Self {
        ViewError::Malformed(error)
    }
}

impl core::fmt::Display for ViewError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ViewError::Malformed(error) => write!(f, "malformed view: {error}"),
            ViewError::WrongLength {
                field,
                expected,
                got,
            } => write!(
                f,
                "view field {field} has length {got}, expected {expected}"
            ),
        }
    }
}

/// The shape a view must have for a given circuit.
///
/// Carried separately from the view because the verifier knows the circuit
/// before it sees the proof, and a length that comes out of the proof itself is
/// a length an adversary chose.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewShape {
    pub input_bits: usize,
    pub and_gates: usize,
}

impl ViewShape {
    pub fn of(circuit: &mih_circuit::Circuit) -> Self {
        ViewShape {
            input_bits: circuit.arity() as usize,
            and_gates: circuit.and_gates() as usize,
        }
    }

    /// Bytes a view of this shape occupies once encoded.
    pub fn encoded_len(&self) -> usize {
        // seed, then two length-prefixed bit strings.
        SEED_LEN + 8 + (self.input_bits + 7) / 8 + 8 + (self.and_gates + 7) / 8
    }
}

/// One party's view of one execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View {
    seed: Seed,
    input_share: Vec<bool>,
    and_outputs: Vec<bool>,
}

impl View {
    pub fn new(seed: Seed, input_share: Vec<bool>, and_outputs: Vec<bool>) -> Self {
        View {
            seed,
            input_share,
            and_outputs,
        }
    }

    pub fn seed(&self) -> &Seed {
        &self.seed
    }

    pub fn input_share(&self) -> &[bool] {
        &self.input_share
    }

    /// The value this party produced at each AND gate, in gate order.
    pub fn and_outputs(&self) -> &[bool] {
        &self.and_outputs
    }

    pub fn shape(&self) -> ViewShape {
        ViewShape {
            input_bits: self.input_share.len(),
            and_gates: self.and_outputs.len(),
        }
    }

    /// Recover this party's tape and opening from the seed it carries.
    pub fn randomness(&self) -> PartyRandomness {
        PartyRandomness::expand(&self.seed, self.and_outputs.len())
    }

    /// Canonical encoding, which is what gets committed to and what gets
    /// transmitted.
    pub fn encode(&self) -> Vec<u8> {
        let mut encoder = Encoder::new();
        encoder.write_fixed(&self.seed);
        encoder.write_bits(&self.input_share);
        encoder.write_bits(&self.and_outputs);
        encoder.finish()
    }

    /// Decode a view, checking it against the shape the circuit demands.
    pub fn decode(bytes: &[u8], shape: ViewShape) -> Result<Self, ViewError> {
        let mut decoder = Decoder::new(bytes);
        let seed: Seed = decoder.read_fixed::<SEED_LEN>()?;
        let input_share = decoder.read_bits(shape.input_bits)?;
        let and_outputs = decoder.read_bits(shape.and_gates)?;
        decoder.finish()?;

        if input_share.len() != shape.input_bits {
            return Err(ViewError::WrongLength {
                field: "input_share",
                expected: shape.input_bits,
                got: input_share.len(),
            });
        }
        if and_outputs.len() != shape.and_gates {
            return Err(ViewError::WrongLength {
                field: "and_outputs",
                expected: shape.and_gates,
                got: and_outputs.len(),
            });
        }
        Ok(View {
            seed,
            input_share,
            and_outputs,
        })
    }

    /// Commit to this view at a position in the proof.
    ///
    /// The opening comes from the view's own seed, so opening the view opens
    /// the commitment too and nothing extra has to be transmitted. The position
    /// is bound in by the commitment scheme, so a view committed as party 1 of
    /// repetition 7 is not a valid opening anywhere else.
    pub fn commit(&self, position: Position) -> Commitment {
        commit(&self.randomness().opening, position, &self.encode())
    }

    /// Check a commitment against this view.
    pub fn verify_commitment(&self, commitment: &Commitment, position: Position) -> bool {
        verify(
            commitment,
            &self.randomness().opening,
            position,
            &self.encode(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_circuit::CircuitBuilder;
    use mih_core::CodecError;

    const SHAPE: ViewShape = ViewShape {
        input_bits: 13,
        and_gates: 20,
    };

    fn view(seed_byte: u8) -> View {
        View::new(
            [seed_byte; SEED_LEN],
            (0..SHAPE.input_bits).map(|i| i % 3 == 0).collect(),
            (0..SHAPE.and_gates).map(|i| i % 5 < 2).collect(),
        )
    }

    const POS: Position = Position {
        repetition: 7,
        party: 1,
    };

    #[test]
    fn seed_expansion_is_deterministic_and_ordered() {
        let a = PartyRandomness::expand(&[4; SEED_LEN], 100);
        let b = PartyRandomness::expand(&[4; SEED_LEN], 100);
        assert_eq!(a, b);
        assert_eq!(a.tape.len(), 100);

        // Tape first: a longer tape must start with the shorter one, or the
        // convention is not the one documented.
        let longer = PartyRandomness::expand(&[4; SEED_LEN], 400);
        assert_eq!(a.tape, longer.tape[..100]);
        // And the opening then differs, because it sits after the tape.
        assert_ne!(a.opening, longer.opening);
    }

    #[test]
    fn different_seeds_give_different_randomness() {
        let a = PartyRandomness::expand(&[1; SEED_LEN], 64);
        let b = PartyRandomness::expand(&[2; SEED_LEN], 64);
        assert_ne!(a.tape, b.tape);
        assert_ne!(a.opening, b.opening);
    }

    #[test]
    fn a_view_round_trips() {
        let original = view(9);
        let decoded = View::decode(&original.encode(), SHAPE).unwrap();
        assert_eq!(decoded, original);
    }

    #[test]
    fn round_trips_at_awkward_lengths() {
        for input_bits in [0usize, 1, 7, 8, 9] {
            for and_gates in [0usize, 1, 7, 8, 9] {
                let shape = ViewShape {
                    input_bits,
                    and_gates,
                };
                let v = View::new(
                    [3; SEED_LEN],
                    (0..input_bits).map(|i| i % 2 == 0).collect(),
                    (0..and_gates).map(|i| i % 3 == 0).collect(),
                );
                assert_eq!(v.encode().len(), shape.encoded_len());
                assert_eq!(View::decode(&v.encode(), shape).unwrap(), v);
            }
        }
    }

    #[test]
    fn encoded_length_is_predictable() {
        // The verifier allocates against this, and Phase 2 reports its savings
        // against it, so it must be computable without having the view.
        assert_eq!(view(1).encode().len(), SHAPE.encoded_len());
    }

    #[test]
    fn decoding_against_the_wrong_shape_fails() {
        let bytes = view(2).encode();
        let wrong = ViewShape {
            input_bits: 12,
            and_gates: 20,
        };
        assert!(View::decode(&bytes, wrong).is_err());
    }

    #[test]
    fn truncated_and_extended_encodings_are_rejected() {
        let bytes = view(3).encode();
        assert!(matches!(
            View::decode(&bytes[..bytes.len() - 1], SHAPE),
            Err(ViewError::Malformed(CodecError::UnexpectedEnd { .. }))
        ));

        let mut extended = bytes.clone();
        extended.push(0);
        assert!(matches!(
            View::decode(&extended, SHAPE),
            Err(ViewError::Malformed(CodecError::TrailingBytes { .. }))
        ));
    }

    #[test]
    fn a_view_verifies_against_its_own_commitment() {
        let v = view(4);
        let c = v.commit(POS);
        assert!(v.verify_commitment(&c, POS));
    }

    #[test]
    fn commitments_are_bound_to_their_position() {
        let v = view(5);
        let c = v.commit(POS);
        assert!(!v.verify_commitment(
            &c,
            Position {
                repetition: 8,
                party: 1
            }
        ));
        assert!(!v.verify_commitment(
            &c,
            Position {
                repetition: 7,
                party: 2
            }
        ));
    }

    #[test]
    fn changing_any_field_changes_the_commitment() {
        let base = view(6);
        let c = base.commit(POS);

        let mut other_seed = base.clone();
        other_seed = View::new(
            [99; SEED_LEN],
            other_seed.input_share().to_vec(),
            other_seed.and_outputs().to_vec(),
        );
        assert!(!other_seed.verify_commitment(&c, POS));

        let mut share = base.input_share().to_vec();
        share[0] = !share[0];
        let other_share = View::new(*base.seed(), share, base.and_outputs().to_vec());
        assert!(!other_share.verify_commitment(&c, POS));

        let mut outputs = base.and_outputs().to_vec();
        outputs[3] = !outputs[3];
        let other_outputs = View::new(*base.seed(), base.input_share().to_vec(), outputs);
        assert!(!other_outputs.verify_commitment(&c, POS));
    }

    #[test]
    fn identical_views_at_different_positions_commit_differently() {
        // Otherwise a prover could move a valid opening from one slot to
        // another after seeing the challenge.
        let v = view(7);
        let a = v.commit(Position {
            repetition: 0,
            party: 0,
        });
        let b = v.commit(Position {
            repetition: 0,
            party: 1,
        });
        let c = v.commit(Position {
            repetition: 1,
            party: 0,
        });
        assert_ne!(a, b);
        assert_ne!(a, c);
        assert_ne!(b, c);
    }

    #[test]
    fn the_tape_in_a_view_is_the_one_the_seed_gives() {
        // The verifier recomputes the tape from the seed it reads out of the
        // view. If this drifted from what the prover used, every proof would
        // fail and the reason would be invisible.
        let v = view(8);
        let expected = PartyRandomness::expand(v.seed(), SHAPE.and_gates);
        assert_eq!(v.randomness(), expected);
        assert_eq!(v.randomness().tape.len(), SHAPE.and_gates);
    }

    #[test]
    fn shape_matches_the_circuit_it_came_from() {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.and(x, y);
        let w = b.and(z, x);
        b.output(w);
        let circuit = b.build();
        let shape = ViewShape::of(&circuit);
        assert_eq!(shape.input_bits, 2);
        assert_eq!(shape.and_gates, 2);
    }

    #[test]
    fn a_seed_is_much_smaller_than_the_tape_it_replaces() {
        // The reason the seed is in the view at all. For SHA-256 the tape is
        // 22,296 bits per party per repetition; the seed is 256.
        let and_gates = 22_296;
        let randomness = PartyRandomness::expand(&[1; SEED_LEN], and_gates);
        assert_eq!(randomness.tape.len(), and_gates);
        assert!(SEED_LEN * 8 * 80 < and_gates);
    }
}
