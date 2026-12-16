//! The proof: structure, challenge, encoding, and where the bytes go.
//!
//! # The challenge has two parts
//!
//! Phase 2 derived one thing from the transcript: which pair of three views to
//! open, per repetition. Here the hash has to decide two, and they are drawn in
//! a fixed order so that both sides agree.
//!
//! First, which `tau` of the `M` preprocessing instances go online — equivalently
//! which `M - tau` are opened and checked. Then, for each of those `tau`, which
//! single party stays sealed.
//!
//! Drawing a `tau`-subset of `M` from a hash needs a convention, since a
//! sequence of indices will repeat. Indices are drawn and duplicates discarded
//! until `tau` distinct ones are in hand, and the result is then sorted. Sorting
//! matters: the set is what the protocol cares about, so two provers who drew
//! the same set in a different order must produce the same proof.
//!
//! # What is bound in
//!
//! The statement, the circuit's shape, the parameters, and all `M` instance
//! commitments in order. Each instance commitment is itself a fold of its `N`
//! party commitments, so everything about the preprocessing is underneath.
//!
//! Also each instance's *online* commitment, a fold over its `N` parties' online
//! views. The two cover different things and both are needed: the preprocessing
//! commitment binds what was prepared, the online commitment binds what was
//! then computed with it. Without the second, a prover that learned the sealed
//! party before fixing its online transcript could make the other `N - 1`
//! parties agree and let the sealed one carry the discrepancy — which is the
//! attack the whole `1/N` factor is about.
//!
//! Both challenges coming out of one hash is the paper's own non-interactive
//! form, and it is what the soundness expression in `params` was proved for. It
//! has a price: the prover must run the online phase for all `M` instances
//! rather than the `tau` that go online, and the proof has to carry the online
//! commitment of each opened instance, because the verifier never receives
//! their masked inputs and so cannot recompute one.
//!
//! Not bound in: the transmitted form. Tree openings, the masked input, the
//! sealed broadcast. They determine what is bound, and changing any of them
//! changes a commitment.
//!
//! # Why the challenge is transmitted
//!
//! The same circularity as in Phase 2, one level up. The verifier cannot rebuild
//! an instance without knowing whether it is online and which party is sealed,
//! and it cannot compute the challenge without rebuilding. The stored values
//! break the circle and are then checked by recomputation, so they cost bytes
//! and grant nothing.
//!
//! # Size accounting
//!
//! [`SizeBreakdown`] splits the encoded proof by purpose, and its total is
//! asserted to equal the encoded length. Phase 2 established why: a size claim
//! that cannot be checked against a file is not a measurement, and a modelled
//! figure reported as a measured one went stale for a whole phase before anyone
//! noticed.

use mih_circuit::Circuit;
use mih_core::{
    codec::{CodecError, Decoder, Encoder},
    Commitment, Transcript, COMMITMENT_LEN, SEED_LEN,
};

use crate::instance::{aux_travels, Online};
use crate::params::Parameters;
use crate::tree::Opening;

/// Domain label for the whole protocol.
pub const PROTOCOL: &str = "mih/kkw/v1";

/// Why a proof could not be decoded or was structurally invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofError {
    /// The bytes were not a well-formed encoding.
    Malformed(CodecError),
    /// The number of online instances did not match `tau`.
    WrongOnlineCount { expected: usize, got: usize },
    /// An online instance index was out of range or out of order.
    ///
    /// Out of order is an error rather than something to normalise: the
    /// challenge derivation produces a sorted set, so an unsorted one is a
    /// proof that cannot have come from it.
    BadOnlineIndex { position: usize, index: usize },
    /// A sealed party index named no party.
    BadSealedParty { position: usize, sealed: usize },
    /// A field had the wrong length for the circuit.
    WrongLength {
        field: &'static str,
        position: usize,
        expected: usize,
        got: usize,
    },
    /// `aux` was present or absent against what the sealed party demands.
    AuxPresence { position: usize, expected: bool },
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
            ProofError::WrongOnlineCount { expected, got } => {
                write!(
                    f,
                    "parameters require {expected} online instances, proof has {got}"
                )
            }
            ProofError::BadOnlineIndex { position, index } => write!(
                f,
                "online slot {position} names instance {index}, which is out of range or order"
            ),
            ProofError::BadSealedParty { position, sealed } => {
                write!(
                    f,
                    "online slot {position} seals party {sealed}, which does not exist"
                )
            }
            ProofError::WrongLength {
                field,
                position,
                expected,
                got,
            } => write!(
                f,
                "online slot {position}: {field} has length {got}, expected {expected}"
            ),
            ProofError::AuxPresence {
                position,
                expected: true,
            } => write!(f, "online slot {position}: aux is needed but absent"),
            ProofError::AuxPresence {
                position,
                expected: false,
            } => write!(f, "online slot {position}: aux was sent but is not needed"),
        }
    }
}

/// The shape a proof must have for a circuit and parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofShape {
    pub input_bits: usize,
    pub and_gates: usize,
    pub output_bits: usize,
    pub parties: usize,
    pub instances: usize,
    pub online: usize,
}

impl ProofShape {
    pub fn new(circuit: &Circuit, parameters: &Parameters) -> Self {
        ProofShape {
            input_bits: circuit.arity() as usize,
            and_gates: circuit.and_gates() as usize,
            output_bits: circuit.outputs().len(),
            parties: parameters.parties(),
            instances: parameters.instances(),
            online: parameters.online(),
        }
    }
}

/// The values the challenge is derived from, for one instance.
///
/// Held as a type for the reason Phase 2's `Binding` was: the prover arrives at
/// it by running the instance and the verifier by rebuilding one, and both hand
/// the identical thing to the derivation. There is no second definition of what
/// the challenge covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    /// The preprocessing commitment, a fold over the `N` party commitments.
    pub commitment: Commitment,
    /// The online commitment, a fold over the `N` party online views.
    ///
    /// Present for every instance, including the opened ones, because the
    /// prover runs the online phase for all `M`. The verifier recomputes it for
    /// the `tau` online instances and is handed it for the rest, since it never
    /// receives the masked input of an opened instance and so could not
    /// recompute one.
    pub online_commitment: Commitment,
}

/// Derive the challenge: which instances go online, and which party is sealed
/// in each.
pub fn derive(
    circuit: &Circuit,
    parameters: &Parameters,
    claimed_output: &[bool],
    bindings: &[Binding],
) -> (Vec<usize>, Vec<usize>) {
    derive_in_context(circuit, parameters, claimed_output, bindings, &[])
}

/// The same derivation, with caller-supplied bytes bound into the challenge.
///
/// A proof on its own needs nothing here, and [`derive`] passes an empty
/// context. A caller that is proving something *about* an external object — a
/// signature scheme proving knowledge of a key with respect to a message — has
/// to bind that object into the challenge, or its proof transfers to any other
/// object with the same statement.
///
/// The context is opaque to this crate deliberately. What it means is the
/// caller's business; all that matters here is that it is absorbed before the
/// challenge is drawn, under its own label and with its length, so that no two
/// different contexts can produce the same absorption.
pub fn derive_in_context(
    circuit: &Circuit,
    parameters: &Parameters,
    claimed_output: &[bool],
    bindings: &[Binding],
    context: &[u8],
) -> (Vec<usize>, Vec<usize>) {
    let mut transcript = Transcript::new(PROTOCOL);
    transcript.absorb("context", context);
    transcript.absorb_u64("arity", u64::from(circuit.arity()));
    transcript.absorb_u64("and_gates", u64::from(circuit.and_gates()));
    transcript.absorb_u64("outputs", circuit.outputs().len() as u64);
    transcript.absorb_u64("parties", parameters.parties() as u64);
    transcript.absorb_u64("instances", parameters.instances() as u64);
    transcript.absorb_u64("online", parameters.online() as u64);
    transcript.absorb_u64("lambda", u64::from(parameters.lambda()));
    transcript.absorb_bits("statement", claimed_output);
    for (index, binding) in bindings.iter().enumerate() {
        transcript.absorb_u64("instance", index as u64);
        transcript.absorb("commitment", binding.commitment.as_bytes());
        transcript.absorb("online_commitment", binding.online_commitment.as_bytes());
    }

    let online = draw_subset(&mut transcript, parameters.instances(), parameters.online());
    let sealed = (0..parameters.online())
        .map(|_| transcript.challenge_index("sealed", parameters.parties() as u32) as usize)
        .collect();
    (online, sealed)
}

/// Draw `count` distinct indices below `range`, sorted ascending.
///
/// Duplicates are discarded rather than mapped away, which keeps the
/// distribution uniform over subsets. The draw is bounded so a pathological
/// transcript cannot spin forever; the bound is generous enough that reaching
/// it is impossible in practice for the parameters this protocol uses, where
/// `count` is at most a few percent of `range`.
fn draw_subset(transcript: &mut Transcript, range: usize, count: usize) -> Vec<usize> {
    assert!(count <= range, "cannot draw {count} distinct of {range}");
    let mut chosen = vec![false; range];
    let mut taken = 0usize;
    let mut attempts = 0usize;
    let limit = 64 * range.max(1) + 4096;
    while taken < count {
        let index = transcript.challenge_index("subset", range as u32) as usize;
        if !chosen[index] {
            chosen[index] = true;
            taken += 1;
        }
        attempts += 1;
        assert!(
            attempts < limit,
            "the subset draw did not terminate in {limit} attempts"
        );
    }
    (0..range).filter(|i| chosen[*i]).collect()
}

/// A complete KKW proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    output: Vec<bool>,
    /// Which instances went online, ascending.
    online_indices: Vec<usize>,
    /// The sealed party of each online instance, in the same order.
    sealed: Vec<usize>,
    /// Master seeds for the instances the cut-and-choose opened.
    cut_and_choose: Opening,
    /// The online commitment of each opened instance, in instance order.
    ///
    /// These cannot be recomputed: an opened instance's masked input is never
    /// transmitted, so the verifier cannot replay its online phase. They are the
    /// price of the non-interactive form, `M - tau` commitments of 32 bytes.
    opened_online_commitments: Vec<Commitment>,
    /// What each online instance transmitted.
    online: Vec<Online>,
}

/// Where a proof's bytes go.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SizeBreakdown {
    pub statement: usize,
    pub sealed_broadcasts: usize,
    pub aux: usize,
    pub masked_inputs: usize,
    pub party_trees: usize,
    pub cut_and_choose_tree: usize,
    pub opened_online_commitments: usize,
    pub sealed_commitments: usize,
    pub sealed_output_shares: usize,
    pub challenge: usize,
    pub framing: usize,
    pub total: usize,
}

impl SizeBreakdown {
    pub fn share(&self, part: usize) -> f64 {
        if self.total == 0 {
            0.0
        } else {
            100.0 * part as f64 / self.total as f64
        }
    }
}

impl Proof {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        output: Vec<bool>,
        online_indices: Vec<usize>,
        sealed: Vec<usize>,
        cut_and_choose: Opening,
        opened_online_commitments: Vec<Commitment>,
        online: Vec<Online>,
    ) -> Self {
        Proof {
            output,
            online_indices,
            sealed,
            cut_and_choose,
            opened_online_commitments,
            online,
        }
    }

    /// The online commitments of the opened instances, in instance order.
    pub fn opened_online_commitments(&self) -> &[Commitment] {
        &self.opened_online_commitments
    }

    pub fn output(&self) -> &[bool] {
        &self.output
    }

    pub fn online_indices(&self) -> &[usize] {
        &self.online_indices
    }

    pub fn sealed(&self) -> &[usize] {
        &self.sealed
    }

    pub fn cut_and_choose(&self) -> &Opening {
        &self.cut_and_choose
    }

    pub fn online(&self) -> &[Online] {
        &self.online
    }

    /// Check the proof against the shape the verifier expects, without checking
    /// whether any of it is true.
    pub fn check_shape(&self, shape: ProofShape) -> Result<(), ProofError> {
        if self.online.len() != shape.online
            || self.online_indices.len() != shape.online
            || self.sealed.len() != shape.online
        {
            return Err(ProofError::WrongOnlineCount {
                expected: shape.online,
                got: self.online.len().min(self.online_indices.len()),
            });
        }
        if self.opened_online_commitments.len() != shape.instances - shape.online {
            return Err(ProofError::WrongOnlineCount {
                expected: shape.instances - shape.online,
                got: self.opened_online_commitments.len(),
            });
        }
        if self.output.len() != shape.output_bits {
            return Err(ProofError::WrongLength {
                field: "output",
                position: 0,
                expected: shape.output_bits,
                got: self.output.len(),
            });
        }
        let mut previous: Option<usize> = None;
        for (position, &index) in self.online_indices.iter().enumerate() {
            let ordered = previous.map_or(true, |p| index > p);
            if index >= shape.instances || !ordered {
                return Err(ProofError::BadOnlineIndex { position, index });
            }
            previous = Some(index);
        }
        for (position, &sealed) in self.sealed.iter().enumerate() {
            if sealed >= shape.parties {
                return Err(ProofError::BadSealedParty { position, sealed });
            }
        }
        for (position, instance) in self.online.iter().enumerate() {
            if instance.masked_input.len() != shape.input_bits {
                return Err(ProofError::WrongLength {
                    field: "masked_input",
                    position,
                    expected: shape.input_bits,
                    got: instance.masked_input.len(),
                });
            }
            if instance.sealed_broadcast.len() != shape.and_gates {
                return Err(ProofError::WrongLength {
                    field: "sealed_broadcast",
                    position,
                    expected: shape.and_gates,
                    got: instance.sealed_broadcast.len(),
                });
            }
            if instance.sealed_output_share.len() != shape.output_bits {
                return Err(ProofError::WrongLength {
                    field: "sealed_output_share",
                    position,
                    expected: shape.output_bits,
                    got: instance.sealed_output_share.len(),
                });
            }
            let needed = aux_travels(self.sealed[position], shape.parties);
            match (&instance.aux, needed) {
                (Some(aux), true) => {
                    if aux.len() != shape.and_gates {
                        return Err(ProofError::WrongLength {
                            field: "aux",
                            position,
                            expected: shape.and_gates,
                            got: aux.len(),
                        });
                    }
                }
                (None, false) => {}
                (_, expected) => return Err(ProofError::AuxPresence { position, expected }),
            }
        }
        Ok(())
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut encoder = Encoder::new();
        encoder.write_bits(&self.output);
        encoder.write_u64(self.online_indices.len() as u64);
        for &index in &self.online_indices {
            encoder.write_u32(index as u32);
        }
        for &sealed in &self.sealed {
            encoder.write_u32(sealed as u32);
        }
        encoder.write_u64(self.cut_and_choose.len() as u64);
        for seed in self.cut_and_choose.seeds() {
            encoder.write_fixed(seed);
        }
        encoder.write_u64(self.opened_online_commitments.len() as u64);
        for commitment in &self.opened_online_commitments {
            encoder.write_fixed(commitment.as_bytes());
        }
        for instance in &self.online {
            encoder.write_u64(instance.party_opening.len() as u64);
            for seed in instance.party_opening.seeds() {
                encoder.write_fixed(seed);
            }
            encoder.write_fixed(instance.sealed_commitment.as_bytes());
            encoder.write_fixed(instance.sealed_online_commitment.as_bytes());
            match &instance.aux {
                Some(aux) => {
                    encoder.write_u8(1);
                    encoder.write_bits(aux);
                }
                None => encoder.write_u8(0),
            }
            encoder.write_bits(&instance.masked_input);
            encoder.write_bits(&instance.sealed_broadcast);
            encoder.write_bits(&instance.sealed_output_share);
        }
        encoder.finish()
    }

    pub fn decode(bytes: &[u8], shape: ProofShape) -> Result<Self, ProofError> {
        let mut decoder = Decoder::new(bytes);
        let output = decoder.read_bits(shape.output_bits)?;
        let count = decoder.read_u64()? as usize;
        if count != shape.online {
            return Err(ProofError::WrongOnlineCount {
                expected: shape.online,
                got: count,
            });
        }
        let mut online_indices = Vec::with_capacity(count);
        for _ in 0..count {
            online_indices.push(decoder.read_u32()? as usize);
        }
        let mut sealed = Vec::with_capacity(count);
        for _ in 0..count {
            sealed.push(decoder.read_u32()? as usize);
        }
        // Checked here rather than after the loop, because the aux presence
        // flag below is read against the sealed party and a nonsensical index
        // would make that read meaningless.
        for (position, &index) in sealed.iter().enumerate() {
            if index >= shape.parties {
                return Err(ProofError::BadSealedParty {
                    position,
                    sealed: index,
                });
            }
        }

        let cut_len = decoder.read_u64()? as usize;
        if cut_len > shape.instances {
            return Err(ProofError::Malformed(CodecError::LengthLimitExceeded {
                limit: shape.instances,
                got: cut_len,
            }));
        }
        let mut cut_seeds = Vec::with_capacity(cut_len);
        for _ in 0..cut_len {
            cut_seeds.push(decoder.read_fixed::<SEED_LEN>()?);
        }
        let opened_count = decoder.read_u64()? as usize;
        if opened_count != shape.instances - shape.online {
            return Err(ProofError::WrongOnlineCount {
                expected: shape.instances - shape.online,
                got: opened_count,
            });
        }
        let mut opened_online_commitments = Vec::with_capacity(opened_count);
        for _ in 0..opened_count {
            opened_online_commitments.push(Commitment(decoder.read_fixed::<COMMITMENT_LEN>()?));
        }

        let mut online = Vec::with_capacity(count);
        for position in 0..count {
            let party_len = decoder.read_u64()? as usize;
            if party_len > shape.parties {
                return Err(ProofError::Malformed(CodecError::LengthLimitExceeded {
                    limit: shape.parties,
                    got: party_len,
                }));
            }
            let mut party_seeds = Vec::with_capacity(party_len);
            for _ in 0..party_len {
                party_seeds.push(decoder.read_fixed::<SEED_LEN>()?);
            }
            let sealed_commitment = Commitment(decoder.read_fixed::<COMMITMENT_LEN>()?);
            let sealed_online_commitment = Commitment(decoder.read_fixed::<COMMITMENT_LEN>()?);
            let aux = match decoder.read_u8()? {
                0 => None,
                1 => Some(decoder.read_bits(shape.and_gates)?),
                _ => {
                    return Err(ProofError::AuxPresence {
                        position,
                        expected: aux_travels(sealed[position], shape.parties),
                    })
                }
            };
            let masked_input = decoder.read_bits(shape.input_bits)?;
            let sealed_broadcast = decoder.read_bits(shape.and_gates)?;
            let sealed_output_share = decoder.read_bits(shape.output_bits)?;
            online.push(Online {
                party_opening: Opening::from_seeds(party_seeds),
                sealed_commitment,
                sealed_online_commitment,
                aux,
                masked_input,
                sealed_broadcast,
                sealed_output_share,
            });
        }
        decoder.finish()?;

        let proof = Proof {
            output,
            online_indices,
            sealed,
            cut_and_choose: Opening::from_seeds(cut_seeds),
            opened_online_commitments,
            online,
        };
        proof.check_shape(shape)?;
        Ok(proof)
    }

    pub fn encoded_len(&self) -> usize {
        self.encode().len()
    }

    /// Split the encoded size by what the bytes are for.
    pub fn size_breakdown(&self) -> SizeBreakdown {
        let mut b = SizeBreakdown::default();
        b.statement = 8 + self.output.len().div_ceil(8);
        // The challenge: the online indices and the sealed parties, four bytes
        // each. Recomputed and checked by the verifier, so these bytes buy
        // nothing but break the rebuild circularity; see the module docs.
        b.challenge = 4 * self.online_indices.len() + 4 * self.sealed.len();
        b.framing += 8; // the online count
        b.cut_and_choose_tree = self.cut_and_choose.encoded_len();
        b.framing += 8; // its length prefix
        b.opened_online_commitments = self.opened_online_commitments.len() * COMMITMENT_LEN;
        b.framing += 8; // its length prefix

        for instance in &self.online {
            b.party_trees += instance.party_opening.encoded_len();
            b.framing += 8; // its length prefix
            b.sealed_commitments += 2 * COMMITMENT_LEN;
            b.framing += 1; // the aux presence flag
            if let Some(aux) = &instance.aux {
                b.aux += aux.len().div_ceil(8);
                b.framing += 8;
            }
            b.masked_inputs += instance.masked_input.len().div_ceil(8);
            b.sealed_broadcasts += instance.sealed_broadcast.len().div_ceil(8);
            b.sealed_output_shares += instance.sealed_output_share.len().div_ceil(8);
            b.framing += 24; // the three bit-string length prefixes
        }

        b.total = b.statement
            + b.sealed_broadcasts
            + b.aux
            + b.masked_inputs
            + b.party_trees
            + b.cut_and_choose_tree
            + b.opened_online_commitments
            + b.sealed_commitments
            + b.sealed_output_shares
            + b.challenge
            + b.framing;
        b
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::SeedTree;
    use mih_circuit::CircuitBuilder;
    use mih_core::Seed;

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(8);
        let mut acc = b.and(inputs[0], inputs[1]);
        for input in inputs.iter().skip(2) {
            acc = b.and(acc, *input);
        }
        b.output(acc);
        let n = b.not(acc);
        b.output(n);
        b.build()
    }

    fn params() -> Parameters {
        Parameters::new(8, 4, 20, 5)
    }

    fn shape() -> ProofShape {
        ProofShape::new(&circuit(), &params())
    }

    fn seed(byte: u8) -> Seed {
        [byte; SEED_LEN]
    }

    fn online_instance(shape: ProofShape, sealed: usize, byte: u8) -> Online {
        Online {
            party_opening: SeedTree::from_root(seed(byte), shape.parties).open_all_but_one(sealed),
            sealed_commitment: Commitment([byte; COMMITMENT_LEN]),
            sealed_online_commitment: Commitment([byte.wrapping_add(128); COMMITMENT_LEN]),
            aux: if aux_travels(sealed, shape.parties) {
                Some((0..shape.and_gates).map(|i| i % 3 == 0).collect())
            } else {
                None
            },
            masked_input: (0..shape.input_bits).map(|i| i % 2 == 0).collect(),
            sealed_broadcast: (0..shape.and_gates).map(|i| i % 5 < 2).collect(),
            sealed_output_share: (0..shape.output_bits).map(|i| i == 0).collect(),
        }
    }

    fn proof() -> Proof {
        let s = shape();
        let online_indices = vec![1usize, 4, 9, 12, 17];
        let sealed = vec![0usize, 1, 2, 3, 3];
        let mut revealed = vec![true; s.instances];
        for &index in &online_indices {
            revealed[index] = false;
        }
        let instances: Vec<Online> = online_indices
            .iter()
            .zip(&sealed)
            .enumerate()
            .map(|(position, (_, &party))| online_instance(s, party, 30 + position as u8))
            .collect();
        let opened: Vec<Commitment> = (0..s.instances)
            .filter(|i| revealed[*i])
            .map(|i| Commitment([i as u8; COMMITMENT_LEN]))
            .collect();
        Proof::new(
            (0..s.output_bits).map(|i| i % 2 == 0).collect(),
            online_indices,
            sealed,
            SeedTree::from_root(seed(9), s.instances).open_subset(&revealed),
            opened,
            instances,
        )
    }

    #[test]
    fn a_proof_round_trips() {
        let original = proof();
        assert_eq!(
            Proof::decode(&original.encode(), shape()).unwrap(),
            original
        );
    }

    #[test]
    fn a_well_formed_proof_passes_the_shape_check() {
        proof().check_shape(shape()).unwrap();
    }

    #[test]
    fn the_breakdown_adds_up_to_the_encoded_size() {
        // The property that makes every size claim in this phase checkable.
        let p = proof();
        assert_eq!(p.size_breakdown().total, p.encoded_len());
    }

    #[test]
    fn the_challenge_is_deterministic_and_well_formed() {
        let c = circuit();
        let p = params();
        let bindings: Vec<Binding> = (0..p.instances())
            .map(|i| Binding {
                commitment: Commitment([i as u8; COMMITMENT_LEN]),
                online_commitment: Commitment([i as u8 ^ 0x5a; COMMITMENT_LEN]),
            })
            .collect();
        let (online, sealed) = derive(&c, &p, &[true, false], &bindings);
        let (again, sealed_again) = derive(&c, &p, &[true, false], &bindings);
        assert_eq!((online.clone(), sealed.clone()), (again, sealed_again));

        assert_eq!(online.len(), p.online());
        assert_eq!(sealed.len(), p.online());
        assert!(online.iter().all(|&i| i < p.instances()));
        assert!(sealed.iter().all(|&s| s < p.parties()));
        // Distinct and sorted.
        for pair in online.windows(2) {
            assert!(
                pair[0] < pair[1],
                "the online set must be sorted and distinct"
            );
        }
    }

    #[test]
    fn every_bound_field_changes_the_challenge() {
        let c = circuit();
        let p = params();
        let base: Vec<Binding> = (0..p.instances())
            .map(|i| Binding {
                commitment: Commitment([i as u8; COMMITMENT_LEN]),
                online_commitment: Commitment([i as u8 ^ 0x5a; COMMITMENT_LEN]),
            })
            .collect();
        let reference = derive(&c, &p, &[true, false], &base);

        // The statement.
        assert_ne!(reference, derive(&c, &p, &[false, false], &base));

        // Any instance commitment.
        let mut changed = base.clone();
        changed[7].commitment = Commitment([0xee; COMMITMENT_LEN]);
        assert_ne!(reference, derive(&c, &p, &[true, false], &changed));

        // Any online commitment, which covers what the preprocessing
        // commitment does not.
        let mut online = base.clone();
        online[3].online_commitment = Commitment([0xdd; COMMITMENT_LEN]);
        assert_ne!(reference, derive(&c, &p, &[true, false], &online));

        // The parameters.
        let stricter = Parameters::new(8, 4, 21, 5);
        assert_ne!(reference, derive(&c, &stricter, &[true, false], &base));
    }

    #[test]
    fn the_two_commitments_are_bound_separately() {
        // They cover different things: the preprocessing commitment binds what
        // was prepared, the online commitment binds what was then computed with
        // it. Swapping one for the other must not hash alike, or one of them is
        // not really in the transcript.
        let c = circuit();
        let p = params();
        let base: Vec<Binding> = (0..p.instances())
            .map(|i| Binding {
                commitment: Commitment([i as u8; COMMITMENT_LEN]),
                online_commitment: Commitment([0; COMMITMENT_LEN]),
            })
            .collect();
        let swapped: Vec<Binding> = (0..p.instances())
            .map(|i| Binding {
                commitment: Commitment([0; COMMITMENT_LEN]),
                online_commitment: Commitment([i as u8; COMMITMENT_LEN]),
            })
            .collect();
        assert_ne!(
            derive(&c, &p, &[true, false], &base),
            derive(&c, &p, &[true, false], &swapped)
        );
    }

    #[test]
    fn the_subset_draw_is_uniform_enough_to_be_a_draw() {
        // Not a statistical test of the hash. It checks the one thing a broken
        // draw would get wrong: that every instance can be selected, rather
        // than the low indices always winning.
        let c = circuit();
        let p = Parameters::new(8, 4, 20, 5);
        let mut seen = vec![false; p.instances()];
        for round in 0..200u8 {
            let bindings: Vec<Binding> = (0..p.instances())
                .map(|i| Binding {
                    commitment: Commitment([i as u8 ^ round; COMMITMENT_LEN]),
                    online_commitment: Commitment([i as u8 ^ round ^ 0x5a; COMMITMENT_LEN]),
                })
                .collect();
            let (online, _) = derive(&c, &p, &[true, false], &bindings);
            for index in online {
                seen[index] = true;
            }
        }
        assert!(
            seen.iter().all(|s| *s),
            "some instances were never selected: {seen:?}"
        );
    }

    #[test]
    fn an_unsorted_online_set_is_refused() {
        // The derivation produces a sorted set, so an unsorted one cannot have
        // come from it. Normalising instead of refusing would let a prover
        // present the same proof in several encodings.
        let mut p = proof();
        p.online_indices.swap(0, 1);
        assert!(matches!(
            p.check_shape(shape()),
            Err(ProofError::BadOnlineIndex { .. })
        ));
        assert!(matches!(
            Proof::decode(&p.encode(), shape()),
            Err(ProofError::BadOnlineIndex { .. })
        ));
    }

    #[test]
    fn a_repeated_online_index_is_refused() {
        let mut p = proof();
        p.online_indices[1] = p.online_indices[0];
        assert!(matches!(
            p.check_shape(shape()),
            Err(ProofError::BadOnlineIndex { .. })
        ));
    }

    #[test]
    fn an_out_of_range_index_or_party_is_refused() {
        let s = shape();
        let mut p = proof();
        p.online_indices[4] = s.instances;
        assert!(matches!(
            p.check_shape(s),
            Err(ProofError::BadOnlineIndex { .. })
        ));

        let mut p = proof();
        p.sealed[2] = s.parties;
        assert_eq!(
            p.check_shape(s),
            Err(ProofError::BadSealedParty {
                position: 2,
                sealed: s.parties
            })
        );
        assert!(matches!(
            Proof::decode(&p.encode(), s),
            Err(ProofError::BadSealedParty { .. })
        ));
    }

    #[test]
    fn a_surplus_or_missing_aux_is_refused() {
        let s = shape();
        let mut p = proof();
        // Slot 4 seals the last party, so its aux should be absent.
        assert_eq!(p.sealed[4], s.parties - 1);
        p.online[4].aux = Some(vec![false; s.and_gates]);
        assert_eq!(
            p.check_shape(s),
            Err(ProofError::AuxPresence {
                position: 4,
                expected: false
            })
        );

        let mut p = proof();
        p.online[0].aux = None;
        assert_eq!(
            p.check_shape(s),
            Err(ProofError::AuxPresence {
                position: 0,
                expected: true
            })
        );
    }

    #[test]
    fn a_wrong_online_count_is_refused() {
        let mut p = proof();
        p.online.pop();
        p.online_indices.pop();
        p.sealed.pop();
        assert_eq!(
            p.check_shape(shape()),
            Err(ProofError::WrongOnlineCount {
                expected: 5,
                got: 4
            })
        );
    }

    #[test]
    fn trailing_bytes_are_rejected() {
        let mut bytes = proof().encode();
        bytes.push(0);
        assert!(matches!(
            Proof::decode(&bytes, shape()),
            Err(ProofError::Malformed(CodecError::TrailingBytes { .. }))
        ));
    }

    #[test]
    fn encoding_is_canonical() {
        let once = proof().encode();
        let twice = Proof::decode(&once, shape()).unwrap().encode();
        assert_eq!(once, twice);
    }

    #[test]
    fn an_oversized_length_prefix_is_refused_before_allocating() {
        // The cut-and-choose opening and the party openings both carry counts
        // from the wire, so both are bounded by the shape.
        let s = shape();
        let mut encoder = Encoder::new();
        encoder.write_bits(&[true, false]);
        encoder.write_u64(s.online as u64);
        for i in 0..s.online {
            encoder.write_u32(i as u32);
        }
        for _ in 0..s.online {
            encoder.write_u32(0);
        }
        encoder.write_u64(u64::MAX);
        assert!(matches!(
            Proof::decode(&encoder.finish(), s),
            Err(ProofError::Malformed(
                CodecError::LengthLimitExceeded { .. }
            ))
        ));
    }
}
