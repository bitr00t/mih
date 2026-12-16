//! One instance: what is committed, what travels, and what is rebuilt.
//!
//! A KKW proof has `M` preprocessing instances and each ends up in one of two
//! states. `M - tau` are opened in the cut-and-choose, and `tau` are executed
//! online with one party left sealed. The two states transmit almost disjoint
//! things, which is why they are handled together here: the commitment has to
//! be recomputable in both, and it is easy to design a commitment that works
//! for one and not the other.
//!
//! # The commitment, and why it is per party
//!
//! Each party of each instance is committed to separately, and the instance's
//! commitment is a hash of its `N` party commitments. A single commitment over
//! the whole instance would be simpler and would not work: an online instance
//! keeps one party sealed, so a verifier could never recompute it.
//!
//! What a party's commitment covers is its state, and that differs for exactly
//! one party. Parties `0` through `N - 2` are committed to their seed alone;
//! the last party is committed to its seed *and* `aux`, because `aux` is the
//! one part of the preprocessing that is not a function of any seed. That is
//! the same asymmetry the preprocessing module set up, now showing up in the
//! proof.
//!
//! # What each state transmits
//!
//! An **opened** instance transmits nothing of its own. Its master seed comes
//! from the cut-and-choose tree, and from that the verifier derives every party
//! seed, recomputes `aux`, recomputes all `N` party commitments and so the
//! instance commitment. Checking it is free of transmitted data, which is what
//! makes `M` affordable at nearly a thousand.
//!
//! An **online** instance transmits: the party-tree opening for the `N - 1`
//! opened parties, the sealed party's commitment, `aux` when the sealed party
//! is not the last one, the masked input, the sealed party's broadcast, and the
//! sealed party's share of the output masks.
//!
//! The sealed commitment travels for the same reason it did in Phase 2 — it is
//! the one the verifier cannot recompute — and `aux` travels for `N - 1` of `N`
//! sealed-party choices rather than always, which at `N = 64` means it is
//! absent about one time in sixty-four. That is a small saving and it is taken
//! because it is free; the honest reason to mention it is that the asymmetry
//! has to be handled correctly either way, and a branch that is almost never
//! taken is a branch that wants a test.
//!
//! # Two commitments per instance, not one
//!
//! The preprocessing commitment is not enough. In the non-interactive protocol
//! both challenges — which instances go online, and which party is sealed —
//! come out of one hash, so everything the prover could otherwise choose
//! afterwards has to be fixed before it. The online transcript is one of those
//! things: a prover that knew the sealed party in advance would simply make the
//! other `N - 1` parties agree and let the sealed one absorb the discrepancy.
//!
//! So each instance carries a second commitment, over the parties' online
//! views, and the prover runs the online phase for all `M` instances rather
//! than only the `tau` that go online. That is the construction's real cost,
//! and it is paid in two places: the prover's time, which grows with `M`
//! instead of `tau`, and the proof, which has to carry the online commitment of
//! every opened instance because the verifier cannot recompute one without the
//! masked input it never receives.

use mih_circuit::Circuit;
use mih_core::{commit, verify as verify_commitment, Commitment, Position, Seed, Transcript};

use crate::online::{self, OnlineError};
use crate::preprocess::{self, Layout, PartyShares, PreprocessError, Preprocessing};
use crate::tree::{self, Opening, SeedTree, TreeError};

/// Domain label for a party's commitment payload.
const PARTY_TAG: &str = "mih/kkw/party";

/// The encoded state a party is committed to.
///
/// The last party's `aux` is inside the payload rather than beside it, so that
/// a prover cannot pair a seed with one `aux` when the instance is opened and
/// with another when it goes online.
fn party_payload(party: usize, parties: usize, seed: &Seed, aux: Option<&[bool]>) -> Vec<u8> {
    let mut encoder = mih_core::Encoder::new();
    encoder.write_fixed(seed);
    if party + 1 == parties {
        let aux = aux.expect("the last party's commitment needs aux");
        encoder.write_bits(aux);
    }
    encoder.finish()
}

/// Commit to one party of one instance.
pub fn commit_party(
    instance: usize,
    party: usize,
    parties: usize,
    layout: Layout,
    seed: &Seed,
    aux: Option<&[bool]>,
) -> Commitment {
    let shares = PartyShares::expand(seed, layout);
    let payload = party_payload(party, parties, seed, aux);
    let mut tagged = mih_core::Encoder::new();
    tagged.write_bytes(PARTY_TAG.as_bytes());
    tagged.write_fixed(&payload);
    commit(
        &shares.opening,
        Position {
            repetition: instance as u32,
            party: party as u32,
        },
        &tagged.finish(),
    )
}

/// Check a party commitment against a seed.
pub fn verify_party(
    commitment: &Commitment,
    instance: usize,
    party: usize,
    parties: usize,
    layout: Layout,
    seed: &Seed,
    aux: Option<&[bool]>,
) -> bool {
    let shares = PartyShares::expand(seed, layout);
    let payload = party_payload(party, parties, seed, aux);
    let mut tagged = mih_core::Encoder::new();
    tagged.write_bytes(PARTY_TAG.as_bytes());
    tagged.write_fixed(&payload);
    verify_commitment(
        commitment,
        &shares.opening,
        Position {
            repetition: instance as u32,
            party: party as u32,
        },
        &tagged.finish(),
    )
}

/// Domain label for a party's online view.
const ONLINE_TAG: &str = "mih/kkw/online";

/// Commit to one party's online view: its broadcast and output-mask share.
pub fn commit_party_online(
    instance: usize,
    party: usize,
    shares: &PartyShares,
    broadcast: &[bool],
    output_share: &[bool],
) -> Commitment {
    let mut encoder = mih_core::Encoder::new();
    encoder.write_bytes(ONLINE_TAG.as_bytes());
    encoder.write_bits(broadcast);
    encoder.write_bits(output_share);
    commit(
        &shares.online_opening,
        Position {
            repetition: instance as u32,
            party: party as u32,
        },
        &encoder.finish(),
    )
}

/// Fold `N` party online commitments into one instance online commitment.
pub fn fold_online(instance: usize, parties: &[Commitment]) -> Commitment {
    let mut transcript = Transcript::new("mih/kkw/instance-online");
    transcript.absorb_u64("instance", instance as u64);
    for (party, commitment) in parties.iter().enumerate() {
        transcript.absorb_u64("party", party as u64);
        transcript.absorb("commitment", commitment.as_bytes());
    }
    Commitment(transcript.challenge_array::<32>("fold"))
}

/// Fold `N` party commitments into one instance commitment.
pub fn fold(instance: usize, parties: &[Commitment]) -> Commitment {
    let mut transcript = Transcript::new("mih/kkw/instance");
    transcript.absorb_u64("instance", instance as u64);
    for (party, commitment) in parties.iter().enumerate() {
        transcript.absorb_u64("party", party as u64);
        transcript.absorb("commitment", commitment.as_bytes());
    }
    Commitment(transcript.challenge_array::<32>("fold"))
}

/// Build an instance from its master seed, as the prover does for all `M` and
/// the verifier does for the `M - tau` that are opened.
pub struct Built {
    pub seeds: Vec<Seed>,
    pub shares: Vec<PartyShares>,
    pub preprocessing: Preprocessing,
    pub party_commitments: Vec<Commitment>,
    pub commitment: Commitment,
}

/// One instance after its online phase has also been run.
pub struct Ran {
    pub built: Built,
    pub masked_input: Vec<bool>,
    pub execution: online::Execution,
    pub party_online_commitments: Vec<Commitment>,
    pub online_commitment: Commitment,
}

/// Derive every party seed of one instance from its master seed.
pub fn party_seeds(master: &Seed, parties: usize) -> Vec<Seed> {
    SeedTree::from_root(*master, parties).leaf_seeds()
}

/// Expand one instance completely.
pub fn build(
    circuit: &Circuit,
    parties: usize,
    instance: usize,
    master: &Seed,
) -> Result<Built, PreprocessError> {
    let layout = Layout::of(circuit);
    let seeds = party_seeds(master, parties);
    let shares: Vec<PartyShares> = seeds
        .iter()
        .map(|seed| PartyShares::expand(seed, layout))
        .collect();
    let preprocessing = Preprocessing::generate(circuit, parties, &seeds)?;
    let party_commitments: Vec<Commitment> = (0..parties)
        .map(|party| {
            commit_party(
                instance,
                party,
                parties,
                layout,
                &seeds[party],
                Some(preprocessing.aux()),
            )
        })
        .collect();
    let commitment = fold(instance, &party_commitments);
    Ok(Built {
        seeds,
        shares,
        preprocessing,
        party_commitments,
        commitment,
    })
}

/// Build an instance and run its online phase.
///
/// Done for all `M` instances, not only the `tau` that go online; see the
/// module documentation on why the protocol has no cheaper option.
pub fn run(
    circuit: &Circuit,
    parties: usize,
    instance: usize,
    master: &Seed,
    witness: &[bool],
) -> Result<Ran, RunError> {
    let built = build(circuit, parties, instance, master)?;
    let masks = preprocess::reconstruct_masks(circuit, &built.shares);
    let input_masks: Vec<bool> = (0..witness.len()).map(|i| masks.wire(i)).collect();
    let masked_input = online::mask_input(witness, &input_masks);
    let execution = online::run(
        circuit,
        &built.shares,
        built.preprocessing.aux(),
        &masked_input,
    )?;
    let party_online_commitments: Vec<Commitment> = (0..parties)
        .map(|party| {
            commit_party_online(
                instance,
                party,
                &built.shares[party],
                execution.broadcast(party),
                execution.output_share(party),
            )
        })
        .collect();
    let online_commitment = fold_online(instance, &party_online_commitments);
    Ok(Ran {
        built,
        masked_input,
        execution,
        party_online_commitments,
        online_commitment,
    })
}

/// Why an instance could not be built and run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunError {
    Preprocess(PreprocessError),
    Online(OnlineError),
}

impl From<PreprocessError> for RunError {
    fn from(error: PreprocessError) -> Self {
        RunError::Preprocess(error)
    }
}

impl From<OnlineError> for RunError {
    fn from(error: OnlineError) -> Self {
        RunError::Online(error)
    }
}

impl core::fmt::Display for RunError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RunError::Preprocess(error) => write!(f, "{error}"),
            RunError::Online(error) => write!(f, "{error}"),
        }
    }
}

/// Everything one online instance transmits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Online {
    /// Party-tree opening for the `N - 1` opened parties.
    pub party_opening: Opening,
    /// The sealed party's preprocessing commitment, which cannot be recomputed.
    pub sealed_commitment: Commitment,
    /// The sealed party's online commitment, likewise.
    pub sealed_online_commitment: Commitment,
    /// `aux`, present exactly when the sealed party is not the last one.
    pub aux: Option<Vec<bool>>,
    /// The masked witness for this instance.
    pub masked_input: Vec<bool>,
    /// The sealed party's broadcast, one bit per AND gate.
    pub sealed_broadcast: Vec<bool>,
    /// The sealed party's share of the output masks.
    pub sealed_output_share: Vec<bool>,
}

/// Whether `aux` has to travel for a given sealed party.
///
/// It does unless the sealed party is the last one, since `aux` is that party's
/// state and a sealed party's state never travels.
pub fn aux_travels(sealed: usize, parties: usize) -> bool {
    sealed + 1 != parties
}

/// Why an online instance could not be rebuilt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RebuildError {
    /// The sealed party index named no party.
    SealedOutOfRange { sealed: usize, parties: usize },
    /// `aux` was present or absent against what the sealed party demands.
    AuxPresence { expected: bool },
    /// A transmitted field had the wrong length.
    WrongLength {
        field: &'static str,
        expected: usize,
        got: usize,
    },
    /// The party-tree opening did not fit.
    Tree(TreeError),
    /// An opened party's commitment did not match its seed.
    CommitmentMismatch { party: usize },
    /// The online phase could not be replayed.
    Online(OnlineError),
}

impl From<TreeError> for RebuildError {
    fn from(error: TreeError) -> Self {
        RebuildError::Tree(error)
    }
}

impl From<OnlineError> for RebuildError {
    fn from(error: OnlineError) -> Self {
        RebuildError::Online(error)
    }
}

impl core::fmt::Display for RebuildError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RebuildError::SealedOutOfRange { sealed, parties } => {
                write!(f, "sealed party {sealed} does not exist among {parties}")
            }
            RebuildError::AuxPresence { expected: true } => {
                write!(f, "aux is needed for this sealed party but absent")
            }
            RebuildError::AuxPresence { expected: false } => {
                write!(f, "aux was sent although the sealed party carries it")
            }
            RebuildError::WrongLength {
                field,
                expected,
                got,
            } => write!(f, "{field} has length {got}, expected {expected}"),
            RebuildError::Tree(error) => write!(f, "{error}"),
            RebuildError::CommitmentMismatch { party } => {
                write!(f, "party {party} does not open its commitment")
            }
            RebuildError::Online(error) => write!(f, "{error}"),
        }
    }
}

/// What the verifier recovers from one online instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rebuilt {
    /// The preprocessing commitment, folded from `N - 1` recomputed party
    /// commitments and the one that was sent.
    pub commitment: Commitment,
    /// The online commitment, folded the same way.
    pub online_commitment: Commitment,
    /// The circuit output this instance claims, masks removed.
    pub output: Vec<bool>,
}

/// Rebuild one online instance.
///
/// Used by the verifier, and by the prover on its own transmission so that the
/// values the challenge is derived from have exactly one definition. Phase 2
/// made the same arrangement for the same reason.
pub fn rebuild(
    circuit: &Circuit,
    parties: usize,
    instance: usize,
    sealed: usize,
    online_instance: &Online,
) -> Result<Rebuilt, RebuildError> {
    if sealed >= parties {
        return Err(RebuildError::SealedOutOfRange { sealed, parties });
    }
    let layout = Layout::of(circuit);
    let and_gates = layout.and_gates;
    let output_bits = circuit.outputs().len();

    if online_instance.masked_input.len() != layout.input_bits {
        return Err(RebuildError::WrongLength {
            field: "masked_input",
            expected: layout.input_bits,
            got: online_instance.masked_input.len(),
        });
    }
    if online_instance.sealed_broadcast.len() != and_gates {
        return Err(RebuildError::WrongLength {
            field: "sealed_broadcast",
            expected: and_gates,
            got: online_instance.sealed_broadcast.len(),
        });
    }
    if online_instance.sealed_output_share.len() != output_bits {
        return Err(RebuildError::WrongLength {
            field: "sealed_output_share",
            expected: output_bits,
            got: online_instance.sealed_output_share.len(),
        });
    }
    let needed = aux_travels(sealed, parties);
    match (&online_instance.aux, needed) {
        (Some(aux), true) => {
            if aux.len() != and_gates {
                return Err(RebuildError::WrongLength {
                    field: "aux",
                    expected: and_gates,
                    got: aux.len(),
                });
            }
        }
        (None, false) => {}
        (_, expected) => return Err(RebuildError::AuxPresence { expected }),
    }

    // The opened parties' seeds, from the tree.
    let leaves = tree::reconstruct_all_but_one(&online_instance.party_opening, parties, sealed)?;
    let mut opened: Vec<(usize, PartyShares)> = Vec::with_capacity(parties - 1);
    let mut party_commitments = vec![online_instance.sealed_commitment; parties];
    let mut party_online = vec![online_instance.sealed_online_commitment; parties];
    // A placeholder aux for the parties that do not carry it; the last party's
    // commitment is only reachable when aux is present, which is checked above.
    let empty: Vec<bool> = Vec::new();
    let aux_slice: &[bool] = online_instance.aux.as_deref().unwrap_or(&empty);

    for party in 0..parties {
        if party == sealed {
            continue;
        }
        let seed = leaves[party].expect("every party but the sealed one is in the tree opening");
        party_commitments[party] = commit_party(
            instance,
            party,
            parties,
            layout,
            &seed,
            online_instance.aux.as_deref(),
        );
        opened.push((party, PartyShares::expand(&seed, layout)));
    }

    let replay = online::replay(
        circuit,
        parties,
        &opened,
        aux_slice,
        &online_instance.sealed_broadcast,
        &online_instance.sealed_output_share,
        &online_instance.masked_input,
    )?;
    let output = online::unmask_output(&replay, &online_instance.sealed_output_share);

    // The opened parties' online commitments are recomputed from the replay.
    // This is where a sealed broadcast that does not fit the opened parties
    // shows up: their recomputed views feed these commitments, which feed the
    // challenge.
    for (slot, (party, share)) in opened.iter().enumerate() {
        party_online[*party] = commit_party_online(
            instance,
            *party,
            share,
            replay.opened_broadcast(slot),
            replay.opened_output_share(slot),
        );
    }

    Ok(Rebuilt {
        commitment: fold(instance, &party_commitments),
        online_commitment: fold_online(instance, &party_online),
        output,
    })
}

/// Check one opened instance against its master seed.
///
/// The cut-and-choose's work, run `M - tau` times. Recomputes the whole
/// instance and returns its commitment, which the challenge then binds.
pub fn check_opened(
    circuit: &Circuit,
    parties: usize,
    instance: usize,
    master: &Seed,
) -> Result<Commitment, PreprocessError> {
    let built = build(circuit, parties, instance, master)?;
    // Recomputing aux is the check: generate() derived it from the seeds, and
    // if the prover had committed to a different one the commitment below would
    // not be the one the challenge was taken over.
    preprocess::check(circuit, parties, &built.seeds, built.preprocessing.aux())?;
    Ok(built.commitment)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::online::mask_input;
    use crate::preprocess::reconstruct_masks;
    use mih_circuit::CircuitBuilder;
    use mih_core::{Prg, SEED_LEN};
    use mih_sym::sha256::{pad_message, sha256_block_circuit};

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

    fn master(byte: u8) -> Seed {
        Prg::from_seed([byte; SEED_LEN]).next_seed()
    }

    /// Produce one honest online instance, as the prover would.
    fn make_online(
        circuit: &Circuit,
        parties: usize,
        instance: usize,
        sealed: usize,
        witness: &[bool],
        seed_byte: u8,
    ) -> (Online, Built, Vec<bool>, Commitment) {
        let built = build(circuit, parties, instance, &master(seed_byte)).unwrap();
        let masks = reconstruct_masks(circuit, &built.shares);
        let input_masks: Vec<bool> = (0..witness.len()).map(|i| masks.wire(i)).collect();
        let masked_input = mask_input(witness, &input_masks);
        let execution = online::run(
            circuit,
            &built.shares,
            built.preprocessing.aux(),
            &masked_input,
        )
        .unwrap();
        let tree = SeedTree::from_root(master(seed_byte), parties);
        let party_online: Vec<Commitment> = (0..parties)
            .map(|party| {
                commit_party_online(
                    instance,
                    party,
                    &built.shares[party],
                    execution.broadcast(party),
                    execution.output_share(party),
                )
            })
            .collect();
        let online_instance = Online {
            party_opening: tree.open_all_but_one(sealed),
            sealed_commitment: built.party_commitments[sealed],
            sealed_online_commitment: party_online[sealed],
            aux: if aux_travels(sealed, parties) {
                Some(built.preprocessing.aux().to_vec())
            } else {
                None
            },
            masked_input,
            sealed_broadcast: execution.broadcast(sealed).to_vec(),
            sealed_output_share: execution.output_share(sealed).to_vec(),
        };
        let output = execution.output();
        let online_commitment = fold_online(instance, &party_online);
        (online_instance, built, output, online_commitment)
    }

    #[test]
    fn a_rebuild_matches_the_prover_for_every_sealed_party() {
        // The property everything downstream rests on. If the rebuild diverged
        // for even one sealed party, the challenge would be taken over
        // different values on the two sides and no proof would verify.
        let c = circuit();
        for parties in [2usize, 3, 4, 8] {
            for sealed in 0..parties {
                let w = witness(0x5a);
                let (inst, built, output, online_commitment) =
                    make_online(&c, parties, 7, sealed, &w, (parties as u8).wrapping_add(60));
                let rebuilt = rebuild(&c, parties, 7, sealed, &inst).unwrap();
                assert_eq!(
                    rebuilt.commitment, built.commitment,
                    "N={parties} sealed={sealed}: preprocessing commitment differed"
                );
                assert_eq!(
                    rebuilt.online_commitment, online_commitment,
                    "N={parties} sealed={sealed}: online commitment differed"
                );
                assert_eq!(rebuilt.output, output, "N={parties} sealed={sealed}");
                assert_eq!(rebuilt.output, c.evaluate(&w).unwrap());
            }
        }
    }

    #[test]
    fn aux_travels_for_all_but_one_sealed_choice() {
        for parties in [2usize, 4, 64] {
            let travelling = (0..parties).filter(|&s| aux_travels(s, parties)).count();
            assert_eq!(travelling, parties - 1);
            assert!(!aux_travels(parties - 1, parties));
        }
    }

    #[test]
    fn sealing_the_last_party_omits_aux_and_still_rebuilds() {
        // The branch that is almost never taken, which is why it has a test.
        let c = circuit();
        let parties = 8;
        let w = witness(0x33);
        let (inst, built, output, _online_commitment) =
            make_online(&c, parties, 1, parties - 1, &w, 61);
        assert!(inst.aux.is_none());
        let rebuilt = rebuild(&c, parties, 1, parties - 1, &inst).unwrap();
        assert_eq!(rebuilt.commitment, built.commitment);
        assert_eq!(rebuilt.output, output);
    }

    #[test]
    fn a_missing_or_surplus_aux_is_refused() {
        let c = circuit();
        let parties = 8;
        let w = witness(0x44);

        let (mut inst, _, _, _) = make_online(&c, parties, 0, 2, &w, 62);
        inst.aux = None;
        assert_eq!(
            rebuild(&c, parties, 0, 2, &inst),
            Err(RebuildError::AuxPresence { expected: true })
        );

        let (mut inst, _, _, _) = make_online(&c, parties, 0, parties - 1, &w, 62);
        inst.aux = Some(vec![false; c.and_gates() as usize]);
        assert_eq!(
            rebuild(&c, parties, 0, parties - 1, &inst),
            Err(RebuildError::AuxPresence { expected: false })
        );
    }

    #[test]
    fn the_last_partys_commitment_binds_aux() {
        // The reason aux sits inside the payload rather than beside it: a
        // prover must not be able to pair one seed with two different aux
        // values depending on how the instance is used.
        let c = circuit();
        let parties = 4;
        let layout = Layout::of(&c);
        let seed = master(63);
        let aux_a: Vec<bool> = (0..c.and_gates() as usize).map(|i| i % 2 == 0).collect();
        let aux_b: Vec<bool> = aux_a.iter().map(|b| !b).collect();
        let last = parties - 1;

        let with_a = commit_party(0, last, parties, layout, &seed, Some(&aux_a));
        let with_b = commit_party(0, last, parties, layout, &seed, Some(&aux_b));
        assert_ne!(with_a, with_b, "the last party's commitment must bind aux");
        assert!(verify_party(
            &with_a,
            0,
            last,
            parties,
            layout,
            &seed,
            Some(&aux_a)
        ));
        assert!(!verify_party(
            &with_a,
            0,
            last,
            parties,
            layout,
            &seed,
            Some(&aux_b)
        ));

        // And a party that does not carry aux is unaffected by it.
        let other_a = commit_party(0, 0, parties, layout, &seed, Some(&aux_a));
        let other_b = commit_party(0, 0, parties, layout, &seed, Some(&aux_b));
        assert_eq!(other_a, other_b);
    }

    #[test]
    fn commitments_are_bound_to_their_instance_and_party() {
        let c = circuit();
        let parties = 4;
        let layout = Layout::of(&c);
        let seed = master(64);
        let base = commit_party(3, 1, parties, layout, &seed, None);
        assert_ne!(base, commit_party(4, 1, parties, layout, &seed, None));
        assert_ne!(base, commit_party(3, 2, parties, layout, &seed, None));
    }

    #[test]
    fn the_fold_depends_on_every_party_and_on_the_order() {
        let a = Commitment([1; 32]);
        let b = Commitment([2; 32]);
        let c = Commitment([3; 32]);
        let base = fold(0, &[a, b, c]);
        assert_ne!(base, fold(0, &[a, c, b]));
        assert_ne!(base, fold(1, &[a, b, c]));
        assert_ne!(base, fold(0, &[a, b, Commitment([9; 32])]));
    }

    #[test]
    fn neither_the_output_nor_the_online_commitment_alone_catches_every_flip() {
        // Why the verifier checks both, demonstrated rather than argued.
        //
        // The sealed party's broadcast is taken on trust, so the question is
        // what a flipped bit disturbs. Two things can notice, and they notice
        // different flips.
        //
        // The online commitment folds the opened parties' recomputed
        // broadcasts. A flip at gate `g` does not move their bits at `g` — the
        // operands there are unchanged — but it moves the masked value at `g`,
        // and so their bits at any later gate that reads it. A flip at the last
        // AND gate therefore moves nothing the commitment covers.
        //
        // The output notices a flip that reaches an output wire, and misses the
        // ones that cancel on the way.
        //
        // Measured over this circuit: 70 flips, 26 caught by the output, 60 by
        // the online commitment, and all 70 by one or the other. An earlier
        // version of this phase bound only the preprocessing commitment and the
        // masked output, and the gap was silent.
        let c = circuit();
        let parties = 8;
        let w = witness(0x21);
        let and_gates = c.and_gates() as usize;

        let mut by_output = 0usize;
        let mut by_commitment = 0usize;
        let mut by_either = 0usize;
        let mut total = 0usize;
        for seed_byte in 65u8..75 {
            let (inst, _, _, _) = make_online(&c, parties, 2, 3, &w, seed_byte);
            let honest = rebuild(&c, parties, 2, 3, &inst).unwrap();
            for gate in 0..and_gates {
                let mut tampered = inst.clone();
                tampered.sealed_broadcast[gate] = !tampered.sealed_broadcast[gate];
                let rebuilt = rebuild(&c, parties, 2, 3, &tampered).unwrap();
                let output_moved = rebuilt.output != honest.output;
                let commitment_moved = rebuilt.online_commitment != honest.online_commitment;
                total += 1;
                by_output += usize::from(output_moved);
                by_commitment += usize::from(commitment_moved);
                by_either += usize::from(output_moved || commitment_moved);
            }
        }
        assert!(by_output < total, "the output alone must miss some");
        assert!(
            by_commitment < total,
            "the online commitment alone must miss some, namely the last gate"
        );
        assert_eq!(by_either, total, "together they must catch every flip");
    }

    #[test]
    fn tampering_with_an_opened_seed_changes_the_commitment() {
        let c = circuit();
        let parties = 8;
        let w = witness(0x22);
        let (inst, built, _, _) = make_online(&c, parties, 0, 1, &w, 66);
        let mut tampered = inst.clone();
        let mut seeds = tampered.party_opening.seeds().to_vec();
        seeds[0] = [0x9e; SEED_LEN];
        tampered.party_opening = Opening::from_seeds(seeds);
        let rebuilt = rebuild(&c, parties, 0, 1, &tampered).unwrap();
        assert_ne!(rebuilt.commitment, built.commitment);
    }

    #[test]
    fn an_opened_instance_checks_against_its_master_seed() {
        let c = circuit();
        let parties = 8;
        let seed = master(67);
        let built = build(&c, parties, 5, &seed).unwrap();
        assert_eq!(
            check_opened(&c, parties, 5, &seed).unwrap(),
            built.commitment
        );
        // A different master seed gives a different instance.
        assert_ne!(
            check_opened(&c, parties, 5, &master(68)).unwrap(),
            built.commitment
        );
        // And the same seed at a different position gives a different one too.
        assert_ne!(
            check_opened(&c, parties, 6, &seed).unwrap(),
            built.commitment
        );
    }

    #[test]
    fn the_party_seeds_of_an_instance_come_from_its_master_seed() {
        let parties = 16;
        let seed = master(69);
        let a = party_seeds(&seed, parties);
        let b = SeedTree::from_root(seed, parties).leaf_seeds();
        assert_eq!(a, b);
        assert_eq!(a.len(), parties);
        // All distinct, so no two parties share state.
        for i in 0..parties {
            for j in (i + 1)..parties {
                assert_ne!(a[i], a[j]);
            }
        }
    }

    #[test]
    fn wrong_lengths_are_reported_rather_than_replayed() {
        let c = circuit();
        let parties = 4;
        let w = witness(0x55);
        let (inst, _, _, _) = make_online(&c, parties, 0, 0, &w, 70);

        let mut short = inst.clone();
        short.masked_input.pop();
        assert!(matches!(
            rebuild(&c, parties, 0, 0, &short),
            Err(RebuildError::WrongLength {
                field: "masked_input",
                ..
            })
        ));

        let mut short = inst.clone();
        short.sealed_broadcast.pop();
        assert!(matches!(
            rebuild(&c, parties, 0, 0, &short),
            Err(RebuildError::WrongLength {
                field: "sealed_broadcast",
                ..
            })
        ));

        let mut short = inst.clone();
        short.sealed_output_share.pop();
        assert!(matches!(
            rebuild(&c, parties, 0, 0, &short),
            Err(RebuildError::WrongLength {
                field: "sealed_output_share",
                ..
            })
        ));

        assert_eq!(
            rebuild(&c, parties, 0, parties, &inst),
            Err(RebuildError::SealedOutOfRange {
                sealed: parties,
                parties
            })
        );
    }

    #[test]
    fn a_real_circuit_rebuilds() {
        let c = sha256_block_circuit();
        let parties = 16;
        let w = pad_message(b"an instance witness");
        let (inst, built, output, online_commitment) = make_online(&c, parties, 3, 9, &w, 71);
        let rebuilt = rebuild(&c, parties, 3, 9, &inst).unwrap();
        assert_eq!(rebuilt.commitment, built.commitment);
        assert_eq!(rebuilt.online_commitment, online_commitment);
        assert_eq!(rebuilt.output, output);
        assert_eq!(rebuilt.output, c.evaluate(&w).unwrap());
    }
}
