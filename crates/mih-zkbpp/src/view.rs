//! What actually travels, and what the verifier rebuilds from it.
//!
//! The view itself is unchanged from Phase 1: a seed, an input share, and one
//! bit per AND gate. What changes is how little of it has to be sent. Three of
//! the six ZKB++ optimisations live here, and all three are the same
//! observation applied in different places: if the verifier can recompute a
//! value, sending it is waste.
//!
//! **Commitments.** Phase 1 sent all three per repetition. The verifier can
//! rebuild both opened views in full, and the opening randomness comes from the
//! seed it already has, so it can recompute their commitments too. Only the
//! sealed one has to be sent, and it is sent precisely because the view behind
//! it never will be.
//!
//! **Output shares.** Phase 1 sent all three. The opened views produce two of
//! them, and the third follows from the statement: `y_2 = y XOR y_0 XOR y_1`.
//! None need to be sent at all.
//!
//! **The first opened view's AND outputs.** Phase 1 sent them so the verifier
//! could compare them against its own replay. But a comparison between a
//! received value and a recomputed one is won by the recomputed one: if they
//! differ, the proof is rejected, so the received copy only ever confirms what
//! was already known. Drop it and let the commitment do the work. The verifier
//! replays those AND outputs, builds the view, recomputes the commitment, and a
//! prover who replayed differently fails to match it.
//!
//! That last one is the subtle trade. Phase 1 rejected an inconsistent pair with
//! a specific error naming the first AND gate that disagreed. Here the same
//! cheating prover fails the commitment check instead, and the proof says only
//! that a commitment did not match. The information is gone from the failure
//! message, not from the guarantee.
//!
//! # What is left
//!
//! Per repetition: one commitment, two seeds, the auxiliary share when it is
//! opened, and the second opened view's AND outputs. Everything else is
//! recomputed.

use mih_circuit::Circuit;
use mih_core::{Commitment, Position, Seed};
use mih_zkboo::decompose::{replay, DecomposeError};
use mih_zkboo::params::{CHALLENGES, OPENED_VIEWS, PARTIES};
use mih_zkboo::view::View;

use crate::share::{auxiliary_is_opened, PartyRandomness, SeededSharing, AUXILIARY_PARTY};

/// Why a transmitted round could not be rebuilt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RebuildError {
    /// The challenge named no party.
    ChallengeOutOfRange { challenge: u32 },
    /// The auxiliary share was needed and absent, or present and not needed.
    ///
    /// Both directions are errors. A missing share cannot be worked around, and
    /// an unexpected one is a proof that does not have the shape the protocol
    /// defines, which is a thing to reject rather than to tolerate.
    AuxiliaryShare { expected: bool },
    /// A transmitted field had the wrong length for the circuit.
    WrongLength {
        field: &'static str,
        expected: usize,
        got: usize,
    },
    /// The replay could not run.
    Replay(DecomposeError),
}

impl From<DecomposeError> for RebuildError {
    fn from(error: DecomposeError) -> Self {
        RebuildError::Replay(error)
    }
}

impl core::fmt::Display for RebuildError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RebuildError::ChallengeOutOfRange { challenge } => {
                write!(f, "challenge {challenge} names no party")
            }
            RebuildError::AuxiliaryShare { expected: true } => {
                write!(
                    f,
                    "the auxiliary share is opened by this challenge but absent"
                )
            }
            RebuildError::AuxiliaryShare { expected: false } => {
                write!(
                    f,
                    "an auxiliary share was sent that this challenge does not open"
                )
            }
            RebuildError::WrongLength {
                field,
                expected,
                got,
            } => write!(f, "{field} has length {got}, expected {expected}"),
            RebuildError::Replay(error) => write!(f, "{error}"),
        }
    }
}

/// Everything one repetition transmits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opened {
    /// Seeds of the two opened parties, in pair order.
    pub seeds: [Seed; OPENED_VIEWS],
    /// The auxiliary share, present exactly when this challenge opens party 2.
    pub auxiliary: Option<Vec<bool>>,
    /// The AND outputs of the second opened party, which cannot be recomputed
    /// without the sealed view.
    pub second_and_outputs: Vec<bool>,
    /// The commitment to the sealed view.
    pub sealed_commitment: Commitment,
}

impl Opened {
    /// Party indices of the opened pair, in the order the fields use.
    pub fn parties(challenge: u32) -> [usize; OPENED_VIEWS] {
        let first = challenge as usize % PARTIES;
        [first, (first + 1) % PARTIES]
    }

    /// The party whose view stays sealed.
    pub fn sealed_party(challenge: u32) -> usize {
        (challenge as usize + 2) % PARTIES
    }
}

/// The part of a repetition the challenge is derived from.
///
/// Separated from the views on purpose. The prover has this before it knows
/// which views will be opened — in a non-interactive proof it must, since the
/// challenge is a function of exactly these values — while the verifier arrives
/// at the same thing from the other direction, by rebuilding. Both sides hand
/// the identical type to the challenge derivation, so there is no second
/// definition of what the challenge was computed over.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    /// All three output shares.
    pub output_shares: [Vec<bool>; PARTIES],
    /// All three commitments.
    pub commitments: [Commitment; PARTIES],
}

/// What the verifier gets back: the full picture of one repetition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rebuilt {
    /// The two opened views, reconstructed in full.
    pub views: [View; OPENED_VIEWS],
    /// Two output shares recomputed and one inferred, two commitments
    /// recomputed and one received.
    pub binding: Binding,
}

/// Rebuild one repetition from what was transmitted.
///
/// This is the verifier's work, but the prover calls it too, on its own
/// transmission, to obtain the commitments and output shares the challenge is
/// derived from. One implementation, so the two cannot disagree about what the
/// challenge was computed over — which in a non-interactive proof is the
/// difference between a proof that verifies and one that does not.
pub fn rebuild(
    circuit: &Circuit,
    repetition: u32,
    challenge: u32,
    opened: &Opened,
    claimed_output: &[bool],
) -> Result<Rebuilt, RebuildError> {
    if challenge >= CHALLENGES {
        return Err(RebuildError::ChallengeOutOfRange { challenge });
    }
    let and_gates = circuit.and_gates() as usize;
    let input_bits = circuit.arity() as usize;
    let parties = Opened::parties(challenge);
    let sealed = Opened::sealed_party(challenge);

    if opened.second_and_outputs.len() != and_gates {
        return Err(RebuildError::WrongLength {
            field: "second_and_outputs",
            expected: and_gates,
            got: opened.second_and_outputs.len(),
        });
    }
    let needs_auxiliary = auxiliary_is_opened(challenge);
    match (&opened.auxiliary, needs_auxiliary) {
        (Some(aux), true) => {
            if aux.len() != input_bits {
                return Err(RebuildError::WrongLength {
                    field: "auxiliary",
                    expected: input_bits,
                    got: aux.len(),
                });
            }
        }
        (None, false) => {}
        (_, expected) => return Err(RebuildError::AuxiliaryShare { expected }),
    }

    // Input shares of the opened pair: the derivable ones from their seeds, the
    // auxiliary one from the wire if this challenge opens it.
    let mut input_shares: [Vec<bool>; OPENED_VIEWS] = [Vec::new(), Vec::new()];
    let mut randomness = Vec::with_capacity(OPENED_VIEWS);
    for slot in 0..OPENED_VIEWS {
        let party = parties[slot];
        let r = PartyRandomness::expand(&opened.seeds[slot], party, and_gates, input_bits);
        input_shares[slot] = match &r.share {
            Some(share) => share.clone(),
            None => opened
                .auxiliary
                .clone()
                .expect("checked above: the auxiliary party is opened"),
        };
        randomness.push(r);
    }

    // The first opened party's AND outputs are recomputed, not received.
    let replayed = replay(
        circuit,
        parties[0],
        [&input_shares[0], &input_shares[1]],
        [&randomness[0].tape, &randomness[1].tape],
        &opened.second_and_outputs,
    )?;

    let views = [
        View::new(
            opened.seeds[0],
            input_shares[0].clone(),
            replayed.and_outputs().to_vec(),
        ),
        View::new(
            opened.seeds[1],
            input_shares[1].clone(),
            opened.second_and_outputs.clone(),
        ),
    ];

    let mut output_shares: [Vec<bool>; PARTIES] = [Vec::new(), Vec::new(), Vec::new()];
    output_shares[parties[0]] = replayed.output_share(0).to_vec();
    output_shares[parties[1]] = replayed.output_share(1).to_vec();
    output_shares[sealed] = claimed_output
        .iter()
        .zip(&output_shares[parties[0]])
        .zip(&output_shares[parties[1]])
        .map(|((y, a), b)| y ^ a ^ b)
        .collect();

    let mut commitments = [opened.sealed_commitment; PARTIES];
    for slot in 0..OPENED_VIEWS {
        commitments[parties[slot]] = views[slot].commit(Position {
            repetition,
            party: parties[slot] as u32,
        });
    }

    Ok(Rebuilt {
        views,
        binding: Binding {
            output_shares,
            commitments,
        },
    })
}

/// Build the three full views of one repetition, as the prover does.
///
/// Separate from [`rebuild`] because the prover has the witness and does not
/// have to infer anything: it runs the decomposition and reads the answers off.
pub fn prover_views(
    sharing: &SeededSharing,
    seeds: &[Seed; PARTIES],
    execution: &mih_zkboo::decompose::Execution,
) -> [View; PARTIES] {
    [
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
            seeds[AUXILIARY_PARTY],
            sharing.auxiliary().to_vec(),
            execution.and_outputs(AUXILIARY_PARTY).to_vec(),
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_circuit::CircuitBuilder;
    use mih_core::{Prg, SEED_LEN};
    use mih_zkboo::decompose::{execute, Tapes};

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

    fn seeds(base: u8) -> [Seed; PARTIES] {
        let mut prg = Prg::from_seed([base; SEED_LEN]);
        [prg.next_seed(), prg.next_seed(), prg.next_seed()]
    }

    fn witness(byte: u8) -> Vec<bool> {
        (0..8).map(|i| (byte >> i) & 1 == 1).collect()
    }

    /// Run one repetition honestly and hand back what would be transmitted,
    /// alongside what the prover itself computed.
    fn one_round(
        circuit: &Circuit,
        w: &[bool],
        base: u8,
        repetition: u32,
        challenge: u32,
    ) -> (Opened, [View; PARTIES], Vec<Vec<bool>>, Vec<Commitment>) {
        let and_gates = circuit.and_gates() as usize;
        let k = seeds(base);
        let sharing = SeededSharing::split(w, &k, and_gates);
        let randomness: Vec<PartyRandomness> = (0..PARTIES)
            .map(|p| PartyRandomness::expand(&k[p], p, and_gates, w.len()))
            .collect();
        let tapes = Tapes::from_bits([
            randomness[0].tape.clone(),
            randomness[1].tape.clone(),
            randomness[2].tape.clone(),
        ]);
        let zkboo_sharing = mih_zkboo::share::Sharing::from_shares([
            sharing.share(0).to_vec(),
            sharing.share(1).to_vec(),
            sharing.share(2).to_vec(),
        ]);
        let execution = execute(circuit, &zkboo_sharing, &tapes).unwrap();
        let views = prover_views(&sharing, &k, &execution);

        let parties = Opened::parties(challenge);
        let sealed = Opened::sealed_party(challenge);
        let opened = Opened {
            seeds: [k[parties[0]], k[parties[1]]],
            auxiliary: if auxiliary_is_opened(challenge) {
                Some(sharing.auxiliary().to_vec())
            } else {
                None
            },
            second_and_outputs: execution.and_outputs(parties[1]).to_vec(),
            sealed_commitment: views[sealed].commit(Position {
                repetition,
                party: sealed as u32,
            }),
        };
        let output_shares = (0..PARTIES)
            .map(|p| execution.output_share(p).to_vec())
            .collect();
        let commitments = (0..PARTIES)
            .map(|p| {
                views[p].commit(Position {
                    repetition,
                    party: p as u32,
                })
            })
            .collect();
        (opened, views, output_shares, commitments)
    }

    #[test]
    fn the_verifier_rebuilds_exactly_what_the_prover_had() {
        // The property everything else rests on. If the rebuild diverged from
        // the prover anywhere, the Fiat-Shamir challenge would be computed over
        // different values on the two sides and no proof would ever verify.
        let c = circuit();
        for byte in [0u8, 1, 0x5a, 0xff] {
            let w = witness(byte);
            let y = c.evaluate(&w).unwrap();
            for challenge in 0..CHALLENGES {
                let (opened, views, shares, commitments) =
                    one_round(&c, &w, byte.wrapping_add(1), 4, challenge);
                let rebuilt = rebuild(&c, 4, challenge, &opened, &y).unwrap();

                let parties = Opened::parties(challenge);
                for slot in 0..OPENED_VIEWS {
                    assert_eq!(rebuilt.views[slot], views[parties[slot]]);
                }
                for party in 0..PARTIES {
                    assert_eq!(
                        rebuilt.binding.output_shares[party], shares[party],
                        "share {party}"
                    );
                    assert_eq!(
                        rebuilt.binding.commitments[party], commitments[party],
                        "commit {party}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_first_opened_view_is_recomputed_and_never_sent() {
        // O6 made concrete: nothing in Opened carries the first party's AND
        // outputs, and the rebuild still produces them.
        let c = circuit();
        let w = witness(0x33);
        let y = c.evaluate(&w).unwrap();
        let (opened, views, _, _) = one_round(&c, &w, 7, 0, 1);
        let rebuilt = rebuild(&c, 0, 1, &opened, &y).unwrap();
        let first = Opened::parties(1)[0];
        assert_eq!(rebuilt.views[0].and_outputs(), views[first].and_outputs());
        assert_ne!(opened.second_and_outputs, views[first].and_outputs());
    }

    #[test]
    fn the_sealed_output_share_is_inferred_from_the_statement() {
        let c = circuit();
        let w = witness(0x77);
        let y = c.evaluate(&w).unwrap();
        let (opened, _, shares, _) = one_round(&c, &w, 8, 2, 0);
        let rebuilt = rebuild(&c, 2, 0, &opened, &y).unwrap();
        let sealed = Opened::sealed_party(0);
        assert_eq!(rebuilt.binding.output_shares[sealed], shares[sealed]);
        // And it really is inferred: a different claimed output moves it.
        let wrong: Vec<bool> = y.iter().map(|b| !b).collect();
        let other = rebuild(&c, 2, 0, &opened, &wrong).unwrap();
        assert_ne!(other.binding.output_shares[sealed], shares[sealed]);
    }

    #[test]
    fn the_auxiliary_share_travels_only_when_it_is_opened() {
        let c = circuit();
        let w = witness(0x11);
        for challenge in 0..CHALLENGES {
            let (opened, _, _, _) = one_round(&c, &w, 9, 0, challenge);
            assert_eq!(opened.auxiliary.is_some(), auxiliary_is_opened(challenge));
        }
    }

    #[test]
    fn a_missing_or_surplus_auxiliary_share_is_rejected() {
        let c = circuit();
        let w = witness(0x22);
        let y = c.evaluate(&w).unwrap();

        let (mut opened, _, _, _) = one_round(&c, &w, 10, 0, 1);
        opened.auxiliary = None;
        assert_eq!(
            rebuild(&c, 0, 1, &opened, &y),
            Err(RebuildError::AuxiliaryShare { expected: true })
        );

        let (mut opened, _, _, _) = one_round(&c, &w, 10, 0, 0);
        opened.auxiliary = Some(vec![false; 8]);
        assert_eq!(
            rebuild(&c, 0, 0, &opened, &y),
            Err(RebuildError::AuxiliaryShare { expected: false })
        );
    }

    #[test]
    fn a_tampered_second_view_changes_the_recomputed_commitments() {
        // Phase 1 caught this with an explicit replay comparison. Here the
        // commitment check has to catch it, because the comparison is gone.
        let c = circuit();
        let w = witness(0x44);
        let y = c.evaluate(&w).unwrap();
        let (opened, _, _, commitments) = one_round(&c, &w, 11, 3, 2);

        let mut tampered = opened.clone();
        tampered.second_and_outputs[0] = !tampered.second_and_outputs[0];
        let rebuilt = rebuild(&c, 3, 2, &tampered, &y).unwrap();

        let parties = Opened::parties(2);
        let changed = (0..OPENED_VIEWS)
            .filter(|&slot| {
                rebuilt.binding.commitments[parties[slot]] != commitments[parties[slot]]
            })
            .count();
        assert!(
            changed > 0,
            "a tampered view must move at least one commitment"
        );
    }

    #[test]
    fn a_wrong_length_is_reported_rather_than_replayed() {
        let c = circuit();
        let w = witness(0x55);
        let y = c.evaluate(&w).unwrap();
        let (mut opened, _, _, _) = one_round(&c, &w, 12, 0, 0);
        opened.second_and_outputs.pop();
        assert!(matches!(
            rebuild(&c, 0, 0, &opened, &y),
            Err(RebuildError::WrongLength {
                field: "second_and_outputs",
                ..
            })
        ));
    }

    #[test]
    fn an_out_of_range_challenge_is_rejected() {
        let c = circuit();
        let w = witness(0x66);
        let y = c.evaluate(&w).unwrap();
        let (opened, _, _, _) = one_round(&c, &w, 13, 0, 0);
        assert_eq!(
            rebuild(&c, 0, 7, &opened, &y),
            Err(RebuildError::ChallengeOutOfRange { challenge: 7 })
        );
    }

    #[test]
    fn the_sealed_party_is_the_one_in_neither_slot() {
        for challenge in 0..CHALLENGES {
            let [a, b] = Opened::parties(challenge);
            let sealed = Opened::sealed_party(challenge);
            assert_ne!(sealed, a);
            assert_ne!(sealed, b);
            assert_eq!(a + b + sealed, 0 + 1 + 2);
        }
    }
}
