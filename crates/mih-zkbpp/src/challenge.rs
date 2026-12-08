//! Fiat-Shamir: the verifier replaced by a hash.
//!
//! Phase 1 needed a live verifier to draw the challenges, and the whole
//! soundness argument rested on their arriving after the commitments were
//! fixed. Fiat-Shamir removes the verifier and keeps the ordering: the
//! challenges are a hash of the commitments, so a prover who wants a particular
//! challenge has to find commitments that hash to it, and the commitments are
//! what it would then have to cheat with.
//!
//! # What gets bound in
//!
//! Everything the prover could otherwise swap afterwards. For each repetition
//! that is all three output shares and all three commitments, in party order,
//! and the statement itself: the circuit's claimed output.
//!
//! The output shares matter as much as the commitments. A prover free to adjust
//! them after seeing the challenge could leave the views alone and move the
//! sealed share until the three reconstructed to whatever it wanted. Binding
//! them is what ties the repetitions to one statement.
//!
//! Note what is *not* bound in: the transmitted form. The seeds, the auxiliary
//! share, the second view's AND outputs. They do not need to be, because they
//! determine the commitments and output shares that are bound in, and changing
//! any of them changes those. This is the same economy as the proof itself,
//! applied to the hash input.
//!
//! # The ordering, restated
//!
//! In Phase 1 the simulator and the cheating prover were the same algorithm,
//! separated only by whether the challenge was known in advance. Fiat-Shamir is
//! what denies a real prover that knowledge: it can still manufacture a
//! transcript for a challenge it picks, but the hash will then name a different
//! one. The simulator keeps its power — it is allowed to program the random
//! oracle — which is exactly why the security argument moves into the random
//! oracle model here.
//!
//! # ROM and QROM
//!
//! Fiat-Shamir gives a proof secure in the random oracle model, and that is what
//! this phase implements. Against a quantum adversary the model to want is the
//! *quantum* random oracle model, where the adversary can query the oracle in
//! superposition and the usual rewinding argument does not go through.
//!
//! Unruh's transform is the construction with a QROM proof, and the ZKB++
//! authors report it costing roughly 1.6x to 2x in proof size for LowMC after
//! their optimisations, against a naive 4x. Their two schemes differ in exactly
//! this choice: Fish takes Fiat-Shamir and is smaller, Picnic takes Unruh and
//! is provable in the QROM.
//!
//! This project takes Fiat-Shamir, because the phase is about the size
//! reduction and the ROM is the model Phase 1 already worked in. The cost is
//! stated rather than hidden: these proofs have no post-quantum security
//! argument, only a classical one, despite being built from symmetric
//! primitives that would survive.

use mih_core::{pack_bits, Transcript};
use mih_zkboo::params::{CHALLENGES, PARTIES};

use crate::view::Binding;

/// Domain label for the whole protocol.
pub const PROTOCOL: &str = "mih/zkbpp/v1";

/// Start a transcript bound to one statement.
///
/// The circuit is identified by its shape rather than hashed gate by gate. Two
/// different circuits with the same arity, AND count and output width would
/// collide here, which is why the verifier is given the circuit separately and
/// checks the proof against it: the transcript's job is to stop a prover
/// reusing one proof for another output, not to identify the circuit.
pub fn begin(circuit: &mih_circuit::Circuit, claimed_output: &[bool]) -> Transcript {
    let mut transcript = Transcript::new(PROTOCOL);
    transcript.absorb_u64("arity", u64::from(circuit.arity()));
    transcript.absorb_u64("and_gates", u64::from(circuit.and_gates()));
    transcript.absorb_u64("outputs", circuit.outputs().len() as u64);
    transcript.absorb_bits("statement", claimed_output);
    transcript
}

/// Bind one repetition's commitments and output shares.
///
/// Called in repetition order by both sides. The repetition index goes in
/// explicitly so that reordering repetitions changes the challenge.
pub fn absorb_round(transcript: &mut Transcript, repetition: u32, binding: &Binding) {
    transcript.absorb_u64("repetition", u64::from(repetition));
    for party in 0..PARTIES {
        transcript.absorb_bits("output_share", &binding.output_shares[party]);
        transcript.absorb("commitment", binding.commitments[party].as_bytes());
    }
}

/// Draw one challenge per repetition, once every round has been absorbed.
///
/// Rejection sampling over the full range, as `mih-core` does it, rather than
/// the paper's two-bit pairs with `11` rejected. Both are uniform over three
/// values; this one reuses the transcript that already exists instead of adding
/// a second place where challenges are made.
pub fn finish(transcript: &mut Transcript, repetitions: u32) -> Vec<u32> {
    transcript.challenge_indices("challenge", CHALLENGES, repetitions as usize)
}

/// Derive the challenges for a whole proof in one call.
pub fn derive(
    circuit: &mih_circuit::Circuit,
    claimed_output: &[bool],
    rounds: &[Binding],
) -> Vec<u32> {
    let mut transcript = begin(circuit, claimed_output);
    for (repetition, binding) in rounds.iter().enumerate() {
        absorb_round(&mut transcript, repetition as u32, binding);
    }
    finish(&mut transcript, rounds.len() as u32)
}

/// A compact fingerprint of a round, for debugging a mismatch.
///
/// When a proof fails because the challenges differ, the question is always
/// which round diverged. This gives something to compare side by side without
/// printing whole views.
pub fn round_fingerprint(binding: &Binding) -> [u8; 8] {
    let mut transcript = Transcript::new("mih/zkbpp/fingerprint");
    for party in 0..PARTIES {
        transcript.absorb("share", &pack_bits(&binding.output_shares[party]));
        transcript.absorb("commitment", binding.commitments[party].as_bytes());
    }
    transcript.challenge_array::<8>("fingerprint")
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_circuit::{Circuit, CircuitBuilder};
    use mih_core::{Commitment, COMMITMENT_LEN};

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.and(x, y);
        b.output(z);
        b.build()
    }

    fn round(seed: u8) -> Binding {
        Binding {
            output_shares: [
                vec![seed % 2 == 0],
                vec![seed % 3 == 0],
                vec![seed % 5 == 0],
            ],
            commitments: [
                Commitment([seed; COMMITMENT_LEN]),
                Commitment([seed.wrapping_add(1); COMMITMENT_LEN]),
                Commitment([seed.wrapping_add(2); COMMITMENT_LEN]),
            ],
        }
    }

    fn rounds(n: u8) -> Vec<Binding> {
        (0..n).map(round).collect()
    }

    #[test]
    fn derivation_is_deterministic() {
        let c = circuit();
        let r = rounds(8);
        assert_eq!(derive(&c, &[true], &r), derive(&c, &[true], &r));
    }

    #[test]
    fn challenges_are_in_range_and_cover_the_domain() {
        let c = circuit();
        let challenges = derive(&c, &[true], &rounds(200));
        assert_eq!(challenges.len(), 200);
        assert!(challenges.iter().all(|&e| e < CHALLENGES));
        for value in 0..CHALLENGES {
            let count = challenges.iter().filter(|&&e| e == value).count();
            assert!(
                (40..=110).contains(&count),
                "value {value} appeared {count} times"
            );
        }
    }

    #[test]
    fn the_statement_is_bound_in() {
        // Otherwise one proof would serve for any claimed output.
        let c = circuit();
        let r = rounds(8);
        assert_ne!(derive(&c, &[true], &r), derive(&c, &[false], &r));
    }

    #[test]
    fn every_commitment_is_bound_in() {
        let c = circuit();
        for party in 0..PARTIES {
            let mut r = rounds(8);
            r[3].commitments[party] = Commitment([0xee; COMMITMENT_LEN]);
            assert_ne!(
                derive(&c, &[true], &r),
                derive(&c, &[true], &rounds(8)),
                "commitment of party {party} did not change the challenge"
            );
        }
    }

    #[test]
    fn every_output_share_is_bound_in() {
        // Including the sealed party's, which is the one a prover would move to
        // make the reconstruction land on a different statement.
        let c = circuit();
        for party in 0..PARTIES {
            let mut r = rounds(8);
            r[5].output_shares[party] = vec![true];
            if r[5].output_shares[party] == rounds(8)[5].output_shares[party] {
                r[5].output_shares[party] = vec![false];
            }
            assert_ne!(
                derive(&c, &[true], &r),
                derive(&c, &[true], &rounds(8)),
                "output share of party {party} did not change the challenge"
            );
        }
    }

    #[test]
    fn reordering_repetitions_changes_the_challenges() {
        let c = circuit();
        let mut swapped = rounds(8);
        swapped.swap(1, 6);
        assert_ne!(
            derive(&c, &[true], &swapped),
            derive(&c, &[true], &rounds(8))
        );
    }

    #[test]
    fn the_circuit_shape_is_bound_in() {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.input();
        let t = b.and(x, y);
        let u = b.and(t, z);
        b.output(u);
        let other = b.build();
        let r = rounds(8);
        assert_ne!(derive(&circuit(), &[true], &r), derive(&other, &[true], &r));
    }

    #[test]
    fn absorbing_round_by_round_matches_the_one_shot_call() {
        // The prover absorbs as it goes and the verifier may too; both must
        // agree with derive().
        let c = circuit();
        let r = rounds(5);
        let mut transcript = begin(&c, &[true]);
        for (i, round) in r.iter().enumerate() {
            absorb_round(&mut transcript, i as u32, round);
        }
        assert_eq!(finish(&mut transcript, 5), derive(&c, &[true], &r));
    }

    #[test]
    fn fingerprints_separate_rounds_that_differ() {
        let a = round(1);
        let mut b = round(1);
        assert_eq!(round_fingerprint(&a), round_fingerprint(&b));
        b.commitments[2] = Commitment([0x99; COMMITMENT_LEN]);
        assert_ne!(round_fingerprint(&a), round_fingerprint(&b));
    }

    #[test]
    fn only_the_binding_reaches_the_transcript() {
        // Stated as a test because it is a deliberate omission rather than an
        // oversight: seeds, the auxiliary share and the second view's AND
        // outputs never reach the transcript. They determine the commitments,
        // and those are bound. The Binding type is the whole hash input, so
        // two rounds with equal bindings must give equal challenges however
        // they were produced.
        let c = circuit();
        let r = rounds(4);
        let copied: Vec<Binding> = r.iter().cloned().collect();
        assert_eq!(derive(&c, &[true], &r), derive(&c, &[true], &copied));
    }
}
