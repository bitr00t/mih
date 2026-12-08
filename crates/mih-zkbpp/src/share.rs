//! Pseudorandom input shares, and what a seed unlocks now.
//!
//! Phase 1 sent all three input shares in full. Two of them did not have to be:
//! a share that is uniform can be drawn from a seed instead, and the seed is
//! already travelling inside the view. So two of the three shares become
//! `G(k_i)` and only the third has to be transmitted, and only when it is
//! opened.
//!
//! This is the first two of the six optimisations the ZKB++ paper lists over
//! ZKBoo (Chase et al., CCS 2017). It is also the one that forces a decision
//! about the shape of the sharing, because the three shares stop being
//! interchangeable.
//!
//! # The auxiliary share
//!
//! Parties 0 and 1 hold `G(k_0)` and `G(k_1)`. Party 2 holds the remainder,
//! `x XOR G(k_0) XOR G(k_1)`, which depends on the witness and therefore cannot
//! come from a seed. It is the *auxiliary* share, and it is the only one that
//! ever has to be sent.
//!
//! The verifier opens an adjacent pair, so party 2 is in the opened pair for two
//! challenges out of three. The expected cost per repetition is therefore two
//! thirds of one share rather than three whole ones.
//!
//! Which party carries the remainder is a free choice, and the choice is fixed
//! here rather than left to the caller. The prover and the verifier must agree,
//! and a protocol where that agreement is a parameter is a protocol with a way
//! to disagree.
//!
//! # Seed layout
//!
//! A seed now unlocks three things rather than two: the randomness tape, the
//! commitment opening, and — for parties 0 and 1 — the input share. They are
//! drawn from the stream in that order.
//!
//! Tape and opening keep the positions ZKBoo gave them, so the two protocols
//! agree on the common prefix of the expansion and the share is simply appended
//! after it. That is not required by anything; it costs nothing and it means a
//! seed can be read by either protocol's expansion without the bytes shifting
//! underneath.
//!
//! The positions are word-aligned, not bit-aligned. The generator is a block
//! cipher read out in 32-bit words, and a request that ends mid-word leaves the
//! rest of that word unused, so the share sits `ceil(and_gates / 32)` words
//! past the start plus the eight words of the opening. Two circuits whose AND
//! counts fall in the same word therefore produce the same share from the same
//! seed. Nothing depends on this either way, since both sides compute the
//! offset from the same circuit, but the obvious assumption is that one more
//! AND gate moves everything after it, and it does not.
//!
//! The auxiliary party draws tape and opening and then stops. It does not draw a
//! share and discard it, because a value that is derived and thrown away is a
//! value someone will later mistake for the real one.

use mih_core::{Prg, Seed, OPENING_LEN};
use mih_zkboo::params::PARTIES;

/// The party whose share is the XOR remainder rather than a seed expansion.
pub const AUXILIARY_PARTY: usize = 2;

/// True when this party's input share can be recomputed from its seed.
pub const fn is_derivable(party: usize) -> bool {
    party % PARTIES != AUXILIARY_PARTY
}

/// Everything one party's seed expands to.
///
/// `share` is `None` exactly for the auxiliary party.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartyRandomness {
    /// One bit per AND gate.
    pub tape: Vec<bool>,
    /// Hiding randomness for this party's commitment.
    pub opening: [u8; OPENING_LEN],
    /// The input share, for the two parties that have a derivable one.
    pub share: Option<Vec<bool>>,
}

impl PartyRandomness {
    /// Expand a seed for `party`: tape, then opening, then the share.
    ///
    /// The order is the contract, and it is the same contract ZKBoo made plus
    /// one item. Drawing the share first would shift every tape bit and the
    /// symptom would be proofs that fail to verify with nothing visibly wrong.
    pub fn expand(seed: &Seed, party: usize, and_gates: usize, input_bits: usize) -> Self {
        let mut prg = Prg::from_seed(*seed);
        let tape = prg.tape(and_gates);
        let opening = prg.next_bytes::<OPENING_LEN>();
        let share = if is_derivable(party) {
            Some(prg.next_bits(input_bits))
        } else {
            None
        };
        PartyRandomness {
            tape,
            opening,
            share,
        }
    }
}

/// A three-way sharing in which two shares are seeded and one is the remainder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeededSharing {
    shares: [Vec<bool>; PARTIES],
}

impl SeededSharing {
    /// Split `secret` using one seed per party.
    ///
    /// Only the two derivable parties' seeds contribute; the auxiliary share is
    /// whatever makes the three XOR to the secret.
    pub fn split(secret: &[bool], seeds: &[Seed; PARTIES], and_gates: usize) -> Self {
        let mut shares: [Vec<bool>; PARTIES] = [Vec::new(), Vec::new(), Vec::new()];
        for party in 0..PARTIES {
            if let Some(share) =
                PartyRandomness::expand(&seeds[party], party, and_gates, secret.len()).share
            {
                shares[party] = share;
            }
        }
        shares[AUXILIARY_PARTY] = (0..secret.len())
            .map(|i| {
                let mut bit = secret[i];
                for (party, share) in shares.iter().enumerate() {
                    if party != AUXILIARY_PARTY {
                        bit ^= share[i];
                    }
                }
                bit
            })
            .collect();
        SeededSharing { shares }
    }

    /// Rebuild a sharing from the seeds and a transmitted auxiliary share, which
    /// is what the verifier does.
    pub fn from_parts(seeds: &[Seed; PARTIES], auxiliary: Vec<bool>, and_gates: usize) -> Self {
        let input_bits = auxiliary.len();
        let mut shares: [Vec<bool>; PARTIES] = [Vec::new(), Vec::new(), Vec::new()];
        for party in 0..PARTIES {
            if let Some(share) =
                PartyRandomness::expand(&seeds[party], party, and_gates, input_bits).share
            {
                shares[party] = share;
            }
        }
        shares[AUXILIARY_PARTY] = auxiliary;
        SeededSharing { shares }
    }

    pub fn share(&self, party: usize) -> &[bool] {
        &self.shares[party % PARTIES]
    }

    /// The one share that cannot be recomputed from a seed.
    pub fn auxiliary(&self) -> &[bool] {
        &self.shares[AUXILIARY_PARTY]
    }

    pub fn len(&self) -> usize {
        self.shares[AUXILIARY_PARTY].len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn reconstruct(&self) -> Vec<bool> {
        mih_zkboo::share::reconstruct(&self.shares[0], &self.shares[1], &self.shares[2])
    }
}

/// Whether the auxiliary share has to be transmitted for a given challenge.
///
/// The opened pair is `(e, e + 1)`. Party 2 is in it unless `e == 0`, so this is
/// true for two challenges out of three, which is where the expected cost of two
/// thirds of a share per repetition comes from.
pub fn auxiliary_is_opened(challenge: u32) -> bool {
    let first = challenge as usize % PARTIES;
    first == AUXILIARY_PARTY || (first + 1) % PARTIES == AUXILIARY_PARTY
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_core::SEED_LEN;
    use mih_zkboo::params::CHALLENGES;

    fn seeds(base: u8) -> [Seed; PARTIES] {
        [
            [base; SEED_LEN],
            [base.wrapping_add(1); SEED_LEN],
            [base.wrapping_add(2); SEED_LEN],
        ]
    }

    fn secret(len: usize) -> Vec<bool> {
        (0..len).map(|i| i % 3 == 0 || i % 7 == 1).collect()
    }

    #[test]
    fn a_sharing_reconstructs_to_the_secret() {
        for len in [0usize, 1, 7, 8, 9, 128, 512] {
            let s = secret(len);
            let sharing = SeededSharing::split(&s, &seeds(1), 40);
            assert_eq!(sharing.reconstruct(), s, "failed at length {len}");
            assert_eq!(sharing.len(), len);
        }
    }

    #[test]
    fn exactly_one_party_is_not_derivable() {
        let derivable: Vec<usize> = (0..PARTIES).filter(|&p| is_derivable(p)).collect();
        assert_eq!(derivable, vec![0, 1]);
        assert!(!is_derivable(AUXILIARY_PARTY));
    }

    #[test]
    fn the_derivable_shares_come_out_of_their_seeds() {
        // The property the saving rests on: a verifier holding a seed can
        // reproduce that party's share without being told it.
        let s = secret(64);
        let k = seeds(2);
        let sharing = SeededSharing::split(&s, &k, 40);
        for party in 0..PARTIES {
            let expanded = PartyRandomness::expand(&k[party], party, 40, 64).share;
            if is_derivable(party) {
                assert_eq!(expanded.as_deref(), Some(sharing.share(party)));
            } else {
                assert_eq!(expanded, None);
            }
        }
    }

    #[test]
    fn the_auxiliary_share_depends_on_the_witness() {
        // Which is why it cannot come from a seed. Same seeds, different
        // secret, different auxiliary share, identical derivable shares.
        let k = seeds(3);
        let a = SeededSharing::split(&secret(64), &k, 40);
        let other: Vec<bool> = secret(64).iter().map(|b| !b).collect();
        let b = SeededSharing::split(&other, &k, 40);
        assert_eq!(a.share(0), b.share(0));
        assert_eq!(a.share(1), b.share(1));
        assert_ne!(a.auxiliary(), b.auxiliary());
    }

    #[test]
    fn a_verifier_rebuilds_the_sharing_from_seeds_and_the_auxiliary_share() {
        let s = secret(128);
        let k = seeds(4);
        let original = SeededSharing::split(&s, &k, 77);
        let rebuilt = SeededSharing::from_parts(&k, original.auxiliary().to_vec(), 77);
        assert_eq!(rebuilt, original);
        assert_eq!(rebuilt.reconstruct(), s);
    }

    #[test]
    fn the_seed_layout_agrees_with_zkboo_on_tape_and_opening() {
        // Tape and opening keep the positions ZKBoo gave them; the share is
        // appended after. If this ever stops holding, the two protocols have
        // silently diverged on what a seed means.
        let seed = [9u8; SEED_LEN];
        let zkboo = mih_zkboo::view::PartyRandomness::expand(&seed, 200);
        let zkbpp = PartyRandomness::expand(&seed, 0, 200, 64);
        assert_eq!(zkbpp.tape, zkboo.tape);
        assert_eq!(zkbpp.opening, zkboo.opening);
        assert!(zkbpp.share.is_some());
    }

    #[test]
    fn the_auxiliary_party_draws_tape_and_opening_and_stops() {
        let seed = [10u8; SEED_LEN];
        let aux = PartyRandomness::expand(&seed, AUXILIARY_PARTY, 100, 64);
        let derivable = PartyRandomness::expand(&seed, 0, 100, 64);
        assert_eq!(aux.tape, derivable.tape);
        assert_eq!(aux.opening, derivable.opening);
        assert_eq!(aux.share, None);
    }

    #[test]
    fn the_auxiliary_share_is_opened_for_two_challenges_in_three() {
        // The source of the expected two-thirds cost.
        let opened: Vec<u32> = (0..CHALLENGES)
            .filter(|&c| auxiliary_is_opened(c))
            .collect();
        assert_eq!(opened, vec![1, 2]);
        assert!(!auxiliary_is_opened(0));
    }

    #[test]
    fn splitting_is_deterministic_in_the_seeds() {
        let s = secret(96);
        assert_eq!(
            SeededSharing::split(&s, &seeds(5), 30),
            SeededSharing::split(&s, &seeds(5), 30)
        );
    }

    #[test]
    fn different_seeds_give_different_shares_of_the_same_secret() {
        let s = secret(96);
        let a = SeededSharing::split(&s, &seeds(6), 30);
        let b = SeededSharing::split(&s, &seeds(9), 30);
        assert_ne!(a, b);
        assert_eq!(a.reconstruct(), b.reconstruct());
    }

    #[test]
    fn the_tape_length_shifts_the_share_at_word_granularity() {
        // The expansion is positional, so the share moves when the tape before
        // it changes length. But not by the bit, and not even by the byte: the
        // generator is a block cipher read out in 32-bit words, and a request
        // that ends mid-word leaves the rest of that word unused.
        //
        // So tapes of 33 through 64 bits all leave the share in the same place,
        // and only the step to 65 moves it.
        //
        // Harmless, because prover and verifier compute the same offset from
        // the same circuit. Worth pinning because the obvious assumption is that
        // one more AND gate moves everything after it, and it does not.
        let seed = [11u8; SEED_LEN];
        let at = |and_gates| PartyRandomness::expand(&seed, 0, and_gates, 64).share;
        assert_eq!(at(33), at(64), "the same two words");
        assert_ne!(at(64), at(65), "a third word shifts it");
        assert_eq!(at(65), at(96), "and then it holds again");
    }
}
