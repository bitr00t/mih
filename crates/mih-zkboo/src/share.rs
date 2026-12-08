//! Three-way additive secret sharing over GF(2).
//!
//! The witness is split so that `x = x_0 XOR x_1 XOR x_2`. Any two shares are
//! jointly uniform and reveal nothing about `x`; all three reconstruct it. That
//! gap is the whole source of zero-knowledge in the protocol, because the
//! verifier only ever sees two of the three views.
//!
//! Two things are deliberately not here. There is no threshold structure beyond
//! "two is nothing, three is everything", because ZKBoo needs nothing more. And
//! shares are not derived from seeds yet: Phase 1 stores all three, and Phase 2
//! is where two of them become recomputable from a seed and only the third is
//! transmitted. Keeping that change for Phase 2 means its size reduction can be
//! measured against something.

use mih_core::Prg;

use crate::params::PARTIES;

/// A three-way sharing of a bit string.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sharing {
    shares: [Vec<bool>; PARTIES],
}

impl Sharing {
    /// Split `secret` into three shares, drawing two uniformly and fixing the
    /// third so the sum is right.
    ///
    /// Which share is the remainder does not matter here, since all three are
    /// transmitted. It starts to matter in Phase 2.
    pub fn split(secret: &[bool], prg: &mut Prg) -> Self {
        let first = prg.next_bits(secret.len());
        let second = prg.next_bits(secret.len());
        let third: Vec<bool> = secret
            .iter()
            .zip(&first)
            .zip(&second)
            .map(|((s, a), b)| s ^ a ^ b)
            .collect();
        Sharing {
            shares: [first, second, third],
        }
    }

    /// Assemble a sharing from three explicit shares, as a verifier does when
    /// it reads them out of a proof.
    pub fn from_shares(shares: [Vec<bool>; PARTIES]) -> Self {
        let len = shares[0].len();
        assert!(
            shares.iter().all(|s| s.len() == len),
            "shares must all have the same length"
        );
        Sharing { shares }
    }

    /// The share held by one party.
    pub fn share(&self, party: usize) -> &[bool] {
        &self.shares[party % PARTIES]
    }

    /// All three shares.
    pub fn shares(&self) -> &[Vec<bool>; PARTIES] {
        &self.shares
    }

    /// Length of the shared string in bits.
    pub fn len(&self) -> usize {
        self.shares[0].len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Recover the secret. Needs all three shares, which is exactly why a
    /// verifier holding two of them learns nothing.
    pub fn reconstruct(&self) -> Vec<bool> {
        reconstruct(&self.shares[0], &self.shares[1], &self.shares[2])
    }
}

/// XOR three bit strings of equal length.
///
/// Used on input shares and on output shares alike, which is the reason it is a
/// free function rather than a method: the outputs of the three parties are not
/// a [`Sharing`], but they reconstruct the same way.
pub fn reconstruct(a: &[bool], b: &[bool], c: &[bool]) -> Vec<bool> {
    assert!(
        a.len() == b.len() && b.len() == c.len(),
        "shares must all have the same length"
    );
    (0..a.len()).map(|i| a[i] ^ b[i] ^ c[i]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_core::SEED_LEN;

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn secret(len: usize) -> Vec<bool> {
        (0..len).map(|i| i % 3 == 0 || i % 7 == 1).collect()
    }

    #[test]
    fn a_sharing_reconstructs_to_the_secret() {
        for len in [0usize, 1, 7, 8, 9, 128, 512] {
            let s = secret(len);
            let sharing = Sharing::split(&s, &mut prg(1));
            assert_eq!(sharing.reconstruct(), s, "failed at length {len}");
            assert_eq!(sharing.len(), len);
        }
    }

    #[test]
    fn every_share_has_the_secret_length() {
        let sharing = Sharing::split(&secret(333), &mut prg(2));
        for party in 0..PARTIES {
            assert_eq!(sharing.share(party).len(), 333);
        }
    }

    #[test]
    fn no_single_share_equals_the_secret() {
        // Not a privacy proof, just a guard against the degenerate split where
        // one party is handed the witness and the others get zeros.
        let s = secret(256);
        let sharing = Sharing::split(&s, &mut prg(3));
        for party in 0..PARTIES {
            assert_ne!(sharing.share(party), &s[..]);
        }
    }

    #[test]
    fn any_two_shares_leave_the_secret_undetermined() {
        // The real statement: fix any two shares and the third still ranges over
        // everything, so every secret remains possible. Demonstrated by taking
        // one sharing, keeping two shares, and constructing the third share that
        // maps them to an arbitrary different secret.
        let s = secret(64);
        let sharing = Sharing::split(&s, &mut prg(4));
        let other: Vec<bool> = s.iter().map(|b| !b).collect();
        let forced: Vec<bool> = (0..64)
            .map(|i| other[i] ^ sharing.share(0)[i] ^ sharing.share(1)[i])
            .collect();
        let alternative =
            Sharing::from_shares([sharing.share(0).to_vec(), sharing.share(1).to_vec(), forced]);
        assert_eq!(alternative.reconstruct(), other);
        assert_eq!(alternative.share(0), sharing.share(0));
        assert_eq!(alternative.share(1), sharing.share(1));
    }

    #[test]
    fn splitting_is_deterministic_in_the_prg() {
        let s = secret(128);
        assert_eq!(
            Sharing::split(&s, &mut prg(5)),
            Sharing::split(&s, &mut prg(5))
        );
    }

    #[test]
    fn different_prg_streams_give_different_shares() {
        let s = secret(128);
        let a = Sharing::split(&s, &mut prg(6));
        let b = Sharing::split(&s, &mut prg(7));
        assert_ne!(a, b);
        assert_eq!(a.reconstruct(), b.reconstruct());
    }

    #[test]
    fn consecutive_splits_from_one_prg_are_independent() {
        // The prover splits once per repetition from a single stream. Two
        // consecutive splits of the same secret must not coincide.
        let s = secret(128);
        let mut p = prg(8);
        let first = Sharing::split(&s, &mut p);
        let second = Sharing::split(&s, &mut p);
        assert_ne!(first, second);
        assert_eq!(first.reconstruct(), s);
        assert_eq!(second.reconstruct(), s);
    }

    #[test]
    fn party_index_wraps() {
        // The AND rule addresses party i + 1, so indices are used modulo three
        // throughout. Wrapping here keeps that from being the caller's problem.
        let sharing = Sharing::split(&secret(32), &mut prg(9));
        assert_eq!(sharing.share(3), sharing.share(0));
        assert_eq!(sharing.share(4), sharing.share(1));
    }

    #[test]
    fn reconstruct_is_order_independent() {
        let sharing = Sharing::split(&secret(64), &mut prg(10));
        let [a, b, c] = sharing.shares();
        assert_eq!(reconstruct(a, b, c), reconstruct(c, a, b));
        assert_eq!(reconstruct(a, b, c), reconstruct(b, c, a));
    }

    #[test]
    #[should_panic(expected = "same length")]
    fn mismatched_lengths_are_refused() {
        reconstruct(&[true, false], &[true], &[false, true]);
    }
}
