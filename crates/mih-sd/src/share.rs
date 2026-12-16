//! Additive sharing over the two fields.
//!
//! The same shape as every phase before this one: `N` shares that add to the
//! secret, `N - 1` of them derived from seeds and the last carrying whatever
//! correction makes the sum come out right. Phase 3 called that correction
//! `aux` and it's the same idea here, for the same reason: a share that is
//! a function of a seed costs a seed to transmit, and a share that is not costs
//! a share.
//!
//! What differs is the field. Phases 1 to 5 shared bits, where addition is XOR
//! and a share is one bit. Here a share is a GF(256) element or a GF(2^32)
//! one, and "sums to the secret" is addition in that field. The structure is
//! unchanged, which is the point: the sharing was never the interesting part of
//! MPC-in-the-Head, and swapping GF(2) for GF(256) does not make it one.
//!
//! # What gets shared
//!
//! The witness polynomials `Q` and `P`, coefficient by coefficient, and the
//! free part `x_A` of the witness. `S` is *not* shared: it is a linear function
//! of `x_A` and the public syndrome, so each party computes its own share of
//! `S` from its share of `x_A`, and sharing it separately would be sending
//! something the parties can derive. Phase 1 made the same distinction between
//! what travels and what is recomputed.
//!
//! The Beaver triple the multiplication check consumes is shared too, over the
//! extension field, and [`crate::mpc`] is where that is used.

use mih_core::Prg;

use crate::field::{Gf256, Gf256Ext};
use crate::poly::Field;

/// An additive sharing of a vector of field elements.
///
/// `shares[party][index]`, with the sum over parties at each index equal to the
/// secret at that index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sharing<F> {
    shares: Vec<Vec<F>>,
}

impl<F: Field> Sharing<F> {
    /// Split a secret into `parties` additive shares.
    ///
    /// The first `parties - 1` shares are drawn from `prg` and the last is the
    /// correction. Which share carries the correction matters: it is the one
    /// that cannot be re-derived from a seed, so a protocol that opens all but
    /// one party pays an extra share exactly when the unopened party is not
    /// the last. Phase 3 measured that cost; here it is the same arithmetic.
    pub fn split(
        secret: &[F],
        parties: usize,
        prg: &mut Prg,
        draw: impl Fn(&mut Prg) -> F,
    ) -> Self {
        assert!(parties >= 2, "sharing needs at least two parties");

        let mut shares = vec![Vec::with_capacity(secret.len()); parties];
        for &value in secret {
            let mut sum = F::ZERO;
            for share in shares.iter_mut().take(parties - 1) {
                let random = draw(prg);
                share.push(random);
                sum = sum + random;
            }
            shares[parties - 1].push(value - sum);
        }
        Sharing { shares }
    }

    /// Wrap existing shares.
    pub fn from_shares(shares: Vec<Vec<F>>) -> Self {
        assert!(shares.len() >= 2, "sharing needs at least two parties");
        let width = shares[0].len();
        assert!(
            shares.iter().all(|s| s.len() == width),
            "every party holds the same number of elements"
        );
        Sharing { shares }
    }

    pub fn parties(&self) -> usize {
        self.shares.len()
    }

    pub fn width(&self) -> usize {
        self.shares[0].len()
    }

    pub fn share(&self, party: usize) -> &[F] {
        &self.shares[party]
    }

    /// Add up the shares.
    pub fn reconstruct(&self) -> Vec<F> {
        (0..self.width())
            .map(|i| {
                self.shares
                    .iter()
                    .fold(F::ZERO, |sum, share| sum + share[i])
            })
            .collect()
    }

    /// Add up the shares of every party but one.
    ///
    /// What a verifier holding an opening can compute. The protocol's security
    /// rests on this telling it nothing: the missing share is uniform, so the
    /// sum of the rest is uniform too.
    pub fn reconstruct_without(&self, hidden: usize) -> Vec<F> {
        (0..self.width())
            .map(|i| {
                self.shares
                    .iter()
                    .enumerate()
                    .filter(|(party, _)| *party != hidden)
                    .fold(F::ZERO, |sum, (_, share)| sum + share[i])
            })
            .collect()
    }
}

/// Draw a uniform GF(256) element.
pub fn draw_base(prg: &mut Prg) -> Gf256 {
    let mut byte = [0u8; 1];
    prg.fill_bytes(&mut byte);
    Gf256(byte[0])
}

/// Draw a uniform GF(2^32) element.
pub fn draw_ext(prg: &mut Prg) -> Gf256Ext {
    let mut bytes = [0u8; 4];
    prg.fill_bytes(&mut bytes);
    Gf256Ext::from_bytes(bytes)
}

/// Split a base-field secret.
pub fn split_base(secret: &[Gf256], parties: usize, prg: &mut Prg) -> Sharing<Gf256> {
    Sharing::split(secret, parties, prg, draw_base)
}

/// Split an extension-field secret.
pub fn split_ext(secret: &[Gf256Ext], parties: usize, prg: &mut Prg) -> Sharing<Gf256Ext> {
    Sharing::split(secret, parties, prg, draw_ext)
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_core::SEED_LEN;

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn secret_base(len: usize) -> Vec<Gf256> {
        (0..len)
            .map(|i| Gf256((i as u8).wrapping_mul(37) ^ 0x5a))
            .collect()
    }

    #[test]
    fn shares_reconstruct_the_secret_at_every_party_count() {
        let secret = secret_base(16);
        for parties in [2usize, 3, 8, 32, 256] {
            let sharing = split_base(&secret, parties, &mut prg(0x11));
            assert_eq!(sharing.parties(), parties);
            assert_eq!(sharing.width(), secret.len());
            assert_eq!(sharing.reconstruct(), secret, "{parties} parties");
        }
    }

    #[test]
    fn extension_shares_reconstruct_too() {
        let secret: Vec<Gf256Ext> = (0..8u8)
            .map(|i| Gf256Ext::new(Gf256(i), Gf256(i ^ 0x33), Gf256(7), Gf256(i | 1)))
            .collect();
        for parties in [2usize, 5, 64] {
            let sharing = split_ext(&secret, parties, &mut prg(0x22));
            assert_eq!(sharing.reconstruct(), secret, "{parties} parties");
        }
    }

    #[test]
    fn every_share_but_the_last_is_a_function_of_the_prg_alone() {
        // The property that makes a share cost a seed rather than a share. Two
        // secrets split from the same PRG state differ only in the last party,
        // because the first `N - 1` shares never looked at the secret.
        let parties = 6;
        let a = split_base(&secret_base(10), parties, &mut prg(0x33));
        let b = split_base(&vec![Gf256::ZERO; 10], parties, &mut prg(0x33));

        for party in 0..parties - 1 {
            assert_eq!(a.share(party), b.share(party), "party {party}");
        }
        assert_ne!(a.share(parties - 1), b.share(parties - 1));
    }

    #[test]
    fn all_but_one_share_tells_you_nothing() {
        // The hiding property, as far as a test can state it: the sum of any
        // `N - 1` shares is unrelated to the secret, because the missing one
        // absorbs the difference. Two different secrets split with the same
        // randomness give the same partial sum whenever the hidden party is the
        // one carrying the correction.
        let parties = 4;
        let hidden = parties - 1;
        let a = split_base(&secret_base(12), parties, &mut prg(0x44));
        let b = split_base(
            &secret_base(12)
                .iter()
                .map(|v| *v + Gf256(0x11))
                .collect::<Vec<_>>(),
            parties,
            &mut prg(0x44),
        );

        assert_eq!(
            a.reconstruct_without(hidden),
            b.reconstruct_without(hidden),
            "two secrets, one partial view"
        );
        assert_ne!(a.reconstruct(), b.reconstruct());
    }

    #[test]
    fn the_partial_sum_differs_from_the_secret_by_the_hidden_share() {
        let parties = 5;
        let secret = secret_base(7);
        let sharing = split_base(&secret, parties, &mut prg(0x55));

        for hidden in 0..parties {
            let partial = sharing.reconstruct_without(hidden);
            let missing = sharing.share(hidden);
            for i in 0..secret.len() {
                assert_eq!(partial[i] + missing[i], secret[i], "hidden {hidden}, {i}");
            }
        }
    }

    #[test]
    fn sharing_is_linear() {
        // What lets each party compute its own share of `S` from its share of
        // `x_A` without any communication. If this failed, every linear step of
        // the protocol would need a round.
        let parties = 4;
        let a = secret_base(6);
        let b: Vec<Gf256> = secret_base(6).iter().map(|v| *v * Gf256(3)).collect();
        let sa = split_base(&a, parties, &mut prg(0x66));
        let sb = split_base(&b, parties, &mut prg(0x67));

        let summed: Vec<Vec<Gf256>> = (0..parties)
            .map(|p| (0..6).map(|i| sa.share(p)[i] + sb.share(p)[i]).collect())
            .collect();
        let sum = Sharing::from_shares(summed).reconstruct();
        for i in 0..6 {
            assert_eq!(sum[i], a[i] + b[i]);
        }

        // And scaling by a public constant is likewise local.
        let factor = Gf256(0x1f);
        let scaled: Vec<Vec<Gf256>> = (0..parties)
            .map(|p| sa.share(p).iter().map(|v| *v * factor).collect())
            .collect();
        let scaled = Sharing::from_shares(scaled).reconstruct();
        for i in 0..6 {
            assert_eq!(scaled[i], a[i] * factor);
        }
    }

    #[test]
    fn different_randomness_gives_different_shares_of_the_same_secret() {
        let secret = secret_base(8);
        let a = split_base(&secret, 4, &mut prg(0x77));
        let b = split_base(&secret, 4, &mut prg(0x78));
        assert_ne!(a, b);
        assert_eq!(a.reconstruct(), b.reconstruct());
    }

    #[test]
    fn a_single_party_is_not_a_sharing() {
        assert!(
            std::panic::catch_unwind(|| { split_base(&secret_base(2), 1, &mut prg(0x88)) })
                .is_err()
        );
    }

    #[test]
    fn ragged_shares_are_refused() {
        assert!(std::panic::catch_unwind(|| {
            Sharing::from_shares(vec![vec![Gf256::ZERO; 3], vec![Gf256::ZERO; 2]])
        })
        .is_err());
    }
}
