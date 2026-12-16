//! The witness as `S`, `Q` and `P`, and the identity they satisfy.
//!
//! This is the reduction the whole construction turns on. The statement coming
//! in is "`x` has at most `w` non-zero entries", which is not an algebraic
//! condition and has no obvious proof. The statement going out is
//!
//! ```text
//! S · Q = P · F
//! ```
//!
//! which is one identity between polynomials and can be checked by evaluating
//! both sides at a few random points.
//!
//! # Why it is the same statement
//!
//! Fix `m` distinct evaluation points `γ_1 .. γ_m` and let
//!
//! - `S` interpolate the witness: `S(γ_i) = x_i`,
//! - `F = prod (X - γ_i)`, so `F` vanishes at every point and, being of degree
//!   exactly `m`, nowhere else,
//! - `Q` be monic of degree `w`.
//!
//! Suppose `S·Q = P·F` for some `P`. Evaluate at `γ_i`: the right side is zero
//! because `F(γ_i) = 0`, so `S(γ_i)·Q(γ_i) = 0`, so `x_i = 0` or `Q(γ_i) = 0`.
//! A non-zero polynomial of degree `w` has at most `w` roots, so at most `w` of
//! the points can have `Q(γ_i) = 0`, and every other point must have `x_i = 0`.
//! The weight is at most `w`.
//!
//! The converse is what the prover uses. If `wt(x) <= w`, take `Q` to be the
//! product of `(X - γ_i)` over the non-zero positions, padded with arbitrary
//! further roots up to degree `w`. Then every `γ_i` kills one side or the
//! other, so all `m` distinct linear factors of `F` divide `S·Q`, so `F`
//! divides it and `P = S·Q/F` exists.
//!
//! That `F` divides `S·Q` *exactly when* the weight bound holds is why
//! [`crate::poly::Poly::divide`] returns its remainder rather than discarding
//! it. A non-zero remainder here is not a rounding detail, it is the witness
//! failing the statement.
//!
//! # Degrees, which are part of the statement
//!
//! `deg S <= m - 1`, `deg Q = w`, `deg F = m`, and therefore `deg P <= w - 1`.
//! The bound on `Q` is the load-bearing one: a prover allowed to send a `Q` of
//! degree `m` could take `Q = F` and `P = S`, and the identity would hold for
//! any witness at all. So the degree of `Q` is checked, not assumed, and the
//! check lives in the proof's shape rather than in the prover's good manners.
//!
//! # Splits
//!
//! With `d > 1` the construction runs independently per block: each block has
//! its own `m/d` evaluation points, its own `S`, `Q`, `P`, and its own weight
//! bound `w/d`. `F` is the same polynomial for every block, because every block
//! uses the same points. Category 1 has `d = 1`, so the loop below runs once
//! there; the test parameters turn it on.

use crate::field::Gf256;
use crate::instance::SdParams;
use crate::poly::Poly;

/// The three witness polynomials for one block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// Interpolates the block's witness entries.
    pub s: Poly<Gf256>,
    /// Monic of degree `w/d`, vanishing on the non-zero positions.
    pub q: Poly<Gf256>,
    /// The quotient `S·Q/F`, of degree below `w/d`.
    pub p: Poly<Gf256>,
}

/// The witness, encoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Encoded {
    params: SdParams,
    blocks: Vec<Block>,
}

impl Encoded {
    pub fn params(&self) -> SdParams {
        self.params
    }

    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }
}

/// What can go wrong encoding a witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// The witness is not `m` entries long.
    WrongLength { expected: usize, got: usize },
    /// A block has more non-zero entries than the bound allows.
    ///
    /// Carries the block and its weight, because when this fires during
    /// development the useful question is always which block and by how much.
    TooHeavy {
        block: usize,
        weight: usize,
        bound: usize,
    },
}

impl core::fmt::Display for EncodeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            EncodeError::WrongLength { expected, got } => {
                write!(f, "witness has {got} entries, expected {expected}")
            }
            EncodeError::TooHeavy {
                block,
                weight,
                bound,
            } => write!(f, "block {block} has weight {weight}, bound is {bound}"),
        }
    }
}

impl std::error::Error for EncodeError {}

/// The evaluation points for one block: the first `count` field elements, in
/// order.
///
/// Any `count` distinct elements would do, and the construction does not care
/// which. Index order is taken because it's obviously distinct (a reader can
/// see that without checking anything) where a sequence of powers of the
/// generator would be distinct for a reason that lives in another module. The
/// cost is that `γ_1 = 0`, which is a perfectly good evaluation point and
/// surprises people.
///
/// Panics above 256 points, which is the whole field.
pub fn evaluation_points(count: usize) -> Vec<Gf256> {
    assert!(count <= 256, "GF(256) has only 256 elements");
    (0..count).map(|i| Gf256(i as u8)).collect()
}

/// `F`, the polynomial vanishing on a block's evaluation points.
///
/// Public, identical for every block, and identical for every instance with
/// the same parameters, so a verifier computes it once.
pub fn vanishing(params: SdParams) -> Poly<Gf256> {
    Poly::vanishing(&evaluation_points(params.split_len()))
}

/// Encode a full witness.
///
/// `padding` supplies the extra roots for `Q` when a block is lighter than its
/// bound. The real witness from [`crate::instance::generate`] has weight
/// exactly `w`, so this is never used there; it exists because the statement is
/// `wt(x) <= w` and an encoder that could only handle equality would be
/// encoding a different statement.
pub fn encode(
    params: SdParams,
    witness: &[Gf256],
    padding: &[Gf256],
) -> Result<Encoded, EncodeError> {
    params.validate();
    if witness.len() != params.m {
        return Err(EncodeError::WrongLength {
            expected: params.m,
            got: witness.len(),
        });
    }

    let split_len = params.split_len();
    let bound = params.weight_per_split();
    let points = evaluation_points(split_len);
    let f = Poly::vanishing(&points);

    let mut blocks = Vec::with_capacity(params.d);
    let mut padding_used = 0usize;

    for block in 0..params.d {
        let values = &witness[block * split_len..(block + 1) * split_len];

        let roots: Vec<Gf256> = points
            .iter()
            .zip(values)
            .filter(|(_, v)| !v.is_zero())
            .map(|(&point, _)| point)
            .collect();
        if roots.len() > bound {
            return Err(EncodeError::TooHeavy {
                block,
                weight: roots.len(),
                bound,
            });
        }

        // Pad to degree exactly `bound`. The extra roots are arbitrary and
        // public-looking, but they are *not* public: they are part of what the
        // prover commits to, and choosing them from the witness's zero
        // positions would leak which positions those are. The caller supplies
        // them from the same randomness the rest of the proof uses.
        let mut q_roots = roots;
        while q_roots.len() < bound {
            let pad = padding
                .get(padding_used)
                .copied()
                .unwrap_or_else(|| points[q_roots.len() % split_len]);
            padding_used += 1;
            q_roots.push(pad);
        }

        let s = Poly::interpolate(&points, values).expect("the points are distinct");
        let q = Poly::vanishing(&q_roots);
        let p = s
            .mul(&q)
            .divide_exact(&f)
            .expect("F divides S*Q whenever the weight bound holds");

        blocks.push(Block { s, q, p });
    }

    Ok(Encoded { params, blocks })
}

/// Check the identity directly, for tests and for the prover checking itself.
///
/// Not what the protocol does. The protocol checks it at a few random points
/// in an extension field, because that is what can be done in shares. This
/// multiplies the polynomials out, which is the thing the protocol is an
/// efficient approximation of.
pub fn identity_holds(params: SdParams, encoded: &Encoded) -> bool {
    let f = vanishing(params);
    encoded
        .blocks()
        .iter()
        .all(|b| b.s.mul(&b.q) == b.p.mul(&f))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::{generate, weight, Instance, SDITH_L1_GF256, TEST_PLAIN, TEST_SPLIT};
    use mih_core::{Prg, SEED_LEN};

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn real_witness(params: SdParams, seed: u8) -> Vec<Gf256> {
        let (secret, public) = generate(params, &mut prg(seed));
        Instance::new(public).complete(secret.free())
    }

    #[test]
    fn a_real_witness_encodes_and_satisfies_the_identity() {
        for params in [TEST_PLAIN, TEST_SPLIT, SDITH_L1_GF256] {
            let witness = real_witness(params, 0x11);
            let encoded = encode(params, &witness, &[]).expect("a valid witness encodes");
            assert!(
                identity_holds(params, &encoded),
                "S*Q = P*F should hold for {params:?}"
            );
            assert_eq!(encoded.blocks().len(), params.d);
        }
    }

    #[test]
    fn the_degrees_are_the_ones_the_statement_names() {
        // `deg Q = w/d` is the load-bearing one: a prover allowed a larger `Q`
        // could take `Q = F` and `P = S` and the identity would hold for any
        // witness at all. The others bound the proof's size.
        let params = SDITH_L1_GF256;
        let witness = real_witness(params, 0x22);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let block = &encoded.blocks()[0];

        assert_eq!(block.q.degree(), Some(params.weight_per_split()));
        assert!(block.s.degree().expect("non-zero") < params.split_len());
        assert!(block.p.degree().expect("non-zero") < params.weight_per_split());
        assert_eq!(vanishing(params).degree(), Some(params.split_len()));
    }

    #[test]
    fn q_is_monic_and_vanishes_exactly_where_the_witness_does_not() {
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x33);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let q = &encoded.blocks()[0].q;
        let points = evaluation_points(params.split_len());

        assert_eq!(*q.coefficients().last().expect("non-zero"), Gf256::ONE);
        for (&point, &value) in points.iter().zip(&witness) {
            if !value.is_zero() {
                assert!(q.evaluate(point).is_zero(), "Q must vanish at {point}");
            }
        }
        // Exactly `w` roots among the points, since the witness has weight
        // exactly `w` and no padding was needed.
        let roots = points.iter().filter(|&&p| q.evaluate(p).is_zero()).count();
        assert_eq!(roots, params.w);
    }

    #[test]
    fn s_interpolates_the_witness() {
        let params = TEST_SPLIT;
        let witness = real_witness(params, 0x44);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let points = evaluation_points(params.split_len());

        for (block_index, block) in encoded.blocks().iter().enumerate() {
            let values = &witness[block_index * params.split_len()..][..params.split_len()];
            for (&point, &value) in points.iter().zip(values) {
                assert_eq!(block.s.evaluate(point), value, "block {block_index}");
            }
        }
    }

    #[test]
    fn a_witness_over_the_weight_bound_is_refused() {
        // The direction that matters. The encoder cannot produce `P` for a
        // heavy witness, meaning `F` doesn't divide `S·Q`, and it says so rather
        // than producing something that looks like a proof.
        let params = TEST_PLAIN;
        let mut witness = real_witness(params, 0x55);
        // Fill every entry, which is as heavy as it gets.
        for (i, value) in witness.iter_mut().enumerate() {
            *value = Gf256((i as u8) | 1);
        }
        assert_eq!(weight(&witness), params.m);

        let error = encode(params, &witness, &[]).expect_err("a heavy witness must not encode");
        assert_eq!(
            error,
            EncodeError::TooHeavy {
                block: 0,
                weight: params.m,
                bound: params.w,
            }
        );
    }

    #[test]
    fn one_entry_over_the_bound_is_already_too_many() {
        // Not a dramatic failure: exactly one position beyond the bound. If
        // the encoder rounded anywhere, this is where it would show.
        let params = TEST_PLAIN;
        let points = evaluation_points(params.split_len());
        let mut witness = vec![Gf256::ZERO; params.m];
        for point in points.iter().take(params.w + 1) {
            witness[point.0 as usize] = Gf256(0x7f);
        }

        assert!(matches!(
            encode(params, &witness, &[]),
            Err(EncodeError::TooHeavy { weight, .. }) if weight == params.w + 1
        ));

        // And exactly at the bound it encodes.
        witness[points[params.w].0 as usize] = Gf256::ZERO;
        let encoded = encode(params, &witness, &[]).expect("at the bound");
        assert!(identity_holds(params, &encoded));
    }

    #[test]
    fn a_light_witness_encodes_with_padding() {
        // The statement is `wt(x) <= w`, not `= w`. The real generator produces
        // exactly `w`, so the protocol never takes this path, which is
        // precisely why it needs a test, since nothing else would exercise it.
        let params = TEST_PLAIN;
        let points = evaluation_points(params.split_len());
        let mut witness = vec![Gf256::ZERO; params.m];
        for point in points.iter().take(2) {
            witness[point.0 as usize] = Gf256(0x33);
        }
        assert_eq!(weight(&witness), 2);

        let padding: Vec<Gf256> = (100..110u8).map(Gf256).collect();
        let encoded = encode(params, &witness, &padding).expect("a light witness encodes");
        assert!(identity_holds(params, &encoded));
        assert_eq!(
            encoded.blocks()[0].q.degree(),
            Some(params.w),
            "Q is padded to full degree regardless"
        );
    }

    #[test]
    fn the_identity_fails_for_a_q_that_misses_a_position() {
        // The soundness direction, checked by hand rather than through the
        // protocol: a `Q` that does not vanish where the witness is non-zero
        // leaves a remainder, so no `P` exists.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x66);
        let points = evaluation_points(params.split_len());
        let f = Poly::vanishing(&points);
        let s = Poly::interpolate(&points, &witness[..params.split_len()]).expect("distinct");

        let mut roots: Vec<Gf256> = points
            .iter()
            .zip(&witness)
            .filter(|(_, v)| !v.is_zero())
            .map(|(&p, _)| p)
            .collect();
        // Swap one real root for a position the witness is zero at.
        let decoy = *points
            .iter()
            .zip(&witness)
            .find(|(_, v)| v.is_zero())
            .expect("some position is zero")
            .0;
        roots[0] = decoy;

        let bad_q = Poly::vanishing(&roots);
        assert_eq!(bad_q.degree(), Some(params.w), "same degree as a good Q");
        assert!(
            s.mul(&bad_q).divide_exact(&f).is_none(),
            "a Q that misses a non-zero position must leave a remainder"
        );
    }

    #[test]
    fn a_wrong_length_witness_is_refused() {
        assert_eq!(
            encode(TEST_PLAIN, &[Gf256::ZERO; 3], &[]),
            Err(EncodeError::WrongLength {
                expected: TEST_PLAIN.m,
                got: 3,
            })
        );
    }

    #[test]
    fn the_blocks_of_a_split_witness_are_independent() {
        // With `d > 1` each block gets its own `S`, `Q` and `P` over the same
        // points. A block whose entries are all zero must still produce a
        // well-formed encoding rather than a degenerate one that happens to
        // satisfy the identity for the wrong reason.
        let params = TEST_SPLIT;
        let points = evaluation_points(params.split_len());
        let mut witness = vec![Gf256::ZERO; params.m];
        // All of the weight in the first block, none in the second.
        for point in points.iter().take(params.weight_per_split()) {
            witness[point.0 as usize] = Gf256(0x5a);
        }

        let padding: Vec<Gf256> = (200..220u8).map(Gf256).collect();
        let encoded = encode(params, &witness, &padding).expect("encodes");
        assert!(identity_holds(params, &encoded));

        let empty = &encoded.blocks()[1];
        assert!(empty.s.is_zero(), "an all-zero block interpolates to zero");
        assert!(empty.p.is_zero(), "and its quotient is zero");
        assert_eq!(
            empty.q.degree(),
            Some(params.weight_per_split()),
            "but Q still has full degree, which is what the shape check sees"
        );
    }

    #[test]
    fn encoding_is_a_function_of_the_witness_and_the_padding() {
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x77);
        let a = encode(params, &witness, &[]).expect("valid");
        let b = encode(params, &witness, &[]).expect("valid");
        assert_eq!(a, b);

        let other = real_witness(params, 0x78);
        assert_ne!(encode(params, &other, &[]).expect("valid"), a);
    }
}
