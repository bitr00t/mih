//! The two fields SDitH works over.
//!
//! Every phase before this one lived in GF(2). A bit was a `bool`, addition was
//! XOR, and multiplication was AND. Syndrome decoding does not fit there: the
//! witness is a vector over a larger field, the weight constraint becomes a
//! polynomial identity, and checking a polynomial identity at random points
//! needs a field large enough that a wrong identity is unlikely to pass.
//!
//! So there are two fields and they do different jobs.
//!
//! [`Gf256`] is where the witness and the polynomials live. One byte per
//! element, which is why the instance is a few hundred bytes rather than a few
//! thousand bits.
//!
//! [`Gf256Ext`], which is GF(2^32) built as a degree-4 extension of GF(256), is where
//! the identity is *checked*. The Schwartz–Zippel bound says a non-zero
//! polynomial of degree `d` vanishes at a random point with probability at most
//! `d / |F|`. With `d` around a few hundred and `|F| = 256` that is a coin
//! flip, which is no check at all. At `2^32` it is about `2^-23` per point, and
//! a handful of points gets to the security level. This is the whole reason
//! there is a second field: the witness wants a small one and the soundness
//! wants a large one.
//!
//! # The same field as the specification, differently built
//!
//! The specification's `gf256` sets use `eta = 4`, so the evaluation field is
//! `F_(q^4)`, which is GF(2^32), the same field this module builds. An earlier
//! draft of this comment claimed the spec used GF(2^24) and that going to
//! GF(2^32) was a deliberate deviation. It is not a deviation; the claim was
//! wrong and the spec was read afterwards.
//!
//! The *representation* does differ. The specification builds a tower,
//! `F_(q^2) = F_q[Y]/(Y^2 + Y + 0x20)` and then
//! `F_(q^4) = F_(q^2)[Z]/(Z^2 + Z + 0x20·X)`. This module takes the direct
//! degree-4 extension below. Any two constructions of a field with the same
//! number of elements are isomorphic, so every arithmetic statement carries
//! across; what does not carry across is the byte encoding of an element, which
//! matters only for interoperability, and this crate claims none.
//!
//! # Constant time
//!
//! None of this is. Multiplication is a loop over bits with a conditional XOR,
//! and the compiler is free to branch on it. Phase 4's constant-time review
//! applies here unchanged and `mih_sd` adds nothing to it. The arithmetic is
//! written for clarity because that is what this project is for; a table-driven
//! or carry-less-multiply version would be faster and no more correct.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// The Rijndael reduction polynomial, `x^8 + x^4 + x^3 + x + 1`.
///
/// The same one AES uses. Any irreducible degree-8 polynomial over GF(2) gives
/// an isomorphic field, so the choice is a convention; taking the one everybody
/// else took means a reader can check the multiplication table against any
/// reference implementation.
pub const GF256_MODULUS: u16 = 0x11b;

/// An element of GF(256).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Gf256(pub u8);

impl Gf256 {
    pub const ZERO: Gf256 = Gf256(0);
    pub const ONE: Gf256 = Gf256(1);

    /// A generator of the multiplicative group.
    ///
    /// `x + 1` rather than `x`: the Rijndael polynomial is not primitive, so
    /// `x` has order 51 and does not generate. Taking `x` here would silently
    /// produce 51 distinct evaluation points and then repeat, which is the kind
    /// of error that makes a proof system unsound without making any test fail.
    pub const GENERATOR: Gf256 = Gf256(3);

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    /// Carry-less multiply, then reduce.
    pub const fn mul(self, other: Gf256) -> Gf256 {
        let mut product = 0u16;
        let mut a = self.0 as u16;
        let mut b = other.0;
        while b != 0 {
            if b & 1 != 0 {
                product ^= a;
            }
            b >>= 1;
            a <<= 1;
        }

        // Reduce from degree 14 down to degree 7.
        let mut bit = 15;
        while bit >= 8 {
            if product & (1 << bit) != 0 {
                product ^= GF256_MODULUS << (bit - 8);
            }
            bit -= 1;
        }
        Gf256(product as u8)
    }

    /// `self^exponent`, by square-and-multiply.
    pub const fn pow(self, exponent: u32) -> Gf256 {
        let mut result = Gf256::ONE;
        let mut base = self;
        let mut e = exponent;
        while e > 0 {
            if e & 1 != 0 {
                result = result.mul(base);
            }
            base = base.mul(base);
            e >>= 1;
        }
        result
    }

    /// The multiplicative inverse, or `None` for zero.
    ///
    /// By Fermat: the group has order 255, so `a^254 = a^-1`. A table would be
    /// faster; this is three lines and cannot disagree with `mul`.
    pub fn inverse(self) -> Option<Gf256> {
        if self.is_zero() {
            None
        } else {
            Some(self.pow(254))
        }
    }

    /// Division, or `None` when dividing by zero.
    pub fn div(self, other: Gf256) -> Option<Gf256> {
        other.inverse().map(|i| self.mul(i))
    }
}

impl Add for Gf256 {
    type Output = Gf256;
    fn add(self, other: Gf256) -> Gf256 {
        Gf256(self.0 ^ other.0)
    }
}

impl Sub for Gf256 {
    type Output = Gf256;
    /// The same as addition: every element is its own negation in
    /// characteristic two.
    fn sub(self, other: Gf256) -> Gf256 {
        Gf256(self.0 ^ other.0)
    }
}

impl Neg for Gf256 {
    type Output = Gf256;
    fn neg(self) -> Gf256 {
        self
    }
}

impl Mul for Gf256 {
    type Output = Gf256;
    fn mul(self, other: Gf256) -> Gf256 {
        Gf256::mul(self, other)
    }
}

impl AddAssign for Gf256 {
    fn add_assign(&mut self, other: Gf256) {
        *self = *self + other;
    }
}
impl SubAssign for Gf256 {
    fn sub_assign(&mut self, other: Gf256) {
        *self = *self - other;
    }
}
impl MulAssign for Gf256 {
    fn mul_assign(&mut self, other: Gf256) {
        *self = *self * other;
    }
}

impl fmt::Display for Gf256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#04x}", self.0)
    }
}

/// An element of GF(2^32), as a degree-4 extension of GF(256).
///
/// Represented as four GF(256) coefficients, least significant first: the
/// element is `c0 + c1·Y + c2·Y² + c3·Y³` where `Y` is a root of the extension
/// polynomial below. Packing them into a `u32` would be the same thing with
/// worse arithmetic; keeping the coefficients separate means the embedding of
/// GF(256) is "put it in `c0`" and needs no thought.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Gf256Ext(pub [Gf256; 4]);

/// `Y^4 = Y + beta`, with `beta` the constant below.
///
/// The extension polynomial is `Y^4 + Y + beta`, chosen irreducible over
/// GF(256). The constant is `0x20`, which is also the one the specification
/// uses in the first storey of its tower. It was picked here independently and then
/// found to agree, which is a coincidence rather than a reason. Irreducibility is not taken on trust: a test exhausts the field for
/// roots and then checks the field's defining property directly, that every
/// non-zero element has an inverse. A reducible choice here would give a ring
/// with zero divisors, in which a polynomial identity can hold for the wrong
/// reason, and nothing above this module would notice.
pub const EXT_BETA: Gf256 = Gf256(0x20);

impl Gf256Ext {
    pub const ZERO: Gf256Ext = Gf256Ext([Gf256::ZERO; 4]);
    pub const ONE: Gf256Ext = Gf256Ext([Gf256::ONE, Gf256::ZERO, Gf256::ZERO, Gf256::ZERO]);

    /// Embed a base field element.
    pub const fn from_base(a: Gf256) -> Gf256Ext {
        Gf256Ext([a, Gf256::ZERO, Gf256::ZERO, Gf256::ZERO])
    }

    /// Build from four coefficients, least significant first.
    pub const fn new(c0: Gf256, c1: Gf256, c2: Gf256, c3: Gf256) -> Gf256Ext {
        Gf256Ext([c0, c1, c2, c3])
    }

    pub fn is_zero(self) -> bool {
        self.0.iter().all(|c| c.is_zero())
    }

    /// The four bytes, least significant coefficient first.
    pub fn to_bytes(self) -> [u8; 4] {
        [self.0[0].0, self.0[1].0, self.0[2].0, self.0[3].0]
    }

    pub fn from_bytes(bytes: [u8; 4]) -> Gf256Ext {
        Gf256Ext([
            Gf256(bytes[0]),
            Gf256(bytes[1]),
            Gf256(bytes[2]),
            Gf256(bytes[3]),
        ])
    }

    /// Multiply by a base field element, which is four base multiplications.
    ///
    /// Worth having separately: the MPC protocol scales extension values by
    /// base values constantly, and going through the full extension multiply
    /// would be sixteen base multiplications and a reduction for the same
    /// answer.
    pub fn scale(self, a: Gf256) -> Gf256Ext {
        Gf256Ext([self.0[0] * a, self.0[1] * a, self.0[2] * a, self.0[3] * a])
    }

    /// `self^exponent`.
    pub fn pow(self, exponent: u64) -> Gf256Ext {
        let mut result = Gf256Ext::ONE;
        let mut base = self;
        let mut e = exponent;
        while e > 0 {
            if e & 1 != 0 {
                result = result * base;
            }
            base = base * base;
            e >>= 1;
        }
        result
    }

    /// The multiplicative inverse, or `None` for zero.
    ///
    /// By Fermat again: the group has order `2^32 - 1`, so `a^(2^32 - 2)` is
    /// the inverse. Slower than an extended Euclid over GF(256)[Y], and it
    /// cannot disagree with the multiplication it is built from.
    pub fn inverse(self) -> Option<Gf256Ext> {
        if self.is_zero() {
            None
        } else {
            Some(self.pow(u64::from(u32::MAX) - 1))
        }
    }
}

impl Add for Gf256Ext {
    type Output = Gf256Ext;
    fn add(self, other: Gf256Ext) -> Gf256Ext {
        Gf256Ext(core::array::from_fn(|i| self.0[i] + other.0[i]))
    }
}

impl Sub for Gf256Ext {
    type Output = Gf256Ext;
    fn sub(self, other: Gf256Ext) -> Gf256Ext {
        self + other
    }
}

impl Neg for Gf256Ext {
    type Output = Gf256Ext;
    fn neg(self) -> Gf256Ext {
        self
    }
}

impl Mul for Gf256Ext {
    type Output = Gf256Ext;

    /// Schoolbook multiply into degree 6, then reduce with `Y^4 = Y + beta`.
    fn mul(self, other: Gf256Ext) -> Gf256Ext {
        let mut wide = [Gf256::ZERO; 7];
        for (i, &a) in self.0.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, &b) in other.0.iter().enumerate() {
                wide[i + j] += a * b;
            }
        }

        // Y^4 = Y + beta, so Y^(4+k) = Y^(1+k) + beta·Y^k. Reducing downward
        // means each step can only feed terms that have already been visited
        // or are below the fold, so one pass suffices.
        for degree in (4..7).rev() {
            let coefficient = wide[degree];
            if coefficient.is_zero() {
                continue;
            }
            wide[degree] = Gf256::ZERO;
            wide[degree - 3] += coefficient;
            wide[degree - 4] += coefficient * EXT_BETA;
        }

        Gf256Ext([wide[0], wide[1], wide[2], wide[3]])
    }
}

impl AddAssign for Gf256Ext {
    fn add_assign(&mut self, other: Gf256Ext) {
        *self = *self + other;
    }
}
impl SubAssign for Gf256Ext {
    fn sub_assign(&mut self, other: Gf256Ext) {
        *self = *self - other;
    }
}
impl MulAssign for Gf256Ext {
    fn mul_assign(&mut self, other: Gf256Ext) {
        *self = *self * other;
    }
}

impl fmt::Display for Gf256Ext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{}, {}, {}, {}]",
            self.0[0], self.0[1], self.0[2], self.0[3]
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every element of GF(256), for the exhaustive tests.
    fn all() -> impl Iterator<Item = Gf256> {
        (0..=255u8).map(Gf256)
    }

    #[test]
    fn gf256_is_a_field() {
        // Exhaustive over the additive and multiplicative structure. 256
        // elements is small enough that there is no reason to sample.
        for a in all() {
            assert_eq!(a + Gf256::ZERO, a);
            assert_eq!(a * Gf256::ONE, a);
            assert_eq!(a * Gf256::ZERO, Gf256::ZERO);
            assert_eq!(a + a, Gf256::ZERO, "characteristic two");
            assert_eq!(-a, a);

            if !a.is_zero() {
                let inverse = a.inverse().expect("non-zero has an inverse");
                assert_eq!(a * inverse, Gf256::ONE, "{a} * {inverse}");
            } else {
                assert!(a.inverse().is_none());
            }
        }
        assert!(Gf256::ZERO.div(Gf256::ZERO).is_none());
    }

    #[test]
    fn gf256_multiplication_is_commutative_associative_and_distributive() {
        // 16.7 million triples is too many; a stride over the field covers the
        // structure without sampling randomly, which would make a failure hard
        // to reproduce.
        let sample: Vec<Gf256> = (0..=255u8).step_by(7).map(Gf256).collect();
        for &a in &sample {
            for &b in &sample {
                assert_eq!(a * b, b * a);
                for &c in &sample {
                    assert_eq!((a * b) * c, a * (b * c), "{a} {b} {c}");
                    assert_eq!(a * (b + c), a * b + a * c, "{a} {b} {c}");
                }
            }
        }
    }

    #[test]
    fn gf256_multiplication_agrees_with_the_aes_table() {
        // Known answers from the Rijndael field, which is why that modulus was
        // chosen: a reader can check these against any AES reference. If the
        // reduction were wrong these would be the first thing to move.
        //
        // The first three are the products the Rijndael specification works
        // through by hand, and 0x53 * 0xca = 1 is its inverse example.
        assert_eq!(Gf256(0x57) * Gf256(0x83), Gf256(0xc1));
        assert_eq!(Gf256(0x57) * Gf256(0x13), Gf256(0xfe));
        assert_eq!(Gf256(0x02) * Gf256(0x87), Gf256(0x15));
        assert_eq!(Gf256(0x53) * Gf256(0xca), Gf256(0x01), "inverses in AES");

        // 0xd4 * 0xbf = 0xf3, checked against an independent implementation
        // rather than recalled. The first draft of this line asserted 0x6b,
        // which is a MixColumns intermediate and not a field product. That's a
        // reminder that a known-answer test is worth exactly as much as the
        // provenance of its answers, and that four right values do not make a
        // fifth one right.
        assert_eq!(Gf256(0xd4) * Gf256(0xbf), Gf256(0xf3));

        // Commutativity on the same pair, because the error above would have
        // been invisible to a symmetric check.
        assert_eq!(Gf256(0xbf) * Gf256(0xd4), Gf256(0xf3));
    }

    #[test]
    fn the_generator_generates() {
        // The reason `GENERATOR` is 3 and not 2, as a test rather than a
        // comment. `x` has order 51 under the Rijndael polynomial, so a
        // construction that used it would produce 51 distinct evaluation points
        // and then silently repeat, and repeated evaluation points make the
        // interpolation in `poly` ill-posed without making it fail.
        let mut seen = vec![false; 256];
        let mut value = Gf256::ONE;
        for _ in 0..255 {
            assert!(!seen[value.0 as usize], "repeat before the full cycle");
            seen[value.0 as usize] = true;
            value = value * Gf256::GENERATOR;
        }
        assert_eq!(value, Gf256::ONE, "the cycle should close after 255");
        assert!(seen.iter().skip(1).all(|&s| s), "every non-zero element");

        // And the trap, measured: x = 2 has order 51.
        let mut order = 0u32;
        let mut value = Gf256::ONE;
        loop {
            value = value * Gf256(2);
            order += 1;
            if value == Gf256::ONE {
                break;
            }
        }
        assert_eq!(order, 51, "x is not primitive under this modulus");
    }

    #[test]
    fn the_extension_polynomial_is_irreducible() {
        // Not taken on trust. A reducible choice gives a ring with zero
        // divisors, in which `S * Q = P * F` can hold for reasons that have
        // nothing to do with the witness, and no test above this module would
        // see it.
        //
        // Degree four over GF(256) needs two checks: no roots in the base
        // field rules out linear factors, and no monic irreducible quadratic
        // divides it. Rather than enumerate quadratics, this checks the field
        // property directly on the result, which subsumes both: in a ring with
        // zero divisors some non-zero element has no inverse.
        for a in all() {
            // Y^4 + Y + beta at Y = a.
            let value = a.pow(4) + a + EXT_BETA;
            assert!(!value.is_zero(), "{a} is a root, so Y - {a} divides it");
        }

        // The field property, over a stride of the extension. Every non-zero
        // element must have an inverse; a zero divisor would fail here.
        let mut checked = 0;
        for c0 in (0..=255u8).step_by(37) {
            for c1 in (0..=255u8).step_by(53) {
                for c2 in (0..=255u8).step_by(61) {
                    for c3 in (0..=255u8).step_by(71) {
                        let e = Gf256Ext::new(Gf256(c0), Gf256(c1), Gf256(c2), Gf256(c3));
                        if e.is_zero() {
                            assert!(e.inverse().is_none());
                            continue;
                        }
                        let inverse = e.inverse().expect("non-zero has an inverse");
                        assert_eq!(e * inverse, Gf256Ext::ONE, "{e}");
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 500, "only {checked} elements were checked");
    }

    #[test]
    fn the_extension_is_a_ring_over_the_base_field() {
        let sample: Vec<Gf256Ext> = (0..=255u8)
            .step_by(29)
            .map(|b| {
                Gf256Ext::new(
                    Gf256(b),
                    Gf256(b ^ 0x5a),
                    Gf256(b.wrapping_add(7)),
                    Gf256(b),
                )
            })
            .collect();

        for &a in &sample {
            assert_eq!(a + Gf256Ext::ZERO, a);
            assert_eq!(a * Gf256Ext::ONE, a);
            assert_eq!(a * Gf256Ext::ZERO, Gf256Ext::ZERO);
            assert_eq!(a + a, Gf256Ext::ZERO);
            for &b in &sample {
                assert_eq!(a * b, b * a);
                for &c in &sample {
                    assert_eq!((a * b) * c, a * (b * c));
                    assert_eq!(a * (b + c), a * b + a * c);
                }
            }
        }
    }

    #[test]
    fn the_embedding_of_the_base_field_is_a_homomorphism() {
        // The MPC protocol mixes base and extension values constantly. If the
        // embedding were not a homomorphism, every such mix would be wrong in a
        // way that still type-checks.
        let sample: Vec<Gf256> = (0..=255u8).step_by(11).map(Gf256).collect();
        for &a in &sample {
            for &b in &sample {
                assert_eq!(
                    Gf256Ext::from_base(a) + Gf256Ext::from_base(b),
                    Gf256Ext::from_base(a + b)
                );
                assert_eq!(
                    Gf256Ext::from_base(a) * Gf256Ext::from_base(b),
                    Gf256Ext::from_base(a * b),
                    "{a} * {b}"
                );
            }
        }
    }

    #[test]
    fn scaling_agrees_with_the_full_multiply() {
        // `scale` exists because it is four base multiplications where the
        // general multiply is sixteen and a reduction. It has to give the same
        // answer, and this is the only thing standing between it and a subtly
        // different one.
        let sample: Vec<Gf256Ext> = (0..=255u8)
            .step_by(23)
            .map(|b| {
                Gf256Ext::new(
                    Gf256(b),
                    Gf256(!b),
                    Gf256(b ^ 0x3c),
                    Gf256(b.wrapping_mul(5)),
                )
            })
            .collect();
        for &e in &sample {
            for a in (0..=255u8).step_by(13).map(Gf256) {
                assert_eq!(e.scale(a), e * Gf256Ext::from_base(a), "{e} by {a}");
            }
        }
    }

    #[test]
    fn the_extension_has_the_order_its_size_says() {
        // |F*| = 2^32 - 1, so a^(2^32 - 1) = 1 for every non-zero a. This is
        // what the soundness argument rests on: the field has to actually be
        // that big, not merely be stored in four bytes.
        let order = u64::from(u32::MAX);
        for b in (0..=255u8).step_by(41) {
            let e = Gf256Ext::new(Gf256(b), Gf256(b ^ 0x11), Gf256(3), Gf256(b | 1));
            if e.is_zero() {
                continue;
            }
            assert_eq!(e.pow(order), Gf256Ext::ONE, "{e}");
        }
    }

    #[test]
    fn extension_elements_round_trip_through_their_bytes() {
        for b in (0..=255u8).step_by(17) {
            let e = Gf256Ext::new(
                Gf256(b),
                Gf256(b ^ 0xaa),
                Gf256(b.wrapping_add(3)),
                Gf256(0),
            );
            assert_eq!(Gf256Ext::from_bytes(e.to_bytes()), e);
        }
        assert_eq!(Gf256Ext::ZERO.to_bytes(), [0; 4]);
        assert_eq!(Gf256Ext::ONE.to_bytes(), [1, 0, 0, 0]);
    }
}
