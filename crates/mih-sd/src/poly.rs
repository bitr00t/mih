//! Polynomials over the two fields, and the four operations the construction
//! needs from them.
//!
//! The witness becomes `S`, the interpolation of the error vector. The public
//! side becomes `F`, the polynomial vanishing on every evaluation point. The
//! weight bound becomes `Q`, whose roots are the non-zero positions. And `P` is
//! the quotient `S·Q/F`, which exists exactly when the weight bound holds.
//!
//! So this module needs: interpolation, a vanishing polynomial, exact
//! division, and evaluation. Multiplication comes along for the ride.
//!
//! # Evaluating a base polynomial at an extension point
//!
//! The one operation that is not standard. `S`, `Q`, `P` and `F` all have
//! GF(256) coefficients, because that is where the witness lives. The identity
//! is checked at points drawn from GF(2^32), because that is where a random
//! point is unlikely to be a root of a non-zero polynomial. So the protocol
//! constantly evaluates a base-field polynomial at an extension-field point,
//! and [`Poly::evaluate_ext`] is that: Horner with the accumulator in the
//! extension and the coefficients scaled in from the base.
//!
//! Doing it by embedding every coefficient and running the general multiply
//! would give the same answer for four times the work, and the test that says
//! so is the only thing keeping the two from drifting.
//!
//! # Schoolbook everywhere
//!
//! Multiplication is `O(n²)` and interpolation is `O(n²)`. At the sizes this
//! construction uses (polynomials of degree a few hundred) that's tens of
//! thousands of field operations, which is nothing. Karatsuba or an FFT over a
//! field with the right roots of unity would be faster and would make every
//! function here harder to check by reading. This project has consistently
//! chosen the version that can be read; `mih_sym`'s GF(2) matrices made the
//! same call.

use core::ops::{Add, Mul, Sub};

use crate::field::{Gf256, Gf256Ext};

/// What both fields have in common, so the polynomial code is written once.
pub trait Field:
    Copy + PartialEq + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self>
{
    const ZERO: Self;
    const ONE: Self;
    fn is_zero(self) -> bool;
    fn inverse(self) -> Option<Self>;
}

impl Field for Gf256 {
    const ZERO: Gf256 = Gf256::ZERO;
    const ONE: Gf256 = Gf256::ONE;
    fn is_zero(self) -> bool {
        Gf256::is_zero(self)
    }
    fn inverse(self) -> Option<Gf256> {
        Gf256::inverse(self)
    }
}

impl Field for Gf256Ext {
    const ZERO: Gf256Ext = Gf256Ext::ZERO;
    const ONE: Gf256Ext = Gf256Ext::ONE;
    fn is_zero(self) -> bool {
        Gf256Ext::is_zero(self)
    }
    fn inverse(self) -> Option<Gf256Ext> {
        Gf256Ext::inverse(self)
    }
}

/// A polynomial, coefficients least significant first.
///
/// Always normalised: no trailing zero coefficient, and the zero polynomial is
/// the empty vector. Keeping that invariant in one place means `degree` is
/// `len() - 1` everywhere and never needs a special case for a leading zero
/// that happened to cancel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poly<F> {
    coefficients: Vec<F>,
}

impl<F: Field> Poly<F> {
    /// The zero polynomial.
    pub fn zero() -> Self {
        Poly {
            coefficients: Vec::new(),
        }
    }

    /// The constant polynomial `1`.
    pub fn one() -> Self {
        Poly {
            coefficients: vec![F::ONE],
        }
    }

    /// From coefficients, least significant first. Normalises.
    pub fn from_coefficients(coefficients: Vec<F>) -> Self {
        let mut poly = Poly { coefficients };
        poly.normalise();
        poly
    }

    /// `X - root`.
    pub fn linear(root: F) -> Self {
        // Characteristic two, so minus is plus; written as a subtraction
        // anyway, because the next reader should not have to know that to
        // follow the construction.
        Poly::from_coefficients(vec![F::ZERO - root, F::ONE])
    }

    fn normalise(&mut self) {
        while self.coefficients.last().is_some_and(|c| c.is_zero()) {
            self.coefficients.pop();
        }
    }

    /// Coefficients, least significant first, with no trailing zeros.
    pub fn coefficients(&self) -> &[F] {
        &self.coefficients
    }

    /// The degree, or `None` for the zero polynomial.
    ///
    /// `None` rather than a sentinel: the zero polynomial has no degree, and
    /// every convention that gives it one (`-1`, `-infinity`, `0`) makes some
    /// later arithmetic wrong. Making the caller handle it is one `match` and
    /// no surprises.
    pub fn degree(&self) -> Option<usize> {
        self.coefficients.len().checked_sub(1)
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// Number of coefficients, which is `degree + 1` for a non-zero
    /// polynomial.
    pub fn len(&self) -> usize {
        self.coefficients.len()
    }

    pub fn is_empty(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// Evaluate by Horner's rule.
    pub fn evaluate(&self, x: F) -> F {
        let mut accumulator = F::ZERO;
        for &coefficient in self.coefficients.iter().rev() {
            accumulator = accumulator * x + coefficient;
        }
        accumulator
    }

    /// `self + other`.
    pub fn add(&self, other: &Self) -> Self {
        let mut out = vec![F::ZERO; self.len().max(other.len())];
        for (i, &c) in self.coefficients.iter().enumerate() {
            out[i] = out[i] + c;
        }
        for (i, &c) in other.coefficients.iter().enumerate() {
            out[i] = out[i] + c;
        }
        Poly::from_coefficients(out)
    }

    /// `self * other`, schoolbook.
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Poly::zero();
        }
        let mut out = vec![F::ZERO; self.len() + other.len() - 1];
        for (i, &a) in self.coefficients.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, &b) in other.coefficients.iter().enumerate() {
                out[i + j] = out[i + j] + a * b;
            }
        }
        Poly::from_coefficients(out)
    }

    /// Scale by a field element.
    pub fn scale(&self, factor: F) -> Self {
        Poly::from_coefficients(self.coefficients.iter().map(|&c| c * factor).collect())
    }

    /// Long division: `self = quotient * divisor + remainder`.
    ///
    /// `None` if the divisor is zero. The remainder is returned rather than
    /// discarded because the construction needs to know it is zero: `P` is
    /// `S·Q/F` and `F` divides `S·Q` *exactly when the weight bound holds*, so
    /// a non-zero remainder is not a rounding detail, it is the witness being
    /// wrong.
    pub fn divide(&self, divisor: &Self) -> Option<(Self, Self)> {
        if divisor.is_zero() {
            return None;
        }
        let divisor_degree = divisor.degree().expect("non-zero");
        let leading_inverse = divisor.coefficients[divisor_degree]
            .inverse()
            .expect("the leading coefficient of a normalised polynomial is non-zero");

        let mut remainder = self.coefficients.clone();
        let mut quotient = vec![F::ZERO; self.len().saturating_sub(divisor_degree)];

        while remainder.len() > divisor_degree {
            let position = remainder.len() - 1 - divisor_degree;
            let factor = remainder[remainder.len() - 1] * leading_inverse;
            quotient[position] = factor;
            if !factor.is_zero() {
                for (i, &d) in divisor.coefficients.iter().enumerate() {
                    remainder[position + i] = remainder[position + i] - factor * d;
                }
            }
            // The leading term is now zero by construction, so drop it rather
            // than relying on `normalise` to find it.
            remainder.pop();
        }

        Some((
            Poly::from_coefficients(quotient),
            Poly::from_coefficients(remainder),
        ))
    }

    /// Exact division, or `None` if the remainder is non-zero.
    pub fn divide_exact(&self, divisor: &Self) -> Option<Self> {
        let (quotient, remainder) = self.divide(divisor)?;
        remainder.is_zero().then_some(quotient)
    }

    /// `prod (X - point)` over the points.
    ///
    /// Monic of degree `points.len()`, and zero at each point and nowhere
    /// else. This is `F` in the construction.
    pub fn vanishing(points: &[F]) -> Self {
        let mut out = Poly::one();
        for &point in points {
            out = out.mul(&Poly::linear(point));
        }
        out
    }

    /// The unique polynomial of degree below `points.len()` through the given
    /// values, by Lagrange interpolation.
    ///
    /// `None` if two points coincide, because then there is no such polynomial
    /// in general and the division below would be by zero. The caller that
    /// matters here is `encode`, whose points are distinct by construction;
    /// returning `None` rather than panicking means a future caller with
    /// generated points finds out rather than crashing.
    pub fn interpolate(points: &[F], values: &[F]) -> Option<Self> {
        assert_eq!(points.len(), values.len(), "one value per point");
        for (i, &p) in points.iter().enumerate() {
            for &q in &points[i + 1..] {
                if p == q {
                    return None;
                }
            }
        }

        let mut out = Poly::zero();
        for (i, (&point, &value)) in points.iter().zip(values).enumerate() {
            if value.is_zero() {
                continue;
            }
            // The basis polynomial for point i: product over j != i of
            // (X - p_j) / (p_i - p_j).
            let mut basis = Poly::one();
            let mut denominator = F::ONE;
            for (j, &other) in points.iter().enumerate() {
                if i == j {
                    continue;
                }
                basis = basis.mul(&Poly::linear(other));
                denominator = denominator * (point - other);
            }
            let factor = value * denominator.inverse().expect("distinct points");
            out = out.add(&basis.scale(factor));
        }
        Some(out)
    }
}

impl Poly<Gf256> {
    /// Evaluate a base-field polynomial at an extension-field point.
    ///
    /// Horner with the accumulator in the extension and each coefficient mixed
    /// in from the base. This is what the identity check does at every
    /// evaluation point, so it runs more than anything else here.
    pub fn evaluate_ext(&self, x: Gf256Ext) -> Gf256Ext {
        let mut accumulator = Gf256Ext::ZERO;
        for &coefficient in self.coefficients.iter().rev() {
            accumulator = accumulator * x + Gf256Ext::from_base(coefficient);
        }
        accumulator
    }

    /// The same polynomial with its coefficients embedded in the extension.
    pub fn embed(&self) -> Poly<Gf256Ext> {
        Poly::from_coefficients(
            self.coefficients
                .iter()
                .map(|&c| Gf256Ext::from_base(c))
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn base(values: &[u8]) -> Poly<Gf256> {
        Poly::from_coefficients(values.iter().map(|&v| Gf256(v)).collect())
    }

    /// Distinct GF(256) points, taken as powers of the generator.
    fn points(count: usize) -> Vec<Gf256> {
        let mut out = Vec::with_capacity(count);
        let mut value = Gf256::ONE;
        for _ in 0..count {
            out.push(value);
            value = value * Gf256::GENERATOR;
        }
        out
    }

    #[test]
    fn normalisation_makes_the_zero_polynomial_unique() {
        // Every later function assumes `degree() == len() - 1`, so a trailing
        // zero that survived would make `deg(a*b) = deg a + deg b` false and
        // the division loop run one step too far.
        assert!(base(&[]).is_zero());
        assert!(base(&[0]).is_zero());
        assert!(base(&[0, 0, 0]).is_zero());
        assert_eq!(base(&[0, 0, 0]), base(&[]));
        assert_eq!(base(&[]).degree(), None);
        assert_eq!(base(&[5]).degree(), Some(0));
        assert_eq!(base(&[5, 0, 7, 0, 0]).degree(), Some(2));
    }

    #[test]
    fn evaluation_agrees_with_the_definition() {
        // Horner against the plain sum of c_i * x^i, which is the thing Horner
        // is an optimisation of.
        let p = base(&[0x03, 0x00, 0x11, 0x7f, 0xa2]);
        for x in (0..=255u8).step_by(5).map(Gf256) {
            let mut expected = Gf256::ZERO;
            let mut power = Gf256::ONE;
            for &c in p.coefficients() {
                expected += c * power;
                power = power * x;
            }
            assert_eq!(p.evaluate(x), expected, "at {x}");
        }
    }

    #[test]
    fn degrees_add_under_multiplication() {
        // True over a field and false over a ring with zero divisors, so this
        // is also a second check that GF(256) is what `field` says it is.
        let a = base(&[1, 2, 3]);
        let b = base(&[4, 0, 0, 5]);
        let product = a.mul(&b);
        assert_eq!(product.degree(), Some(2 + 3));
        assert!(a.mul(&Poly::zero()).is_zero());
        assert_eq!(a.mul(&Poly::one()), a);
    }

    #[test]
    fn multiplication_distributes_and_commutes() {
        let a = base(&[0x01, 0x9e, 0x00, 0x33]);
        let b = base(&[0xff, 0x01]);
        let c = base(&[0x10, 0x20, 0x30]);
        assert_eq!(a.mul(&b), b.mul(&a));
        assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
        assert_eq!(a.mul(&b).mul(&c), a.mul(&b.mul(&c)));

        // And multiplication is pointwise on evaluations, which is the property
        // the whole identity check rests on.
        for x in (0..=255u8).step_by(11).map(Gf256) {
            assert_eq!(a.mul(&b).evaluate(x), a.evaluate(x) * b.evaluate(x));
        }
    }

    #[test]
    fn division_inverts_multiplication_exactly() {
        // `P = S·Q/F` is an exact division and the construction depends on it
        // being exact, so this is the property that matters: multiply, divide,
        // get the original back with nothing left over.
        let divisors = [base(&[1, 1]), base(&[0x7f, 0x02, 0x01]), base(&[0x33])];
        let quotients = [
            base(&[1, 2, 3, 4]),
            base(&[0xab, 0, 0, 0, 0x01]),
            base(&[7]),
        ];

        for d in &divisors {
            for q in &quotients {
                let product = d.mul(q);
                let (quotient, remainder) = product.divide(d).expect("non-zero divisor");
                assert!(remainder.is_zero(), "exact division should leave nothing");
                assert_eq!(&quotient, q);
                assert_eq!(product.divide_exact(d).as_ref(), Some(q));
            }
        }
    }

    #[test]
    fn division_reports_a_remainder_rather_than_hiding_it() {
        // A non-zero remainder is not a rounding detail here. `F` divides `S·Q`
        // exactly when the weight bound holds, so a remainder is the witness
        // being wrong, and a division that silently discarded it would turn an
        // invalid witness into a valid-looking proof.
        let dividend = base(&[1, 0, 0, 1]);
        let divisor = base(&[0, 1]); // X
        let (quotient, remainder) = dividend.divide(&divisor).expect("non-zero");
        assert_eq!(remainder, base(&[1]));
        assert_eq!(quotient.mul(&divisor).add(&remainder), dividend);
        assert!(dividend.divide_exact(&divisor).is_none());

        assert!(dividend.divide(&Poly::zero()).is_none());
    }

    #[test]
    fn division_by_a_larger_polynomial_is_zero_with_everything_left_over() {
        let dividend = base(&[1, 2]);
        let divisor = base(&[1, 2, 3, 4]);
        let (quotient, remainder) = dividend.divide(&divisor).expect("non-zero");
        assert!(quotient.is_zero());
        assert_eq!(remainder, dividend);
    }

    #[test]
    fn the_vanishing_polynomial_vanishes_exactly_on_its_points() {
        // `F` is this, and the argument for the construction uses both halves:
        // it is zero at every evaluation point, and because its degree equals
        // the number of points it is zero nowhere else.
        let gammas = points(12);
        let f = Poly::vanishing(&gammas);

        assert_eq!(f.degree(), Some(12));
        assert_eq!(
            *f.coefficients().last().expect("non-zero"),
            Gf256::ONE,
            "monic"
        );
        for &g in &gammas {
            assert!(f.evaluate(g).is_zero(), "should vanish at {g}");
        }
        let mut elsewhere = 0;
        for x in (0..=255u8).map(Gf256) {
            if gammas.contains(&x) {
                continue;
            }
            assert!(!f.evaluate(x).is_zero(), "should not vanish at {x}");
            elsewhere += 1;
        }
        assert_eq!(elsewhere, 256 - 12);
    }

    #[test]
    fn interpolation_reproduces_its_values_and_is_the_only_one_that_does() {
        // `S` is this. Both halves matter: it passes through the witness
        // values, and it is the unique polynomial below that degree which
        // does. Uniqueness is what makes `S` a function of the witness rather
        // than a choice the prover gets to make.
        let gammas = points(10);
        let values: Vec<Gf256> = (0..10u8)
            .map(|i| Gf256(i.wrapping_mul(37) ^ 0x5a))
            .collect();
        let s = Poly::interpolate(&gammas, &values).expect("distinct points");

        assert!(s.degree().expect("non-zero") < 10);
        for (&g, &v) in gammas.iter().zip(&values) {
            assert_eq!(s.evaluate(g), v, "at {g}");
        }

        // Uniqueness: any other polynomial of degree < 10 agreeing at all ten
        // points differs from this one by a non-zero polynomial of degree < 10
        // with ten roots, which cannot exist.
        let f = Poly::vanishing(&gammas);
        let other = s.add(&f); // agrees at the points, degree 10
        assert_eq!(other.degree(), Some(10));
        for (&g, &v) in gammas.iter().zip(&values) {
            assert_eq!(other.evaluate(g), v);
        }
        assert_ne!(other, s, "and it is a different polynomial");
    }

    #[test]
    fn interpolating_all_zeros_gives_the_zero_polynomial() {
        // The degenerate case the construction actually hits: a witness
        // position that is zero contributes nothing, and an all-zero witness
        // must give `S = 0` rather than something that merely evaluates to zero
        // at the points.
        let gammas = points(8);
        let s = Poly::interpolate(&gammas, &[Gf256::ZERO; 8]).expect("distinct points");
        assert!(s.is_zero());
    }

    #[test]
    fn interpolation_refuses_repeated_points() {
        // The failure the generator choice in `field` exists to prevent. If the
        // evaluation points repeated, there would be no interpolating
        // polynomial in general, and a silent one would be a lie.
        let repeated = [Gf256(1), Gf256(3), Gf256(1)];
        assert!(Poly::interpolate(&repeated, &[Gf256(1), Gf256(2), Gf256(3)]).is_none());
    }

    #[test]
    fn evaluating_at_an_extension_point_agrees_with_embedding_first() {
        // `evaluate_ext` exists because it is one quarter of the work of
        // embedding every coefficient and running the general multiply. The two
        // have to give the same answer, and this is the only thing between them
        // and quietly diverging.
        let p = base(&[0x01, 0x00, 0x8f, 0x23, 0xff, 0x40]);
        let embedded = p.embed();
        for b in (0..=255u8).step_by(19) {
            let x = Gf256Ext::new(
                Gf256(b),
                Gf256(b ^ 0x5a),
                Gf256(b.wrapping_add(3)),
                Gf256(b),
            );
            assert_eq!(p.evaluate_ext(x), embedded.evaluate(x), "at {x}");
        }
    }

    #[test]
    fn evaluating_at_an_embedded_base_point_agrees_with_the_base_evaluation() {
        // The embedding is a field homomorphism, so evaluating in the big field
        // at a point that happens to live in the small one must agree with
        // evaluating in the small one. If it did not, the two fields would not
        // be nested the way the construction assumes.
        let p = base(&[0x11, 0x22, 0x33, 0x44]);
        for x in (0..=255u8).step_by(7).map(Gf256) {
            assert_eq!(
                p.evaluate_ext(Gf256Ext::from_base(x)),
                Gf256Ext::from_base(p.evaluate(x)),
                "at {x}"
            );
        }
    }

    #[test]
    fn the_identity_the_construction_rests_on_holds_for_a_small_witness() {
        // A dry run of `encode`, at a size small enough to read.
        //
        // Four evaluation points, a witness that is zero at two of them, and Q
        // built with the non-zero positions as roots. Then F divides S·Q and
        // the quotient P satisfies S·Q = P·F, which is the whole reduction,
        // one module ahead of where it belongs, because a test that only
        // exercises the pieces separately would not catch pieces that do not
        // fit together.
        let gammas = points(4);
        let values = [Gf256(0x17), Gf256::ZERO, Gf256(0x4c), Gf256::ZERO];

        let s = Poly::interpolate(&gammas, &values).expect("distinct points");
        let f = Poly::vanishing(&gammas);
        // Roots at the two non-zero positions.
        let q = Poly::vanishing(&[gammas[0], gammas[2]]);

        let product = s.mul(&q);
        let p = product
            .divide_exact(&f)
            .expect("F divides S*Q when the weight bound holds");

        assert_eq!(product, p.mul(&f), "S * Q = P * F");
        assert!(
            p.degree().expect("non-zero") < q.degree().expect("non-zero"),
            "deg P < deg Q"
        );

        // And the converse direction: a witness with a non-zero entry outside
        // Q's roots does not divide.
        let heavier = [Gf256(0x17), Gf256(0x01), Gf256(0x4c), Gf256::ZERO];
        let s_heavy = Poly::interpolate(&gammas, &heavier).expect("distinct points");
        assert!(
            s_heavy.mul(&q).divide_exact(&f).is_none(),
            "an entry outside Q's roots must break the division"
        );
    }
}
