//! The soundness budget, as a compile-time obligation.
//!
//! The direct analogue of the noise budget in `nsc`: a parameter set carries
//! the security level it achieves, and a configuration that cannot prove at
//! least lambda bits does not compile.
//!
//! Phase 3 computes the KKW soundness bound at runtime. Phase 4 asserts it in
//! `SignatureParams::new`, which turns an underparameterised configuration into
//! a panic — at the moment the scheme is constructed, which on a server is
//! after deployment. The arithmetic does not depend on anything that is only
//! known at runtime, so the check belongs in the type system, and here it is.
//!
//! # The problem this had to solve first
//!
//! The bound is
//!
//! ```text
//! max over k of  C(k, M-tau) / (C(M, M-tau) * N^(k-M+tau))
//! ```
//!
//! and in bits it is the negative base-two logarithm of that. `f64::log2` is
//! not a `const fn` and neither is any other transcendental in the standard
//! library, so there is no logarithm available in a const context. Float
//! *arithmetic* is, and so are `f64::to_bits` and `from_bits`, which is enough
//! to write one: take the exponent from the bit pattern, normalise the mantissa
//! into `[1, 2)`, and run the `atanh` series on `(m-1)/(m+1)`, which converges
//! quickly over that range.
//!
//! [`log2`] agrees with `f64::log2` to about twelve significant digits, which
//! is eleven more than a bound in bits needs. It is checked against the
//! standard library across three decades of magnitude, and the whole budget is
//! checked against Phase 3's runtime implementation for every published
//! parameter set — if the two ever disagree, one of them is wrong and the test
//! says which configurations.
//!
//! # Why the binomials are not computed
//!
//! `C(916, 896)` does not fit in a `u128` and its logarithm cannot be taken by
//! computing it first. Summing `log2(i)` over the factorials works but costs
//! `O(M)` per candidate `k` and `O(tau * M)` overall, which is tens of
//! thousands of float operations inside const evaluation for one parameter set.
//! Instead the loop walks `k` upward and updates the logarithm by the
//! recurrence
//!
//! ```text
//! log2 C(k+1, j) = log2 C(k, j) + log2(k+1) - log2(k+1-j)
//! ```
//!
//! which is two logarithms per step and `O(tau)` in total.

/// Base-two logarithm, in a const context.
///
/// Defined for finite positive arguments. Zero, negatives, infinities and NaN
/// have no answer here and the function says so rather than returning one:
/// every caller in this module passes a positive count.
pub const fn log2(x: f64) -> f64 {
    assert!(x > 0.0, "log2 is defined for positive arguments only");

    let bits = x.to_bits();
    let raw = ((bits >> 52) & 0x7ff) as i64;
    assert!(raw != 0x7ff, "log2 of an infinity or a NaN");

    // Subnormals have a zero exponent field and no implicit leading one.
    // Scaling by 2^64 brings them into the normal range; the shift is undone
    // afterwards.
    let (bits, offset) = if raw == 0 {
        let scaled = x * 18_446_744_073_709_551_616.0; // 2^64
        (scaled.to_bits(), -64i64)
    } else {
        (bits, 0)
    };

    let exponent = (((bits >> 52) & 0x7ff) as i64) - 1023 + offset;
    // The mantissa with the exponent forced to zero, so `m` is in [1, 2).
    let m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);

    // ln(m) = 2 * atanh(t) with t = (m-1)/(m+1), and |t| <= 1/3 over [1, 2),
    // so the series converges geometrically and twenty-odd terms are plenty.
    let t = (m - 1.0) / (m + 1.0);
    let t2 = t * t;
    let mut series = 0.0;
    let mut k = 21i32;
    while k >= 1 {
        series = t2 * series + 2.0 / (k as f64);
        k -= 2;
    }

    // ln(m) / ln(2), with the exponent added back.
    exponent as f64 + series * t * core::f64::consts::LOG2_E
}

/// `log2` of a binomial coefficient, without computing the coefficient.
pub const fn log2_binomial(n: usize, k: usize) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    let k = if k > n - k { n - k } else { k };
    let mut total = 0.0;
    let mut i = 0;
    while i < k {
        total += log2((n - i) as f64) - log2((i + 1) as f64);
        i += 1;
    }
    total
}

/// Bits of soundness for a KKW parameter set, evaluated at compile time.
///
/// Mirrors `mih_kkw::params::soundness_bits`, and a test asserts the two agree
/// for every published parameter set and a grid besides.
pub const fn soundness_bits(parties: usize, instances: usize, online: usize) -> f64 {
    assert!(parties >= 2, "a party count below two is not a protocol");
    assert!(
        online <= instances,
        "cannot run more online executions than there are instances"
    );

    let opened = instances - online;
    let log2_parties = log2(parties as f64);
    let denominator = log2_binomial(instances, opened);

    // k is the number of instances a cheating prover prepared honestly. It
    // ranges over [opened, instances]; below `opened` the numerator is zero.
    //
    // log2 C(k, opened) is carried along rather than recomputed: starting from
    // C(opened, opened) = 1 and stepping k upward,
    //   log2 C(k+1, opened) = log2 C(k, opened) + log2(k+1) - log2(k+1-opened)
    let mut log2_numerator = 0.0;
    let mut k = opened;
    let mut worst = f64::NEG_INFINITY;
    while k <= instances {
        let exponent = (k + online) as i64 - instances as i64;
        let log2_error = log2_numerator - denominator - exponent as f64 * log2_parties;
        if log2_error > worst {
            worst = log2_error;
        }
        if k == instances {
            break;
        }
        log2_numerator += log2((k + 1) as f64) - log2((k + 1 - opened) as f64);
        k += 1;
    }

    -worst
}

/// A parameter set, as a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config<const PARTIES: usize, const INSTANCES: usize, const ONLINE: usize>;

/// What a configuration proves.
pub trait Budget {
    /// Bits of soundness, computed during compilation.
    const BITS: f64;
    const PARTIES: usize;
    const INSTANCES: usize;
    const ONLINE: usize;
}

impl<const PARTIES: usize, const INSTANCES: usize, const ONLINE: usize> Budget
    for Config<PARTIES, INSTANCES, ONLINE>
{
    const BITS: f64 = soundness_bits(PARTIES, INSTANCES, ONLINE);
    const PARTIES: usize = PARTIES;
    const INSTANCES: usize = INSTANCES;
    const ONLINE: usize = ONLINE;
}

/// A configuration that proves at least `LAMBDA` bits.
///
/// The obligation is in [`Proves::CHECK`], which is an associated constant and
/// therefore evaluated where it is named. Naming it is what runs the check, so
/// a configuration is only obliged to be sound at the point something demands
/// soundness of it — which is how a const assertion is written on stable Rust.
///
/// The panic message itself cannot name the numbers, because a const panic
/// takes a static string and there is no formatting in a const context. They
/// appear anyway: rustc names the constant it was evaluating, so the error
/// carries a line reading
///
/// ```text
/// note: evaluation of `<Config<4, 10, 5> as Proves<128>>::CHECK` failed here
/// ```
///
/// which is the configuration and the level demanded of it. What it does not
/// carry is how many bits the set *does* prove — [`Budget::BITS`] is that, and
/// [`report`] prints it.
///
/// One wart, worth knowing before reading a failure: the primary span points
/// into the standard library's `panic.rs`, because that is where a const panic
/// is raised. The call site is further down the note chain.
pub trait Proves<const LAMBDA: u32>: Budget {
    const CHECK: ();
}

impl<const PARTIES: usize, const INSTANCES: usize, const ONLINE: usize, const LAMBDA: u32>
    Proves<LAMBDA> for Config<PARTIES, INSTANCES, ONLINE>
{
    const CHECK: () = assert!(
        <Self as Budget>::BITS >= LAMBDA as f64,
        "soundness budget exhausted: this parameter set does not prove the \
         security level it is being used at. Check `Budget::BITS` for what it \
         does prove, and `mih_lang::budget::report` to print it."
    );
}

/// Demand that `C` proves `LAMBDA` bits.
///
/// Calling this is how generic code states the obligation. It compiles to
/// nothing.
///
/// ```
/// # use mih_lang::budget::{require, Config};
/// // Phase 4's L1 set: eight parties, 187 instances, 49 online.
/// require::<Config<8, 187, 49>, 128>();
/// ```
///
/// # It does not fire under `cargo check`
///
/// Worth knowing before relying on it, and it was found by the compile-fail
/// suite rather than by reasoning. `CHECK` is an associated constant of a
/// generic impl, so it is evaluated when the impl is monomorphised, and
/// monomorphisation is part of codegen. A metadata-only build — which is what
/// `cargo check` and anything built on it does, including `trybuild` — never
/// instantiates it, and an underparameterised configuration passes.
///
/// `cargo build` and `cargo test` do catch it. But "it compiles" is a claim
/// people make after running `cargo check`, so this function alone is not the
/// obligation it looks like.
///
/// [`require_soundness!`] is the form that fires at check time, because it
/// expands to a concrete `const` item rather than a generic one, and concrete
/// const items are evaluated during type checking. Prefer it wherever the
/// parameters are literals, which is wherever a parameter set is declared.
pub const fn require<C: Proves<LAMBDA>, const LAMBDA: u32>() {
    let () = <C as Proves<LAMBDA>>::CHECK;
}

/// The obligation as a plain function over values, for [`require_soundness!`].
///
/// Separate from [`Proves`] because the macro needs something concrete to call:
/// a const item invoking a non-generic const fn is evaluated during type
/// checking, which is the whole difference between the two forms.
pub const fn assert_reaches(parties: usize, instances: usize, online: usize, lambda: u32) {
    assert!(
        soundness_bits(parties, instances, online) >= lambda as f64,
        "soundness budget exhausted: this parameter set does not prove the \
         security level it is being used at. Check `Budget::BITS` for what it \
         does prove, and `mih_lang::budget::report` to print it."
    );
}

/// Demand at compile time that a parameter set reaches a security level.
///
/// Expands to a `const` item, so the check happens during type checking and
/// therefore under `cargo check` as well as `cargo build`. This is the form to
/// use where a parameter set is written down.
///
/// ```
/// mih_lang::require_soundness!(8, 187, 49, 128);
/// ```
#[macro_export]
macro_rules! require_soundness {
    ($parties:expr, $instances:expr, $online:expr, $lambda:expr $(,)?) => {
        const _: () = $crate::budget::assert_reaches($parties, $instances, $online, $lambda);
    };
}

/// The bits a configuration proves, as a string, for diagnostics.
///
/// Not const: this is for a human looking at a build failure, and formatting is
/// not available where the failure happens.
pub fn report<C: Budget>() -> String {
    format!(
        "{} parties, {} instances, {} online: {:.2} bits",
        C::PARTIES,
        C::INSTANCES,
        C::ONLINE,
        C::BITS
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The six parameter sets published with KKW, which Phase 3 checked its
    /// runtime implementation against.
    const PUBLISHED: [(usize, usize, usize); 6] = [
        (4, 218, 65),
        (8, 252, 44),
        (16, 352, 33),
        (32, 462, 27),
        (64, 631, 23),
        (128, 916, 20),
    ];

    #[test]
    fn the_const_logarithm_agrees_with_the_standard_library() {
        // Across the range the budget actually uses — counts from one to a few
        // thousand — and then well beyond it, because a logarithm that is only
        // right on its test range is a logarithm that will be wrong the first
        // time a parameter grows.
        let mut x = 1.0f64;
        while x < 1e9 {
            let mine = log2(x);
            let theirs = x.log2();
            assert!(
                (mine - theirs).abs() < 1e-9 * theirs.abs().max(1.0),
                "log2({x}): {mine} against {theirs}"
            );
            x *= 1.7;
        }

        for n in 1..2000usize {
            let mine = log2(n as f64);
            let theirs = (n as f64).log2();
            assert!(
                (mine - theirs).abs() < 1e-10 * theirs.abs().max(1.0),
                "log2({n}): {mine} against {theirs}"
            );
        }

        assert_eq!(log2(1.0), 0.0);
        assert!((log2(2.0) - 1.0).abs() < 1e-12);
        assert!((log2(0.5) + 1.0).abs() < 1e-12);
        assert!((log2(1e-300) - (1e-300f64).log2()).abs() < 1e-9);
    }

    #[test]
    fn the_const_logarithm_handles_subnormals() {
        // Not reachable from the budget, but a logarithm with a silent wrong
        // branch is worse than one that refuses. Subnormals have no implicit
        // leading one, so the exponent extraction needs its own path.
        let tiny = f64::MIN_POSITIVE / 4.0;
        assert!(tiny.is_subnormal());
        assert!(
            (log2(tiny) - tiny.log2()).abs() < 1e-6,
            "log2({tiny}): {} against {}",
            log2(tiny),
            tiny.log2()
        );
    }

    #[test]
    fn the_budget_agrees_with_the_runtime_implementation() {
        // The test this module exists to pass. Two independent implementations
        // of the same bound — Phase 3's, written in ordinary Rust with the
        // standard library's logarithm and a table of log-factorials, and this
        // one, written in const fn with neither — must agree. If they ever
        // diverge, one of them is wrong, and the parameter sets this project
        // ships were chosen by the other.
        for (parties, instances, online) in PUBLISHED {
            let mine = soundness_bits(parties, instances, online);
            let theirs = mih_kkw::params::soundness_bits(parties, instances, online);
            assert!(
                (mine - theirs).abs() < 1e-6,
                "({parties}, {instances}, {online}): {mine} against {theirs}"
            );
            assert!(
                mine >= 128.0 && mine < 128.2,
                "({parties}, {instances}, {online}) should be a 128-bit set, got {mine}"
            );
        }
    }

    #[test]
    fn the_budget_agrees_with_the_runtime_implementation_off_the_published_sets() {
        // The published sets are all at 128 bits and all minimal, which is a
        // narrow slice of the function. A grid catches a disagreement that
        // happens to vanish there — a sign error in the exponent, say, which
        // the minimal sets would hide because the worst k sits in the interior
        // for all of them.
        let mut checked = 0;
        for parties in [2usize, 3, 4, 8, 16, 64, 128, 256] {
            for instances in [10usize, 50, 187, 300, 631] {
                for online in [1usize, 5, 20, 49, 100] {
                    if online > instances {
                        continue;
                    }
                    let mine = soundness_bits(parties, instances, online);
                    let theirs = mih_kkw::params::soundness_bits(parties, instances, online);
                    assert!(
                        (mine - theirs).abs() < 1e-6,
                        "({parties}, {instances}, {online}): {mine} against {theirs}"
                    );
                    checked += 1;
                }
            }
        }
        assert!(checked > 100, "only {checked} combinations were compared");
    }

    #[test]
    fn the_budget_is_evaluated_during_compilation() {
        // `BITS` is an associated const, so if this reads back the right value
        // the arithmetic above ran in const evaluation rather than at runtime.
        // The point is not the saving — it is that the same arithmetic is
        // available where a type-level obligation can use it.
        const L1: f64 = <Config<8, 187, 49> as Budget>::BITS;
        assert!(L1 >= 128.0, "Phase 4's L1 set proves {L1} bits");
        assert!(
            (L1 - mih_kkw::params::soundness_bits(8, 187, 49)).abs() < 1e-6,
            "the compile-time value and the runtime one differ"
        );

        // And a set that falls short reports that it falls short, rather than
        // refusing to compile: only `require` is an obligation.
        const SHORT: f64 = <Config<4, 10, 5> as Budget>::BITS;
        assert!(SHORT < 128.0, "a tiny set should not reach 128 bits");
    }

    #[test]
    fn running_everything_online_proves_nothing() {
        // Phase 3's finding, reproduced here independently. With tau = M
        // nothing is opened, the cut-and-choose checks nothing, and a prover
        // whose preprocessing is entirely botched wins outright. A budget that
        // did not reproduce this would be a budget that approves the worst
        // possible configuration.
        assert_eq!(soundness_bits(16, 100, 100), 0.0);
        assert_eq!(soundness_bits(64, 50, 50), 0.0);
    }

    #[test]
    fn more_parties_prove_more_at_fixed_m_and_tau() {
        // A monotonicity that does hold, unlike the one in tau that Phase 3
        // assumed and had to retract. Guessing the sealed party costs the
        // cheater a factor of N per online run, so N is the one parameter the
        // bound is monotone in.
        let mut previous = f64::NEG_INFINITY;
        for parties in [2usize, 4, 8, 16, 32, 64, 128] {
            let bits = soundness_bits(parties, 200, 40);
            assert!(
                bits > previous,
                "{parties} parties proves {bits}, fewer than the previous count"
            );
            previous = bits;
        }
    }

    // The check-time form, at item position, for the sets this project ships.
    // These are the obligation: if any of them stopped holding, this file would
    // not compile, and it would not compile under `cargo check` either.
    crate::require_soundness!(8, 187, 49, 128);
    crate::require_soundness!(16, 352, 33, 128);
    crate::require_soundness!(4, 218, 65, 128);
    crate::require_soundness!(128, 916, 20, 128);

    #[test]
    fn the_two_forms_of_the_obligation_agree_on_what_passes() {
        // They differ in when they fire, not in what they accept. A set that
        // one admits and the other rejects would mean two budgets.
        for (parties, instances, online) in PUBLISHED {
            let bits = soundness_bits(parties, instances, online);
            assert!(bits >= 128.0);
            // `assert_reaches` is what the macro calls; running it here at
            // runtime checks the same predicate the macro checks at compile
            // time.
            assert_reaches(parties, instances, online, 128);
        }
    }

    #[test]
    fn the_obligation_is_satisfied_by_the_sets_this_project_ships() {
        // Compiling is the assertion. The failing direction cannot be tested
        // here — a const panic fails the build — so it lives in
        // `tests/compile-fail/`.
        require::<Config<8, 187, 49>, 128>();
        require::<Config<16, 352, 33>, 128>();
        require::<Config<4, 218, 65>, 128>();
        require::<Config<128, 916, 20>, 128>();

        // And a 128-bit set satisfies any lower demand.
        require::<Config<8, 187, 49>, 64>();
        require::<Config<8, 187, 49>, 1>();
    }

    #[test]
    fn report_names_the_configuration_and_what_it_proves() {
        let text = report::<Config<8, 187, 49>>();
        assert!(text.contains("8 parties"));
        assert!(text.contains("187 instances"));
        assert!(text.contains("49 online"));
        assert!(text.contains("128."), "should name the bits: {text}");
    }
}
