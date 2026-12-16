//! Soundness, and the parameters that reach a security level.
//!
//! Two numbers decide everything: how often the MPC protocol accepts a false
//! witness, and how much a forger gains from attacking the two Fiat-Shamir
//! rounds separately.
//!
//! # The MPC protocol's false-positive rate
//!
//! A prover with a bad witness has an error polynomial `E = P·F - S·Q` which
//! is not zero and has degree at most `m + w - 1`. At one evaluation point `r`
//! with mask `epsilon`, the check passes when `epsilon·E(r) = -delta`, where
//! `delta` is the prover's lie about its triple, fixed before either was drawn.
//! Two ways for that to happen:
//!
//! - `E(r) = 0`, which needs `r` to be one of at most `m + w - 1` roots, so at
//!   most `(m + w - 1)/|K|`; then `delta = 0` works and the prover sets it so.
//! - `E(r) != 0`, and the prover guessed `epsilon = -delta/E(r)`, which is
//!   `1/|K|`.
//!
//! Together at most `(m + w)/|K|` per point, and with `t` independent points
//!
//! ```text
//! p = ((m + w) / |K|)^t
//! ```
//!
//! For the Category 1 set (`m = 230`, `w = 79`, `K = GF(2^32)`, `t = 3`),
//! that is `(309 / 2^32)^3`, which is `2^-71.2`. The specification's own table
//! lists `2^-71.2` in that row. Two derivations, one from the construction here
//! and one published, agreeing to the digit the table prints.
//!
//! # Why the repetitions are not simply `lambda / log2(N)`
//!
//! The protocol has five rounds: commit, then a challenge of points and masks,
//! then a response, then a challenge of which party stays sealed, then the
//! opening. Under Fiat-Shamir a forger can attack those two challenges
//! separately, and Kales and Zaverucha showed what that costs. The forger
//! picks `tau_1`, grinds the first challenge until at least `tau_1` of the
//! `tau` repetitions have their MPC check pass on a false witness, then grinds
//! the second challenge to guess the sealed party in the remaining
//! `tau - tau_1`:
//!
//! ```text
//! cost(tau_1) = 1 / P[at least tau_1 of tau succeed]  +  N^(tau - tau_1)
//! ```
//!
//! and the forgery cost is the minimum over `tau_1`. Taking `lambda/log2(N)`
//! repetitions instead would be budgeting for only the second term and
//! overstating the security. That's the same shape of mistake Phase 3 made
//! when it assumed KKW's soundness was monotone in `tau`.
//!
//! # What is not modelled
//!
//! The hardness of the syndrome decoding instance itself. That is an
//! information-set-decoding question, it is inherited, and
//! [`crate::instance`] records what a later analysis made of the published
//! numbers. Everything here is about the proof system on top of it.

use crate::instance::SdParams;

/// Bits in the extension field the identity is checked in.
pub const EXTENSION_BITS: u32 = 32;

/// MPC parameters: how many points, parties and repetitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MpcParams {
    /// Parties per repetition.
    pub parties: usize,
    /// Evaluation points per repetition.
    pub points: usize,
    /// Repetitions.
    pub repetitions: usize,
}

/// `log2` of the MPC protocol's false-positive rate, which is negative.
///
/// `p = ((m + w)/|K|)^t`, in logarithms so the exponent does not underflow.
pub fn log2_false_positive(sd: SdParams, points: usize) -> f64 {
    let degree_bound = (sd.m + sd.w) as f64;
    let per_point = degree_bound.log2() - f64::from(EXTENSION_BITS);
    per_point * points as f64
}

/// The MPC protocol's false-positive rate.
pub fn false_positive(sd: SdParams, points: usize) -> f64 {
    log2_false_positive(sd, points).exp2()
}

/// `log2` of the binomial coefficient, by log-gamma-free summation.
fn log2_binomial(n: usize, k: usize) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    let k = k.min(n - k);
    let mut total = 0.0;
    for i in 0..k {
        total += ((n - i) as f64).log2() - ((i + 1) as f64).log2();
    }
    total
}

/// `log2` of the probability that at least `at_least` of `trials` independent
/// events of probability `p` occur.
///
/// Summed in the linear domain over the tail, then logged. The terms are tiny
/// and of similar size, so the sum does not lose the leading one; a
/// log-sum-exp would be more careful than this needs.
fn log2_tail(trials: usize, at_least: usize, log2_p: f64) -> f64 {
    if at_least == 0 {
        return 0.0;
    }
    if at_least > trials {
        return f64::NEG_INFINITY;
    }
    let log2_q = (-log2_p.exp2()).ln_1p() / core::f64::consts::LN_2;
    let mut total = 0.0f64;
    for i in at_least..=trials {
        let term = log2_binomial(trials, i) + log2_p * i as f64 + log2_q * (trials - i) as f64;
        total += term.exp2();
    }
    if total <= 0.0 {
        f64::NEG_INFINITY
    } else {
        total.log2()
    }
}

/// Bits of security against a Fiat-Shamir forger, by the Kales–Zaverucha
/// bound.
///
/// The minimum over the split `tau_1` of the two grinding costs. Returns the
/// base-two logarithm of the number of hash queries a forgery takes.
pub fn forgery_bits(sd: SdParams, mpc: MpcParams) -> f64 {
    assert!(
        mpc.parties >= 2,
        "a party count below two is not a protocol"
    );
    assert!(mpc.repetitions >= 1, "there is at least one repetition");

    let log2_p = log2_false_positive(sd, mpc.points);
    let log2_parties = (mpc.parties as f64).log2();

    let mut best = f64::INFINITY;
    for tau_1 in 0..=mpc.repetitions {
        let first = -log2_tail(mpc.repetitions, tau_1, log2_p);
        let second = log2_parties * (mpc.repetitions - tau_1) as f64;
        // The forger pays both, so the cost is their sum; in logarithms the
        // sum is dominated by the larger, and adding them in the linear domain
        // is what the bound actually says.
        let cost = (first.exp2() + second.exp2()).log2();
        if cost < best {
            best = cost;
        }
    }
    best
}

/// The smallest repetition count reaching `lambda` bits, or `None` within the
/// search bound.
pub fn minimal_repetitions(
    sd: SdParams,
    parties: usize,
    points: usize,
    lambda: u32,
    bound: usize,
) -> Option<usize> {
    // A linear scan, for the reason Phase 3 wrote down after getting it wrong:
    // monotonicity has to be established, not assumed. Here it does hold,
    // since more repetitions is strictly more work for the forger on both terms,
    // but the scan costs nothing and does not depend on that being true.
    (1..=bound).find(|&repetitions| {
        forgery_bits(
            sd,
            MpcParams {
                parties,
                points,
                repetitions,
            },
        ) >= f64::from(lambda)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::{SDITH_L1_GF256, TEST_PLAIN};

    #[test]
    fn the_false_positive_rate_matches_the_published_table() {
        // The specification's Category 1 hypercube row lists 2^-71.2 for
        // N = 2^8, tau = 17, eta = 4, t = 3. That number comes from the same
        // place this one does, the degree bound over the field size cubed,
        // and the two agreeing to the printed digit is the strongest check
        // available that the construction above is the one the table describes.
        let log2_p = log2_false_positive(SDITH_L1_GF256, 3);
        assert!(
            (log2_p + 71.2).abs() < 0.05,
            "expected about -71.2, got {log2_p}"
        );

        // And the per-point figure it is built from.
        let per_point = log2_false_positive(SDITH_L1_GF256, 1);
        assert!(
            (per_point + 23.73).abs() < 0.02,
            "one point should be about -23.73, got {per_point}"
        );
    }

    #[test]
    fn more_points_and_a_bigger_field_both_help() {
        let one = log2_false_positive(SDITH_L1_GF256, 1);
        let three = log2_false_positive(SDITH_L1_GF256, 3);
        let five = log2_false_positive(SDITH_L1_GF256, 5);
        assert!(three < one && five < three);
        // Exactly linear in the number of points, because they are independent.
        assert!((three - 3.0 * one).abs() < 1e-9);
    }

    #[test]
    fn the_published_repetition_count_reaches_the_level() {
        // N = 2^8 and tau = 17 is the specification's Category 1 hypercube
        // choice. Under the Kales-Zaverucha bound it should clear 128 bits,
        // and 16 should not. That's what makes 17 the choice rather than a
        // round number.
        let sd = SDITH_L1_GF256;
        let at_17 = forgery_bits(
            sd,
            MpcParams {
                parties: 256,
                points: 3,
                repetitions: 17,
            },
        );
        assert!(at_17 >= 128.0, "17 repetitions gives {at_17} bits");

        let at_16 = forgery_bits(
            sd,
            MpcParams {
                parties: 256,
                points: 3,
                repetitions: 16,
            },
        );
        assert!(at_16 < 128.0, "16 repetitions gives {at_16} bits");

        assert_eq!(minimal_repetitions(sd, 256, 3, 128, 64), Some(17));
    }

    #[test]
    fn the_naive_count_overstates_the_security() {
        // `lambda / log2(N)` is the count that budgets only for guessing the
        // sealed party. At N = 256 and lambda = 128 that is 16, and 16 falls
        // short, by a margin small enough that the naive figure looks right
        // and large enough to matter.
        let sd = SDITH_L1_GF256;
        let naive = 128 / 8;
        assert_eq!(naive, 16);

        let actual = forgery_bits(
            sd,
            MpcParams {
                parties: 256,
                points: 3,
                repetitions: naive,
            },
        );
        assert!(
            actual < 128.0,
            "the naive count should fall short, got {actual}"
        );
        // And it falls short by exactly one party guess: 120 bits, not 128.
        //
        // The forger grinds one repetition's MPC check for 2^67.2 and then
        // guesses the sealed party in the other fifteen for 2^120, so the sum
        // is 2^120. Eight bits is small enough that the naive figure looks
        // right and large enough to be a break.
        assert!(
            (actual - 120.0).abs() < 0.1,
            "expected 120 bits exactly, got {actual}"
        );
    }

    #[test]
    fn the_forger_splits_the_attack_rather_than_taking_either_half() {
        // The whole point of the Kales-Zaverucha bound. If attacking only the
        // second challenge were optimal, the cost would be `tau * log2(N)`; if
        // only the first, it would be `-log2(p^tau)`. The real cost is below
        // both, because the forger splits.
        let sd = SDITH_L1_GF256;
        let mpc = MpcParams {
            parties: 256,
            points: 3,
            repetitions: 17,
        };
        let actual = forgery_bits(sd, mpc);

        let second_only = 8.0 * 17.0;
        let first_only = -log2_false_positive(sd, 3) * 17.0;
        assert!(
            actual < second_only,
            "{actual} should be below {second_only}"
        );
        assert!(actual < first_only, "{actual} should be below {first_only}");
    }

    #[test]
    fn more_parties_let_the_repetitions_fall() {
        let sd = SDITH_L1_GF256;
        let mut previous = usize::MAX;
        for parties in [4usize, 16, 64, 256] {
            let needed = minimal_repetitions(sd, parties, 3, 128, 256).expect("a count exists");
            assert!(
                needed < previous,
                "{parties} parties needs {needed}, not fewer than {previous}"
            );
            previous = needed;
        }
    }

    #[test]
    fn the_naive_count_becomes_correct_once_grinding_is_hopeless() {
        // The shape of the trade, and it is not what the first draft of this
        // test guessed. More evaluation points do not stop mattering at three;
        // they stop mattering once grinding even a single repetition's MPC
        // check costs more than the whole forgery.
        //
        // At `t = 3` the check is 2^-71.2 per repetition, so grinding one costs
        // about 2^67, cheaper than the 2^128 the party guesses would cost, so
        // the forger does it and `tau` has to rise to 17 to compensate.
        //
        // At `t = 10` the check is 2^-237, grinding one is hopeless, and the
        // forger is reduced to guessing parties. Then and only then is the
        // naive `lambda / log2(N)` the right count, and it is: 16.
        let sd = SDITH_L1_GF256;
        let at_one = minimal_repetitions(sd, 256, 1, 128, 256).expect("exists");
        let at_three = minimal_repetitions(sd, 256, 3, 128, 256).expect("exists");
        let at_ten = minimal_repetitions(sd, 256, 10, 128, 256).expect("exists");

        assert!(at_one > at_three, "{at_one} against {at_three}");
        assert_eq!(at_three, 17);
        assert_eq!(at_ten, 16, "the naive count, once grinding is pointless");
        assert_eq!(at_ten, 128 / 8);

        // Which means the specification's `t = 3` is not a soundness choice but
        // a size one: a tenth point would save a repetition, and a repetition
        // costs far more bytes than seven more evaluations do. The parameters
        // sit on the cheaper side of that trade and this test is where the
        // trade is written down.
        assert!(
            at_three == at_ten + 1,
            "three points costs exactly one extra repetition"
        );
    }

    #[test]
    fn the_tail_probability_is_a_probability() {
        // The binomial tail underpins the first term, and a sign error in it
        // would make the whole bound meaningless while still producing a
        // plausible-looking number.
        let log2_p = -2.0; // p = 1/4
        assert_eq!(log2_tail(5, 0, log2_p), 0.0, "at least zero always happens");
        assert!(log2_tail(5, 6, log2_p).is_infinite());

        // Monotone decreasing in the threshold.
        let mut previous = 0.0f64;
        for at_least in 1..=5 {
            let value = log2_tail(5, at_least, log2_p);
            assert!(value < previous, "{at_least}: {value} against {previous}");
            previous = value;
        }

        // All five succeeding is p^5 exactly.
        assert!((log2_tail(5, 5, log2_p) - 5.0 * log2_p).abs() < 1e-9);
    }

    #[test]
    fn a_tiny_instance_still_produces_a_sane_bound() {
        // The test parameters are not secure and the bound should say so
        // rather than divide by zero or return a nonsense figure.
        let bits = forgery_bits(
            TEST_PLAIN,
            MpcParams {
                parties: 4,
                points: 1,
                repetitions: 2,
            },
        );
        assert!(bits > 0.0 && bits < 20.0, "got {bits}");
    }
}
