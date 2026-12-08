//! Protocol parameters, derived rather than tabulated.
//!
//! One run of the ZKBoo protocol is convincing only to a point. The prover
//! commits to three views; the verifier opens one of three adjacent pairs. A
//! prover who does not know a witness must produce at least one pair that is
//! mutually inconsistent, and the verifier picks the offending pair with
//! probability at least 1/3. So a single run has soundness error 2/3, and the
//! protocol is repeated until that number is negligible.
//!
//! Everything else in the proof gets multiplied by the repetition count, which
//! makes it the most consequential number in the phase. It is computed from the
//! soundness expression here, and the tests check the defining property rather
//! than restating the formula: `tau` repetitions suffice and `tau - 1` do not.

/// Parties in the decomposition.
pub const PARTIES: usize = 3;

/// Views opened per repetition. Each opening reveals an adjacent pair, because
/// the AND rule lets party `i`'s computation be checked exactly when the views
/// of `i` and `i + 1` are both available.
pub const OPENED_VIEWS: usize = 2;

/// Distinct challenges per repetition: one per adjacent pair, hence one per
/// party.
pub const CHALLENGES: u32 = PARTIES as u32;

/// Soundness error of a single run, as a fraction.
pub const SINGLE_RUN_ERROR: (u32, u32) = (2, 3);

/// Repetitions needed to reach `lambda` bits of soundness.
///
/// From `(2/3)^tau <= 2^-lambda`, so `tau >= lambda / log2(3/2)`. At 128 bits
/// this is 219.
pub fn repetitions(lambda: u32) -> u32 {
    let (num, den) = SINGLE_RUN_ERROR;
    let bits_per_run = -(f64::from(num) / f64::from(den)).log2();
    (f64::from(lambda) / bits_per_run).ceil() as u32
}

/// Bits of soundness actually delivered by `tau` repetitions.
///
/// Not the inverse of [`repetitions`]: the repetition count is rounded up, so
/// this is usually slightly above the requested level. Phase 3 will care about
/// the difference, because there the parameter search trades that slack against
/// proof size.
pub fn soundness_bits(repetitions: u32) -> f64 {
    let (num, den) = SINGLE_RUN_ERROR;
    let bits_per_run = -(f64::from(num) / f64::from(den)).log2();
    bits_per_run * f64::from(repetitions)
}

/// A checked parameter set for one proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters {
    lambda: u32,
    repetitions: u32,
}

impl Parameters {
    /// Parameters for a target security level.
    pub fn new(lambda: u32) -> Self {
        assert!(lambda > 0, "security level must be positive");
        Parameters {
            lambda,
            repetitions: repetitions(lambda),
        }
    }

    /// Parameters with an explicit repetition count.
    ///
    /// Panics if the count does not reach the requested level. A proof system
    /// that quietly accepts underparameterisation is worse than one that will
    /// not run: the output still looks like a proof.
    pub fn with_repetitions(lambda: u32, repetitions: u32) -> Self {
        assert!(
            soundness_bits(repetitions) >= f64::from(lambda),
            "{repetitions} repetitions give {:.1} bits, short of the requested {lambda}",
            soundness_bits(repetitions)
        );
        Parameters {
            lambda,
            repetitions,
        }
    }

    pub fn lambda(&self) -> u32 {
        self.lambda
    }

    pub fn repetitions(&self) -> u32 {
        self.repetitions
    }

    /// Bits of soundness actually delivered, at least `lambda`.
    pub fn delivered_bits(&self) -> f64 {
        soundness_bits(self.repetitions)
    }
}

impl Default for Parameters {
    /// The 128-bit level, which is what everything in this project targets
    /// unless it says otherwise.
    fn default() -> Self {
        Parameters::new(128)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn error_after(runs: u32) -> f64 {
        let (num, den) = SINGLE_RUN_ERROR;
        (f64::from(num) / f64::from(den)).powi(runs as i32)
    }

    #[test]
    fn repetition_count_is_minimal_at_every_level() {
        for lambda in [40u32, 64, 80, 128, 192, 256] {
            let tau = repetitions(lambda);
            let target = 2.0f64.powi(-(lambda as i32));
            assert!(
                error_after(tau) <= target,
                "tau too small at lambda={lambda}"
            );
            assert!(
                error_after(tau - 1) > target,
                "tau not minimal at lambda={lambda}"
            );
        }
    }

    #[test]
    fn the_headline_number_is_219() {
        // Quoted in the README and in the Phase 0 checkpoint. If this moves,
        // both are wrong.
        assert_eq!(repetitions(128), 219);
    }

    #[test]
    fn delivered_soundness_meets_or_exceeds_the_request() {
        for lambda in [40u32, 64, 80, 128, 192, 256] {
            let p = Parameters::new(lambda);
            assert!(p.delivered_bits() >= f64::from(lambda));
            // Rounding up one run can never overshoot by a whole run.
            assert!(p.delivered_bits() - f64::from(lambda) < 0.585);
        }
    }

    #[test]
    fn explicit_repetitions_are_accepted_when_sufficient() {
        let p = Parameters::with_repetitions(128, 219);
        assert_eq!(p.repetitions(), 219);
        let generous = Parameters::with_repetitions(128, 300);
        assert!(generous.delivered_bits() > 128.0);
    }

    #[test]
    #[should_panic(expected = "short of the requested")]
    fn underparameterisation_is_refused() {
        Parameters::with_repetitions(128, 218);
    }

    #[test]
    fn repetitions_grow_linearly_in_the_security_level() {
        // Soundness is exponential in the repetition count, so the count itself
        // is linear in the bit level. Doubling lambda doubles the work.
        assert_eq!(repetitions(256), 2 * repetitions(128));
    }
}
