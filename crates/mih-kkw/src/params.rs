//! Parameters, and the search that picks them.
//!
//! Phases 1 and 2 had one knob. A run of ZKBoo catches a cheating prover with
//! probability 1/3, so the repetition count followed from the security level by
//! a division and there was nothing to choose.
//!
//! KKW has three, and they trade against each other. The prover prepares `M`
//! preprocessing instances; the verifier opens `M - tau` of them to check and
//! has the remaining `tau` executed online, each with `N` simulated parties of
//! which all but one are opened. A cheating prover has to survive both phases,
//! and the two are not independent: preparing fewer honest instances makes the
//! cut-and-choose more likely to catch it but leaves more online executions it
//! can control.
//!
//! # The soundness expression
//!
//! Say a cheating prover prepares `k` of the `M` instances honestly and botches
//! the rest. It passes the cut-and-choose only if every instance the verifier
//! opens is one of the honest `k`. The botched instances then all land in the
//! online set, where their broken preprocessing lets the prover cheat for free.
//! The honest instances that also landed there do not, so it must guess the
//! unopened party in each of those `k - (M - tau)` executions:
//!
//! ```text
//! eps(M, N, tau) = max        C(k, M - tau)
//!                  k      ---------------------------
//!                         C(M, M - tau) * N^(k-M+tau)
//! ```
//!
//! The maximum matters, and it is where the two phases pull against each other.
//! Botching more instances means fewer guesses but a worse chance of surviving
//! the opening. The prover picks the `k` that suits it, so the bound assumes it
//! did, and for every published parameter set that `k` lies strictly inside the
//! range rather than at either end.
//!
//! The tests check this against all six parameter sets the paper publishes,
//! which is the only way to be sure the expression was transcribed rather than
//! invented. They reproduce to within a tenth of a bit.
//!
//! # Why a search rather than a table
//!
//! Many `(N, M, tau)` reach a given level and they differ in proof size by more
//! than a factor of two. More parties mean a smaller chance of guessing the
//! unopened one, hence fewer online executions; but each execution then costs
//! more to open. Where the optimum sits depends on the circuit, because the
//! per-execution cost is dominated by the AND count while the preprocessing
//! cost is not. So the parameters are searched per circuit, against a size
//! model, rather than looked up.
//!
//! What the search does *not* weigh is time, and the omission is deliberate
//! rather than forgotten: see [`search`] for the measured trade and why the
//! caller is the one to resolve it.

use mih_circuit::Circuit;

/// Smallest party count worth considering.
///
/// Two parties would make the online phase a two-party protocol whose unopened
/// party is guessed with probability 1/2, which is worse than ZKBoo for more
/// work. The paper's own table starts at four.
pub const MIN_PARTIES: usize = 4;

/// Soundness error of a KKW instance, as a probability.
///
/// Returns the error and the `k` that attains it, because the attaining `k` is
/// the cheating strategy the bound is protecting against and is worth being
/// able to look at.
pub fn soundness_error(parties: usize, instances: usize, online: usize) -> (f64, usize) {
    assert!(parties >= 2, "a party count below two is not a protocol");
    assert!(
        online <= instances,
        "cannot run {online} online executions out of {instances} instances"
    );
    let opened = instances - online;
    let mut worst = 0.0f64;
    let mut worst_k = opened;
    for k in opened..=instances {
        // C(k, opened) / C(instances, opened), in logarithms to survive the
        // factorials: M runs into the hundreds and C(916, 896) overflows f64
        // long before it is divided by anything.
        let log_ratio = ln_binomial(k, opened) - ln_binomial(instances, opened);
        let log_guess = ((k - opened) as f64) * (parties as f64).ln();
        let value = (log_ratio - log_guess).exp();
        if value > worst {
            worst = value;
            worst_k = k;
        }
    }
    (worst, worst_k)
}

/// Bits of soundness delivered, which is what a caller usually wants.
pub fn soundness_bits(parties: usize, instances: usize, online: usize) -> f64 {
    let (error, _) = soundness_error(parties, instances, online);
    if error <= 0.0 {
        f64::INFINITY
    } else {
        -error.log2()
    }
}

/// Natural logarithm of `C(n, k)`.
///
/// Computed in logarithms throughout because the binomials here are enormous
/// and their ratio is tiny. Evaluating them directly overflows, and the
/// overflow would be silent: `inf / inf` is a NaN that compares false against
/// every threshold, so a parameter set would be reported as insufficient rather
/// than as uncomputable.
fn ln_binomial(n: usize, k: usize) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    ln_factorial(n) - ln_factorial(k) - ln_factorial(n - k)
}

/// Largest argument the log-factorial table covers.
///
/// The search sweeps `M` to a few thousand, so this is generous. Above it the
/// fallback sums directly, which is correct but slow; nothing in this crate
/// reaches that far.
const LN_FACTORIAL_TABLE: usize = 8192;

/// `ln(n!)`, from a table of prefix sums.
///
/// It was a plain summation at first, which is exact and obviously right and
/// made the module's tests take a minute: the search evaluates the soundness
/// expression hundreds of thousands of times, each evaluation calls this three
/// times per candidate `k`, and each call summed from scratch. The table makes
/// it a subtraction.
///
/// Summation rather than a Stirling or Lanczos approximation, because `n` is
/// bounded and an exact sum removes a source of doubt from numbers the whole
/// phase is measured against. It is just summed once.
fn ln_factorial(n: usize) -> f64 {
    use std::sync::OnceLock;
    static TABLE: OnceLock<Vec<f64>> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut table = Vec::with_capacity(LN_FACTORIAL_TABLE + 1);
        let mut acc = 0.0f64;
        table.push(acc);
        for i in 1..=LN_FACTORIAL_TABLE {
            acc += (i as f64).ln();
            table.push(acc);
        }
        table
    });
    match table.get(n) {
        Some(value) => *value,
        None => (2..=n).map(|i| (i as f64).ln()).sum(),
    }
}

/// The smallest `tau` that reaches `lambda` bits for a given `N` and `M`.
///
/// `None` when no `tau <= M` suffices, which happens when `M` is too small for
/// the party count.
pub fn minimal_online(parties: usize, instances: usize, lambda: u32) -> Option<usize> {
    // A linear scan, and the first attempt at a binary search is worth
    // recording because the reasoning behind it was wrong.
    //
    // Soundness is monotone increasing in tau only up to about M / 2. Past
    // that it falls away, and at tau = M it is zero bits: nothing is opened, so
    // the cut-and-choose checks nothing and a prover whose preprocessing is
    // entirely botched wins outright. A binary search over [1, M] assumes a
    // shape the function does not have.
    //
    // The scan is correct because it starts at one and stops at the first
    // success, which is inside the rising part for any useful level, and it is
    // cheap because the log-factorials are tabled.
    let target = f64::from(lambda);
    (1..=instances).find(|&online| soundness_bits(parties, instances, online) >= target)
}

/// A checked KKW parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parameters {
    lambda: u32,
    parties: usize,
    instances: usize,
    online: usize,
}

impl Parameters {
    /// Build a parameter set, refusing one that does not reach `lambda`.
    ///
    /// Refusing rather than warning, for the reason Phase 1 gave: a proof
    /// system that quietly accepts underparameterisation is worse than one that
    /// will not run, because its output still looks like a proof.
    pub fn new(lambda: u32, parties: usize, instances: usize, online: usize) -> Self {
        assert!(parties >= 2, "a party count below two is not a protocol");
        assert!(online >= 1, "at least one online execution is needed");
        assert!(
            online <= instances,
            "cannot run {online} online executions out of {instances} instances"
        );
        let delivered = soundness_bits(parties, instances, online);
        assert!(
            delivered >= f64::from(lambda),
            "N={parties}, M={instances}, tau={online} gives {delivered:.1} bits, \
             short of the requested {lambda}"
        );
        Parameters {
            lambda,
            parties,
            instances,
            online,
        }
    }

    pub fn lambda(&self) -> u32 {
        self.lambda
    }

    /// `N`: simulated parties per online execution, all but one opened.
    pub fn parties(&self) -> usize {
        self.parties
    }

    /// `M`: preprocessing instances prepared.
    pub fn instances(&self) -> usize {
        self.instances
    }

    /// `tau`: instances executed online. The rest are opened and checked.
    pub fn online(&self) -> usize {
        self.online
    }

    /// `M - tau`: instances opened in the cut-and-choose.
    pub fn opened(&self) -> usize {
        self.instances - self.online
    }

    /// Parties opened per online execution, which is all but one.
    pub fn opened_parties(&self) -> usize {
        self.parties - 1
    }

    pub fn delivered_bits(&self) -> f64 {
        soundness_bits(self.parties, self.instances, self.online)
    }
}

impl core::fmt::Display for Parameters {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "N={} M={} tau={} ({:.1} bits)",
            self.parties,
            self.instances,
            self.online,
            self.delivered_bits()
        )
    }
}

/// A rough proof-size model, used to rank candidate parameter sets.
///
/// Rough on purpose, and it must not be mistaken for the real accounting. It
/// exists to compare candidates against each other, where a consistent bias
/// cancels out. The authoritative size is the length of an encoded proof, which
/// arrives with the proof module; Phase 2 learned the hard way what happens
/// when a modelled figure is reported as if it were measured.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeModel {
    pub and_gates: usize,
    pub input_bits: usize,
    pub output_bits: usize,
    /// Bytes per committed seed or hash.
    pub security_bytes: usize,
}

impl SizeModel {
    pub fn of(circuit: &Circuit) -> Self {
        SizeModel {
            and_gates: circuit.and_gates() as usize,
            input_bits: circuit.arity() as usize,
            output_bits: circuit.outputs().len(),
            security_bytes: 32,
        }
    }

    /// Estimated *mean* proof size in bytes under `parameters`.
    ///
    /// Mean, not size: a proof's length is not fixed by its parameters, and it
    /// varies for two independent reasons.
    ///
    /// The last party's `aux` travels only when the challenge does not seal
    /// that party, so the count of `aux` blocks is a draw around
    /// `tau * (N - 1) / N`, each block one bit per AND gate. And the
    /// cut-and-choose tree's cover is minimal for the subset the challenge
    /// picked, which takes a different number of nodes depending on *which*
    /// instances were picked rather than only how many: a subset that clusters
    /// is cheaper to cover than one that scatters.
    ///
    /// The second one was missed when this was first written. Phase 3 measured
    /// the spread on SHA-256 at `N = 16, M = 352` — 199,958 to 208,375 bytes
    /// across seven seeds — and attributed all of it to `aux`. Phase 4's
    /// known-answer vectors are three signatures whose lengths span 128 bytes,
    /// which is not a multiple of the 75-byte `aux` block, and measuring the
    /// components found the tree moving as well.
    ///
    /// Either way the conclusion stands and is only reinforced: two candidates
    /// within a few KB of each other are not ordered by this function, and
    /// neither are they ordered by measuring one proof of each.
    ///
    /// The terms, in the order they dominate for a circuit the size of SHA-256:
    ///
    /// - one bit per AND gate per online execution, the sealed party's
    ///   broadcast, which cannot be derived from anything;
    /// - the correction bits of the last party's preprocessing share, one per
    ///   AND gate, needed whenever the last party is among the opened, which is
    ///   all but one time in `N`;
    /// - the masked input, one bit per input bit per online execution;
    /// - the online commitment of every *opened* instance, `M - tau` of them.
    ///   This one was missing from the first version of the model and its
    ///   absence inverted the answer: it grows with `M` while everything else
    ///   shrinks, so without it the search kept recommending a larger `M` than
    ///   the encoded proof actually likes. Measuring a real proof is what
    ///   found it.
    /// - a seed tree per online execution, revealing `N - 1` of `N` leaves,
    ///   which costs about `log2(N)` internal nodes;
    /// - the seed tree over the `M` instances, revealing `M - tau` of them,
    ///   about `tau * log2(M / tau)` nodes;
    /// - two commitments per online execution, the sealed party's
    ///   preprocessing and online ones;
    /// - the sealed party's output share per online execution, and the
    ///   challenge and statement once each.
    ///
    /// What is left out is framing: the length prefixes the encoding puts
    /// around its variable-length parts. That is an encoding cost rather than a
    /// protocol cost, it is about 0.6% of a proof, and leaving it out keeps the
    /// modelled column honestly separate from the measured one. The two columns
    /// in `mih-wall` are what check the rest.
    pub fn estimate(&self, parameters: &Parameters) -> usize {
        let tau = parameters.online();
        let n = parameters.parties();
        let kappa = self.security_bytes;

        let broadcast = tau * bytes_for_bits(self.and_gates);
        // The last party's aux travels unless it is the unopened one.
        let aux_runs = (tau * (n - 1) + n - 1) / n;
        let aux = aux_runs * bytes_for_bits(self.and_gates);
        let masked_input = tau * bytes_for_bits(self.input_bits);
        let party_trees = tau * log2_ceil(n) * kappa;
        let instance_tree = tau * log2_ceil(parameters.instances().div_ceil(tau.max(1))) * kappa;
        let commitments = 2 * tau * kappa;
        let opened_online = parameters.opened() * kappa;
        let output_shares = tau * bytes_for_bits(self.output_bits);
        let fixed = kappa + bytes_for_bits(self.output_bits);

        broadcast
            + aux
            + masked_input
            + party_trees
            + instance_tree
            + commitments
            + opened_online
            + output_shares
            + fixed
    }
}

fn bytes_for_bits(bits: usize) -> usize {
    bits.div_ceil(8)
}

fn log2_ceil(value: usize) -> usize {
    if value <= 1 {
        0
    } else {
        usize::BITS as usize - (value - 1).leading_zeros() as usize
    }
}

/// One candidate from a search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub parameters: Parameters,
    pub estimated_bytes: usize,
}

/// Search for the size-optimal parameters for one circuit at one security
/// level.
///
/// `max_parties` bounds the search, and the bound is not a formality.
///
/// This ranks candidates by size and by nothing else, and the prover's time
/// grows with `N * M` in two places rather than one. Both sides generate or
/// check all `M` preprocessing instances, and the prover additionally runs the
/// *online* phase for all `M`, because the non-interactive form draws both
/// challenges from a single hash and so needs every online transcript fixed
/// first. Only the verifier gets away with `tau` replays.
///
/// Measured on SHA-256, the trade is sharp: `N = 4, M = 218` proves in about
/// 0.8 seconds and gives 340 KB, while `N = 16, M = 352` gives 203 KB and takes
/// about 4.3 seconds. So the smallest proof is frequently not the one to want,
/// and the caller says how far up to look rather than having a limit chosen for
/// it here.
pub fn search(model: &SizeModel, lambda: u32, max_parties: usize) -> Vec<Candidate> {
    let mut candidates = Vec::new();
    let mut parties = MIN_PARTIES;
    while parties <= max_parties {
        if let Some(candidate) = best_for_parties(model, lambda, parties) {
            candidates.push(candidate);
        }
        parties *= 2;
    }
    candidates.sort_by_key(|c| c.estimated_bytes);
    candidates
}

/// The best `(M, tau)` for a fixed party count.
///
/// `M` is swept and the minimal `tau` taken for each. Raising `M` lets `tau`
/// fall, which is the trade the search is here to resolve: fewer online
/// executions is the dominant saving, and the growing instance tree is the
/// price. The sweep stops once raising `M` has not helped for a while, since
/// the curve has one minimum and flattens after it.
pub fn best_for_parties(model: &SizeModel, lambda: u32, parties: usize) -> Option<Candidate> {
    let mut best: Option<Candidate> = None;
    let mut since_improvement = 0usize;
    for instances in 1..=4096usize {
        let Some(online) = minimal_online(parties, instances, lambda) else {
            continue;
        };
        let parameters = Parameters::new(lambda, parties, instances, online);
        let estimated_bytes = model.estimate(&parameters);
        let candidate = Candidate {
            parameters,
            estimated_bytes,
        };
        match &best {
            Some(current) if current.estimated_bytes <= estimated_bytes => {
                since_improvement += 1;
                if since_improvement > 256 {
                    break;
                }
            }
            _ => {
                best = Some(candidate);
                since_improvement = 0;
            }
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The six sets published in Table 1 of the paper, at 128-bit security.
    const PUBLISHED: [(usize, usize, usize); 6] = [
        (4, 218, 65),
        (8, 252, 44),
        (16, 352, 33),
        (32, 462, 27),
        (64, 631, 23),
        (128, 916, 20),
    ];

    #[test]
    fn the_expression_reproduces_every_published_parameter_set() {
        // The one test that says the formula was transcribed and not invented.
        // If this fails, nothing else in the phase means anything.
        for (parties, instances, online) in PUBLISHED {
            let bits = soundness_bits(parties, instances, online);
            assert!(
                (bits - 128.0).abs() < 0.2,
                "N={parties} M={instances} tau={online} gave {bits:.2} bits, expected ~128"
            );
        }
    }

    #[test]
    fn every_published_set_is_minimal_in_tau() {
        // They are not merely sufficient, they are the smallest tau that works.
        // That is a much sharper claim and it holds for all six.
        for (parties, instances, online) in PUBLISHED {
            assert_eq!(
                minimal_online(parties, instances, 128),
                Some(online),
                "N={parties} M={instances}"
            );
        }
    }

    #[test]
    fn the_attaining_k_is_an_interior_strategy() {
        // Worth looking at rather than hiding behind the max. For every
        // published set the worst case sits strictly inside the range, so a
        // bound that only checked the endpoints would be wrong.
        for (parties, instances, online) in PUBLISHED {
            let (_, k) = soundness_error(parties, instances, online);
            let opened = instances - online;
            assert!(
                k > opened && k < instances,
                "N={parties}: worst k was {k}, at the edge of [{opened}, {instances}]"
            );
        }
    }

    #[test]
    fn soundness_rises_then_falls_in_tau() {
        // The shape of the curve, and the reason minimal_online scans rather
        // than bisects. An earlier version of this test swept tau only to 40,
        // saw a monotone rise, and licensed a binary search over the whole
        // range. The rise is real and local; the global shape is a hump.
        for parties in [4usize, 16, 64] {
            let instances = 352;
            let values: Vec<f64> = (1..=instances)
                .map(|online| soundness_bits(parties, instances, online))
                .collect();
            let peak = values
                .iter()
                .enumerate()
                .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
                .unwrap()
                .0;
            assert!(
                peak > instances / 4 && peak < 3 * instances / 4,
                "N={parties}: the peak sat at tau={} of {instances}",
                peak + 1
            );
            // Rising up to the peak.
            for pair in values[..=peak].windows(2) {
                assert!(
                    pair[1] >= pair[0] - 1e-9,
                    "N={parties}: a dip before the peak"
                );
            }
            // And falling away after it, far enough to matter.
            assert!(
                values[instances - 1] < values[peak] / 2.0,
                "N={parties}: tau=M should be far below the peak"
            );
        }
    }

    #[test]
    fn running_everything_online_proves_nothing() {
        // The degenerate end of that curve, and the reason it is not an
        // oddity of the arithmetic. With tau = M the verifier opens no
        // preprocessing instance at all, so a prover whose preprocessing is
        // entirely botched never has to guess anything. Zero bits is the
        // correct answer, and Parameters::new has to refuse it.
        for parties in [4usize, 16, 64] {
            let bits = soundness_bits(parties, 352, 352);
            assert!(
                bits.abs() < 1e-9,
                "N={parties} gave {bits} bits, expected zero"
            );
        }
        assert!(std::panic::catch_unwind(|| Parameters::new(128, 16, 352, 352)).is_err());
    }

    #[test]
    fn the_sufficient_range_of_tau_is_an_interval_inside_the_curve() {
        // What the hump means in practice: for a given N and M there is a
        // window of workable tau, not a half-line. minimal_online returns its
        // lower edge, which is the one worth having since tau drives both proof
        // size and prover work.
        let (parties, instances) = (16usize, 352usize);
        let sufficient: Vec<usize> = (1..=instances)
            .filter(|&online| soundness_bits(parties, instances, online) >= 128.0)
            .collect();
        assert_eq!(sufficient.first(), Some(&33));
        assert!(
            *sufficient.last().unwrap() < instances,
            "the window must close before tau = M"
        );
        // And it really is contiguous.
        for pair in sufficient.windows(2) {
            assert_eq!(pair[1], pair[0] + 1);
        }
        assert_eq!(minimal_online(parties, instances, 128), Some(33));
    }

    #[test]
    fn more_parties_let_tau_fall() {
        // The trade the search exists to resolve, stated as a property.
        let instances = 500;
        let mut previous = usize::MAX;
        for parties in [4usize, 8, 16, 32, 64, 128] {
            let online = minimal_online(parties, instances, 128).unwrap();
            assert!(
                online <= previous,
                "N={parties} needed tau={online}, more than the {previous} of half as many parties"
            );
            previous = online;
        }
    }

    #[test]
    fn the_logarithmic_arithmetic_survives_the_published_sizes() {
        // C(916, 896) is about 10^44 and the direct ratio overflows f64 at
        // these sizes. The guard is that the result is a real number in (0, 1),
        // not a NaN that would compare false against every threshold and be
        // reported as "insufficient".
        let (error, _) = soundness_error(128, 916, 20);
        assert!(error.is_finite() && error > 0.0 && error < 1.0, "{error}");
        assert!(soundness_bits(128, 916, 20).is_finite());
    }

    #[test]
    fn parameters_refuse_to_be_underparameterised() {
        for (parties, instances, online) in PUBLISHED {
            Parameters::new(128, parties, instances, online);
        }
        let refused = std::panic::catch_unwind(|| Parameters::new(128, 16, 352, 32));
        assert!(refused.is_err(), "tau one below minimal must be refused");
    }

    #[test]
    fn a_parameter_set_reports_its_own_shape() {
        let p = Parameters::new(128, 16, 352, 33);
        assert_eq!(p.parties(), 16);
        assert_eq!(p.instances(), 352);
        assert_eq!(p.online(), 33);
        assert_eq!(p.opened(), 319);
        assert_eq!(p.opened_parties(), 15);
        assert!(p.delivered_bits() >= 128.0);
    }

    #[test]
    fn the_search_finds_sets_that_actually_reach_the_level() {
        // A search that returned an attractive but insufficient candidate would
        // be the worst possible bug here, so it gets its own test.
        let model = SizeModel {
            and_gates: 22_296,
            input_bits: 512,
            output_bits: 256,
            security_bytes: 32,
        };
        let candidates = search(&model, 128, 128);
        assert!(!candidates.is_empty());
        for candidate in &candidates {
            assert!(candidate.parameters.delivered_bits() >= 128.0);
        }
    }

    #[test]
    fn the_search_is_ordered_by_estimated_size() {
        let model = SizeModel {
            and_gates: 22_296,
            input_bits: 512,
            output_bits: 256,
            security_bytes: 32,
        };
        let candidates = search(&model, 128, 128);
        for pair in candidates.windows(2) {
            assert!(pair[0].estimated_bytes <= pair[1].estimated_bytes);
        }
    }

    #[test]
    fn the_search_beats_the_published_sets_or_matches_them() {
        // The published sets are not circuit-specific, so a per-circuit search
        // should do at least as well. If it did worse, the search or the model
        // would be wrong.
        let model = SizeModel {
            and_gates: 22_296,
            input_bits: 512,
            output_bits: 256,
            security_bytes: 32,
        };
        let best = search(&model, 128, 128)[0];
        for (parties, instances, online) in PUBLISHED {
            let published = Parameters::new(128, parties, instances, online);
            assert!(
                best.estimated_bytes <= model.estimate(&published),
                "the search's {} lost to the published {published}",
                best.estimated_bytes
            );
        }
    }

    #[test]
    fn which_term_dominates_depends_on_the_circuit() {
        // The sharpest argument for searching per circuit, and it only became
        // visible once the opened instances' online commitments were in the
        // model.
        //
        // For a circuit the size of SHA-256 the AND term runs away with the
        // proof, as it did in every earlier phase. For one the size of LowMC it
        // does not: `(M - tau)` commitments of 32 bytes is a cost that does not
        // care how small the circuit is, and at 600 AND gates it is the larger
        // half. A parameter set chosen for one is the wrong set for the other.
        let p = Parameters::new(128, 16, 352, 33);
        let fixed = p.opened() * 32;

        let large = SizeModel {
            and_gates: 22_296,
            input_bits: 512,
            output_bits: 256,
            security_bytes: 32,
        };
        let and_term = 2 * p.online() * 22_296usize.div_ceil(8);
        assert!(
            and_term > 4 * fixed,
            "for SHA-256 the AND term should dominate: {and_term} against {fixed}"
        );
        assert!(large.estimate(&p) > and_term);

        let small = SizeModel {
            and_gates: 600,
            input_bits: 128,
            output_bits: 256,
            security_bytes: 32,
        };
        let small_and_term = 2 * p.online() * 600usize.div_ceil(8);
        assert!(
            fixed > 2 * small_and_term,
            "for LowMC the instance count should dominate: {fixed} against {small_and_term}"
        );
        assert!(small.estimate(&p) > fixed);
    }

    #[test]
    fn log2_ceil_is_what_a_tree_costs() {
        assert_eq!(log2_ceil(1), 0);
        assert_eq!(log2_ceil(2), 1);
        assert_eq!(log2_ceil(3), 2);
        assert_eq!(log2_ceil(4), 2);
        assert_eq!(log2_ceil(16), 4);
        assert_eq!(log2_ceil(17), 5);
    }

    #[test]
    fn higher_security_costs_more_online_executions() {
        for parties in [4usize, 16, 64] {
            let at_128 = minimal_online(parties, 631, 128).unwrap();
            let at_80 = minimal_online(parties, 631, 80).unwrap();
            assert!(at_80 < at_128, "N={parties}: {at_80} vs {at_128}");
        }
    }
}
