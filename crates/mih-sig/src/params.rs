//! Parameter sets, and the one choice this phase makes that the earlier ones
//! did not have to.
//!
//! Every phase so far has ranked parameters by proof size alone. A signature
//! cannot: it is produced on demand, often on a machine that has other things
//! to do, and a scheme that signs in six seconds is not a scheme however small
//! its signatures are. Phase 3 recorded that the prover's cost grows with
//! `N * M` twice over and left the resolution to the caller. This module is
//! that caller.
//!
//! The measurement, for LowMC 128/128/10/20 at 128 bits, with `(M, tau)`
//! searched for each party count:
//!
//! ```text
//!     N     M  tau     bytes       sign     verify
//!     4   206   66     29211      1.03s      0.38s
//!     8   187   49     25397      1.33s      0.52s
//!    16   172   44     24785      2.53s      0.73s
//!    32   240   33     23812      6.30s      1.38s
//!    64   246   31     24329     13.20s      2.20s
//! ```
//!
//! Two things in that table decide the choice.
//!
//! The size spread is 23% and the time spread is a factor of thirteen. Going
//! from `N = 8` to `N = 32` buys 6% of the signature back and costs 4.7x the
//! signing time. Going from `N = 4` to `N = 8` costs 29% of the time and saves
//! 15% of the size. So `N = 8` is where the two curves stop arguing, and it is
//! what [`for_level`] returns.
//!
//! And the size minimum is interior: `N = 64` produces a *larger* signature
//! than `N = 32`. SHA-256's did not — there the estimate fell all the way to
//! the search bound. The difference is that the per-execution cost scales with
//! the AND count, LowMC has 600 of them, and at that circuit size the terms
//! that grow with `M` are the ones that matter. A scheme that picked the
//! largest `N` it could afford on the strength of the SHA-256 curve would be
//! choosing the wrong end of this one.
//!
//! None of these are usable signing times. The bottleneck is not the protocol:
//! LowMC L1 is 600 AND gates inside 336,072 total gates, and the online phase
//! walks every one of them, per party, per instance. Real implementations
//! bitslice the linear layers into word-wide matrix products and spend nothing
//! on the XOR gates. That is a circuit-evaluator problem, it is recorded here
//! as the reason the timings look the way they do, and it is not fixed in this
//! phase.

use mih_circuit::Circuit;
use mih_kkw::params::{best_for_parties, search, Candidate, Parameters, SizeModel};
use mih_sym::lowmc::{LowMcInstance, LowMcParams, PICNIC_L1, PICNIC_L5};

/// Security level of a parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// 128-bit, over LowMC 128/128/10/20.
    L1,
    /// 256-bit, over LowMC 256/256/10/38.
    ///
    /// Defined and checked, but slow enough to be impractical here: one
    /// signature at `N = 4` measured 34.3 seconds to produce and 13.8 to
    /// verify, over a circuit of 2,522,243 gates. The parameter arithmetic is
    /// the same as L1's and is tested; the scheme is not exercised at this
    /// level outside one ignored test.
    L5,
}

impl Level {
    /// Soundness and preimage security in bits.
    pub fn lambda(self) -> u32 {
        match self {
            Level::L1 => 128,
            Level::L5 => 256,
        }
    }

    /// The LowMC instance this level is built on.
    pub fn lowmc(self) -> LowMcParams {
        match self {
            Level::L1 => PICNIC_L1,
            Level::L5 => PICNIC_L5,
        }
    }

    /// Party count, chosen as the module documentation describes.
    pub fn parties(self) -> usize {
        8
    }

    /// Seed for the LowMC matrices of this level.
    ///
    /// These are public parameters, not secrets: the matrices are part of the
    /// scheme and every verifier regenerates them. A seed stands in for the
    /// published constants a real scheme would ship, which keeps the matrices
    /// reproducible without carrying several hundred kilobytes of them in the
    /// repository. The consequence is that this scheme interoperates with
    /// nothing, which it was never going to do anyway.
    pub fn instance_seed(self) -> [u8; 32] {
        match self {
            Level::L1 => *b"mih/sig/lowmc/L1 public instance",
            Level::L5 => *b"mih/sig/lowmc/L5 public instance",
        }
    }

    /// The fixed public plaintext block the one-way function evaluates at.
    ///
    /// The signing key is a LowMC key and the public key is that key applied to
    /// this block, so the block has to be fixed and public for the statement to
    /// mean anything. Its contents are arbitrary; what matters is that signer
    /// and verifier agree, and that it is not secret.
    pub fn plaintext(self) -> Vec<bool> {
        let n = self.lowmc().n;
        (0..n).map(|i| i % 7 == 0 || i % 11 == 3).collect()
    }
}

/// A complete parameter set: the one-way function and the proof system over it.
#[derive(Clone, Debug)]
pub struct SignatureParams {
    level: Level,
    kkw: Parameters,
}

impl SignatureParams {
    /// Build a set from a level and an explicit KKW choice.
    ///
    /// Panics if the KKW parameters do not reach the level's security, because
    /// a parameter set that quietly under-delivers is worse than one that will
    /// not construct.
    pub fn new(level: Level, kkw: Parameters) -> Self {
        let bits = mih_kkw::params::soundness_bits(kkw.parties(), kkw.instances(), kkw.online());
        assert!(
            bits >= f64::from(level.lambda()),
            "parameters give {bits:.1} bits, level needs {}",
            level.lambda()
        );
        SignatureParams { level, kkw }
    }

    pub fn level(&self) -> Level {
        self.level
    }

    /// The KKW parameters the prover and verifier run under.
    pub fn kkw(&self) -> Parameters {
        self.kkw
    }

    /// The LowMC instance, regenerated from the level's public seed.
    ///
    /// This is not cheap — the matrices are generated, which for L5 is most of
    /// a second — so a caller signing or verifying repeatedly should hold on to
    /// the result rather than call this per operation.
    pub fn instance(&self) -> LowMcInstance {
        LowMcInstance::generate(self.level.lowmc(), self.level.instance_seed())
    }

    /// The one-way function as a circuit: key in, ciphertext out.
    pub fn circuit(&self, instance: &LowMcInstance) -> Circuit {
        instance.owf_circuit(&self.level.plaintext())
    }

    /// Bits in a signing key.
    pub fn key_bits(&self) -> usize {
        self.level.lowmc().k
    }

    /// Bits in a public key's image.
    pub fn image_bits(&self) -> usize {
        self.level.lowmc().n
    }
}

/// The parameter set for a level: the party count this module argues for, with
/// `(M, tau)` searched against the circuit rather than hard-coded.
///
/// The search runs over the real circuit, so this builds the LowMC instance and
/// is therefore not free. Call it once.
pub fn for_level(level: Level) -> SignatureParams {
    let instance = LowMcInstance::generate(level.lowmc(), level.instance_seed());
    let circuit = instance.owf_circuit(&level.plaintext());
    let model = SizeModel::of(&circuit);
    let candidate = best_for_parties(&model, level.lambda(), level.parties())
        .expect("a parameter set exists at this party count");
    SignatureParams::new(level, candidate.parameters)
}

/// Every party count's best set for a level, smallest estimate first.
///
/// Exposed because the choice [`for_level`] makes is a judgement about signing
/// time, and a caller with different constraints should be able to see the
/// whole curve rather than be told the answer.
pub fn curve(level: Level, max_parties: usize) -> Vec<Candidate> {
    let instance = LowMcInstance::generate(level.lowmc(), level.instance_seed());
    let circuit = instance.owf_circuit(&level.plaintext());
    let model = SizeModel::of(&circuit);
    search(&model, level.lambda(), max_parties)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn l1_circuit() -> Circuit {
        let level = Level::L1;
        let instance = LowMcInstance::generate(level.lowmc(), level.instance_seed());
        instance.owf_circuit(&level.plaintext())
    }

    #[test]
    fn the_level_parameters_reach_their_security_level() {
        for level in [Level::L1, Level::L5] {
            let params = for_level(level);
            let k = params.kkw();
            let bits = mih_kkw::params::soundness_bits(k.parties(), k.instances(), k.online());
            assert!(
                bits >= f64::from(level.lambda()),
                "{level:?}: {bits:.2} bits against {}",
                level.lambda()
            );
            // And not wastefully far above it: one instance fewer should drop
            // under. This is what makes the set minimal rather than merely
            // sufficient.
            let fewer = mih_kkw::params::minimal_online(k.parties(), k.instances(), level.lambda());
            assert_eq!(fewer, Some(k.online()));
        }
    }

    #[test]
    #[should_panic(expected = "bits, level needs 256")]
    fn a_set_that_misses_its_level_does_not_construct() {
        // Two guards, and they catch different mistakes. `Parameters::new`
        // refuses a set that misses the lambda it was asked for, so the only
        // way to reach this one is a set that is internally consistent at 128
        // bits and then paired with a level that wants 256. Which is exactly
        // the mistake worth catching: a parameter set copied from L1 and
        // relabelled.
        SignatureParams::new(Level::L5, Parameters::new(128, 8, 187, 49));
    }

    #[test]
    #[should_panic(expected = "short of the requested")]
    fn kkw_refuses_a_set_that_misses_its_own_lambda() {
        let _ = Parameters::new(256, 8, 187, 49);
    }

    #[test]
    fn the_size_minimum_in_the_party_count_is_interior_for_lowmc() {
        // The finding that decides the party count, and the reason this is a
        // search rather than a constant lifted from Phase 3's SHA-256 table.
        //
        // For SHA-256 the estimate falls monotonically to the search bound, so
        // a scheme written against that curve would take the largest N it could
        // afford. LowMC's curve turns: 600 AND gates is few enough that the
        // terms growing with M outweigh the per-execution saving, and N = 64 is
        // worse than N = 32.
        let circuit = l1_circuit();
        let model = SizeModel::of(&circuit);
        let sizes: Vec<(usize, usize)> = [4, 8, 16, 32, 64]
            .iter()
            .map(|&n| {
                let c = best_for_parties(&model, 128, n).expect("a set exists");
                (n, c.estimated_bytes)
            })
            .collect();
        let best = sizes.iter().min_by_key(|(_, b)| *b).expect("non-empty");
        assert_ne!(best.0, 4, "the minimum should not sit at the lower bound");
        assert_ne!(best.0, 64, "the minimum should not sit at the search bound");
        let at_64 = sizes.last().expect("non-empty").1;
        assert!(
            at_64 > best.1,
            "the curve should turn before the bound: {sizes:?}"
        );
    }

    #[test]
    fn the_chosen_party_count_is_close_to_the_size_optimum() {
        // Eight parties is a time choice, and this is the price of it: the
        // signature should stay within a tenth of the smallest one available,
        // or the choice is not defensible and the module documentation is
        // wrong.
        let circuit = l1_circuit();
        let model = SizeModel::of(&circuit);
        let chosen = best_for_parties(&model, 128, Level::L1.parties()).expect("a set exists");
        let best = search(&model, 128, 64)
            .into_iter()
            .next()
            .expect("the search finds something");
        let overhead = chosen.estimated_bytes as f64 / best.estimated_bytes as f64;
        assert!(
            overhead < 1.10,
            "{} bytes against the optimum's {}, a factor of {overhead:.3}",
            chosen.estimated_bytes,
            best.estimated_bytes
        );
    }

    #[test]
    fn the_circuit_computes_the_one_way_function() {
        let level = Level::L1;
        let params = for_level(level);
        let instance = params.instance();
        let circuit = params.circuit(&instance);
        let key: Vec<bool> = (0..params.key_bits()).map(|i| i % 5 == 2).collect();

        let through_circuit = circuit.evaluate(&key).expect("the key fits the circuit");
        let directly = instance.encrypt(&level.plaintext(), &key);
        assert_eq!(through_circuit, directly);
        assert_eq!(through_circuit.len(), params.image_bits());
    }

    #[test]
    fn the_instance_is_reproducible_from_the_level_alone() {
        // Two verifiers have only the level, so they must arrive at the same
        // matrices and the same public plaintext.
        let level = Level::L1;
        let a = LowMcInstance::generate(level.lowmc(), level.instance_seed());
        let b = LowMcInstance::generate(level.lowmc(), level.instance_seed());
        let key: Vec<bool> = (0..level.lowmc().k).map(|i| i % 3 == 0).collect();
        assert_eq!(
            a.encrypt(&level.plaintext(), &key),
            b.encrypt(&level.plaintext(), &key)
        );
        assert_eq!(Level::L1.plaintext(), Level::L1.plaintext());
        assert_ne!(Level::L1.instance_seed(), Level::L5.instance_seed());
    }

    #[test]
    fn the_two_levels_do_not_share_a_statement() {
        // Distinct seeds are only half of it; the plaintext widths differ too,
        // so an L1 statement cannot be read as an L5 one.
        assert_ne!(Level::L1.plaintext().len(), Level::L5.plaintext().len());
        assert_ne!(Level::L1.lambda(), Level::L5.lambda());
    }

    #[test]
    fn the_curve_is_ordered_by_size_and_covers_every_party_count() {
        let curve = curve(Level::L1, 64);
        assert_eq!(curve.len(), 5, "one each for 4, 8, 16, 32 and 64 parties");
        let mut sizes: Vec<usize> = curve.iter().map(|c| c.estimated_bytes).collect();
        let sorted = {
            let mut s = sizes.clone();
            s.sort_unstable();
            s
        };
        assert_eq!(sizes, sorted, "the search should return smallest first");
        sizes.dedup();
        assert!(sizes.len() > 1, "the curve should not be flat");
    }
}
