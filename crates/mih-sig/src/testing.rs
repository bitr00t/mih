//! A scheme cheap enough to test against.
//!
//! Signing at a real level takes over a second, almost all of it walking
//! LowMC's 336,072 gates once per party per instance. A suite that signs
//! thirty times would take a minute, so these build the same scheme over a
//! two-round LowMC of the same width: 128-bit keys, 128-bit images, a circuit
//! a tenth the size, and the proof system still at 128 bits of soundness.
//!
//! Two rounds of LowMC is not a one-way function and nothing here pretends
//! otherwise. The tests that use this are about keys, encodings, binding and
//! the verifier's decisions, none of which can tell how many rounds there
//! were. The one-way function's strength is LowMC's business, and the full
//! parameter sets are exercised where they belong: in `params`, in the
//! known-answer vectors, and in the benchmark.

use mih_core::{Prg, SEED_LEN};
use mih_kkw::params::best_for_parties;
use mih_kkw::params::SizeModel;
use mih_sym::lowmc::{LowMcInstance, LowMcParams};

use crate::keys::KeyPair;
use crate::params::{Level, SignatureParams};
use crate::sign::Scheme;

/// LowMC at L1's widths and two rounds.
pub const FAST_LOWMC: LowMcParams = LowMcParams {
    n: 128,
    k: 128,
    m: 10,
    r: 2,
};

/// A scheme at full proof strength over a deliberately weak one-way function.
pub fn fast_scheme() -> Scheme {
    let level = Level::L1;
    let instance = LowMcInstance::generate(FAST_LOWMC, level.instance_seed());
    let circuit = instance.owf_circuit(&level.plaintext());
    let candidate = best_for_parties(&SizeModel::of(&circuit), level.lambda(), level.parties())
        .expect("a parameter set exists at eight parties");
    let params = SignatureParams::new(level, candidate.parameters);
    Scheme::from_parts(params, instance, circuit)
}

/// A key pair under `scheme`.
pub fn keys(scheme: &Scheme, seed: u8) -> KeyPair {
    scheme.keypair_from_seed([seed; SEED_LEN])
}

/// A freshly seeded PRG.
pub fn prg(seed: u8) -> Prg {
    Prg::from_seed([seed; SEED_LEN])
}
