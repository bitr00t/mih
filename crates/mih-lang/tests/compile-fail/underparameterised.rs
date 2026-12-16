//! A parameter set that does not reach the level it is used at.
//!
//! Four parties, ten instances, five of them online: 7.4 bits of soundness
//! where 128 are demanded. Phase 4 catches this at runtime, in
//! `SignatureParams::new`, which on a server means after deployment.
//!
//! The macro form rather than `require::<Config<..>, ..>()`, because only the
//! macro fires during type checking. The generic function's check happens at
//! monomorphisation, which a metadata-only build never reaches — a gap this
//! suite is what found.

mih_lang::require_soundness!(4, 10, 5, 128);

fn main() {}
