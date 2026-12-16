//! Running every instance online, which proves nothing at all.
//!
//! With tau = M nothing is opened, the cut-and-choose checks nothing, and a
//! prover whose preprocessing is entirely botched wins outright. Phase 3 found
//! this the hard way, by assuming soundness was monotone in tau and writing a
//! binary search over a curve that falls back to zero bits at the end.

mih_lang::require_soundness!(64, 500, 500, 128);

fn main() {}
