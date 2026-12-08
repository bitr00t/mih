//! ZKBoo: zero-knowledge proofs from a three-party decomposition.
//!
//! The construction is due to Giacomelli, Madsen and Orlandi (USENIX Security
//! 2016). A prover who knows a witness secret-shares it among three simulated
//! parties, runs the circuit as a three-party protocol "in its head", commits to
//! each party's view, and opens two of them. A prover who does not know a
//! witness must leave some adjacent pair of views mutually inconsistent, and the
//! verifier happens to open that pair one time in three.
//!
//! Phase 1 builds this in modules, each one commit, in dependency order:
//!
//! 1. `params` - how many repetitions 128-bit soundness costs, and why.
//!
//! Still to come in this phase: the sharing, the decomposition, the view type,
//! the proof structure, the prover, the verifier, and the simulator.

pub mod params;

pub use params::{repetitions, soundness_bits, Parameters, CHALLENGES, OPENED_VIEWS, PARTIES};
