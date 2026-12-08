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
//! 2. `share` - the three-way sharing that makes two views uninformative.
//! 3. `decompose` - the gate rules and the lockstep evaluation.
//! 4. `view` - what a party saw, what a seed unlocks, and how it is committed.
//! 5. `proof` - the transmittable object and its canonical encoding.
//! 6. `prove` - the prover, with the move order enforced by the API.
//! 7. `verify` - the four checks, and what each of them closes.
//!
//! Still to come in this phase: the simulator that turns the zero-knowledge
//! argument into a runnable test.

pub mod decompose;
pub mod params;
pub mod proof;
pub mod prove;
pub mod share;
pub mod verify;
pub mod view;

pub use decompose::{
    and_rule, execute, replay, DecomposeError, Execution, Replay, Tapes, AFFINE_PARTY,
};
pub use params::{repetitions, soundness_bits, Parameters, CHALLENGES, OPENED_VIEWS, PARTIES};
pub use proof::{Proof, ProofError, ProofShape, Round};
pub use prove::{Committed, ProveError, Prover};
pub use share::{reconstruct, Sharing};
pub use verify::{draw_challenges, verify, VerifyError};
pub use view::{PartyRandomness, View, ViewError, ViewShape};
