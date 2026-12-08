//! ZKB++: the same proof, carrying much less.
//!
//! Phase 1 implemented ZKBoo and produced a SHA-256 preimage proof of 1.32 MB.
//! Nothing about the argument was wasteful; the transmission was. Most of what a
//! ZKBoo proof carries is either recomputable by the verifier or derivable from
//! a seed it already receives.
//!
//! ZKB++ (Chase et al., CCS 2017) is that observation applied six times over,
//! plus Fiat-Shamir to remove the verifier from the loop. The published figures
//! for a SHA-256 preimage at 128-bit soundness are about 1287 KB for ZKBoo and
//! about 618 KB for ZKB++, so the target for this phase is roughly half of what
//! Phase 1 produces.
//!
//! Phase 2 builds this in modules, each one commit, in dependency order:
//!
//! 1. `share` - pseudorandom input shares and the auxiliary remainder.
//! 2. `view` - what actually travels, and what the verifier rebuilds from it.
//! 3. `challenge` - Fiat-Shamir, and what has to be bound in for it to hold.
//! 4. `proof` - the compact object, its encoding, and where its bytes go.
//! 5. `prove` - one call, because there is nothing left to wait for.
//! 6. `verify` - four checks collapsed into one.
//!
//! The size table lives in `mih-wall`, which models the naive baseline and
//! measures all three constructions side by side.
//!
//! Phase 2 is complete. What it does not do: the security argument is in the
//! random oracle model and not the quantum one, and 95% of a proof is still the
//! AND outputs of a single opened view. Those are Phase 3 and beyond.

pub mod challenge;
pub mod proof;
pub mod prove;
pub mod share;
pub mod verify;
pub mod view;

pub use challenge::{derive, PROTOCOL};
pub use proof::{Proof, ProofError, ProofShape, Round, SizeBreakdown};
pub use prove::{ProveError, Prover};
pub use share::{
    auxiliary_is_opened, is_derivable, PartyRandomness, SeededSharing, AUXILIARY_PARTY,
};
pub use verify::{verify, VerifyError};
pub use view::{rebuild, Binding, Opened, RebuildError, Rebuilt};
