//! KKW: fewer repetitions instead of cheaper ones.
//!
//! Phase 2 ended with a measurement that decided this phase. A ZKB++ proof of a
//! SHA-256 preimage is 644 KB, and 94.8% of it is one thing: the AND outputs of
//! a single opened view, one bit per gate per repetition. The other five
//! percent is spread across four components. Trimming what a repetition carries
//! is finished as a direction.
//!
//! What is left is the 219. It comes from a soundness error of 2/3 per run,
//! which comes in turn from the verifier having three adjacent pairs to choose
//! between. KKW (Katz, Kolesnikov and Wang, CCS 2018) changes the protocol so
//! that one run says much more.
//!
//! Two ideas, and they compose. The online phase runs with `N` parties rather
//! than three, and the verifier opens all but one, so a cheating prover has to
//! guess which party stays sealed: one chance in `N`, not one in three. And the
//! expensive correlated randomness moves into a preprocessing phase that is
//! checked separately, by preparing `M` instances and opening `M - tau` of them
//! at random.
//!
//! Phase 3 builds this in modules, each one commit, in dependency order:
//!
//! 1. `params` - the three-way soundness expression, and the search that picks
//!    a parameter set for a given circuit.
//! 2. `tree` - seed trees, which is where the roadmap's Phase 2 entry belonged.
//! 3. `preprocess` - the masks, and the one correction that cannot be derived.
//! 4. `online` - masked values, and one broadcast bit per AND gate.
//! 5. `instance` - what is committed, what travels, and what is rebuilt.
//! 6. `proof` - the structure, the two-part challenge, and where the bytes go.
//! 7. `prove` - all `M` instances run, then one challenge, then the opening.
//! 8. `verify` - the cut-and-choose, the replays, and one comparison.
//!
//! Still to come in this phase: the four-row size table and the checkpoint.

pub mod instance;
pub mod online;
pub mod params;
pub mod preprocess;
pub mod proof;
pub mod prove;
pub mod tree;
pub mod verify;

pub use instance::{aux_travels, Built, Online, Rebuilt};
pub use online::{mask_input, unmask_output, Execution, OnlineError, Replay};
pub use params::{
    best_for_parties, minimal_online, search, soundness_bits, soundness_error, Candidate,
    Parameters, SizeModel, MIN_PARTIES,
};
pub use preprocess::{
    check, corrected_product_share, party_wire_masks, reconstruct_masks, Layout, Masks,
    PartyShares, PreprocessError, Preprocessing,
};
pub use proof::{
    derive, derive_in_context, Binding, Proof, ProofError, ProofShape, SizeBreakdown, PROTOCOL,
};
pub use prove::{ProveError, Prover};
pub use tree::{reconstruct, reconstruct_all_but_one, Opening, SeedTree, TreeError};
pub use verify::{verify, verify_in_context, VerifyError};
