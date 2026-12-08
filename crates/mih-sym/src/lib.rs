//! Symmetric primitives expressed as boolean circuits.
//!
//! The proof systems of later phases prove statements about circuits, so a
//! primitive is only usable here once it exists in gate form. Two are provided,
//! and they are chosen to sit at opposite ends of the cost spectrum:
//!
//! - SHA-256, standard and interoperable, and expensive: over twenty thousand
//!   AND gates for a single block.
//! - LowMC, non-standard and designed for exactly this setting, and cheap: six
//!   hundred AND gates at the Picnic L1 parameters.
//!
//! Having both from the start means every later phase can be measured against a
//! circuit nobody chose to be convenient and against one that was.

pub mod gf2;
pub mod lowmc;
pub mod sha256;

pub use gf2::BitMatrix;
pub use lowmc::{LowMcInstance, LowMcParams, PICNIC_L1, PICNIC_L5};
pub use sha256::{sha256_block_circuit, BLOCK_BITS, DIGEST_BITS};

/// AND gates in the single-block SHA-256 circuit.
///
/// Pinned as a constant rather than recomputed, so that a change in the builder
/// or in the constructions shows up as a failing test and not as a quietly
/// different number in the Phase 0 size table.
pub const SHA256_AND_GATES: u32 = 22_296;
/// Multiplicative depth of the single-block SHA-256 circuit.
pub const SHA256_AND_DEPTH: u32 = 1_604;
