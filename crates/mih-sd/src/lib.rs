//! SDitH: MPC-in-the-Head over syndrome decoding.
//!
//! The last construction, and the one that leaves the world the previous five
//! phases were built in.
//!
//! Phases 1 to 5 all prove the same kind of statement: that a boolean circuit
//! maps some witness to some output. The circuit changed (SHA-256, then LowMC)
//! and the proof system changed three times, but the shape never did. The
//! cost was always one bit per AND gate per execution, and the whole size table
//! is the story of shrinking the multiplier in front of that count.
//!
//! Syndrome decoding is not a circuit. The statement is that a vector `x` over
//! GF(256) satisfies `H·x = y` and has weight at most `w`, and neither half of
//! that is a gate. The linear half needs no proving at all, because writing `x` as
//! `(x_A, y - H'·x_A)` makes it true by construction. The weight half becomes a
//! polynomial identity:
//!
//! ```text
//! S · Q = P · F
//! ```
//!
//! where `S` interpolates the witness, `F` vanishes on every evaluation point,
//! `Q` has the non-zero positions of `x` among its roots, and `P` is the
//! quotient. The argument is short enough to give here: if the identity holds
//! and `deg Q = w`, then at every evaluation point `γ` either `Q(γ) = 0` or
//! `x_γ = 0`, and `Q` has at most `w` roots. So at most `w` entries of `x` are
//! non-zero, which is the weight bound.
//!
//! What the MPC protocol has to check is therefore one identity between
//! polynomials rather than thousands of gate relations, and it checks it by
//! evaluating both sides at a few random points.
//!
//! # What this costs the project's table
//!
//! The proof-size table that's been the spine of this repository since Phase 0
//! doesn't extend to here, and the phase was chosen with that cost understood.
//! That table compares constructions proving *one statement*. SDitH proves a
//! different one, so a row for it would compare unlike things.
//!
//! The comparison that does survive is at the level of signatures. Picnic3, this
//! project's Phase 4, FAEST and SDitH are all signature schemes at the same
//! security level, and their sizes are comparable because the thing being signed
//! is the same. `sizes` makes that table and says plainly which comparison it's
//! making.
//!
//! Phase 6 builds in modules, each one commit:
//!
//! 1. `field` - GF(256) and the extension the identity is checked in.
//! 2. `poly` - polynomial arithmetic over both.
//! 3. `instance` - the d-split syndrome decoding instance.
//! 4. `encode` - the witness as `S`, `Q`, `P`, and the identity they satisfy.
//! 5. `share` - sharing over the field.
//! 6. `mpc` - the multiplication check at the evaluation points.
//! 7. `params` - soundness and the parameter sets.
//! 8. `proof` - structure, encoding, Fiat-Shamir.
//! 9. `prove` and `verify`.
//! 10. `sizes` - what the proof costs, next to what everyone else's costs.

pub mod encode;
pub mod field;
pub mod instance;
pub mod mpc;
pub mod params;
pub mod poly;
pub mod proof;
pub mod prove;
pub mod share;
pub mod sizes;
pub mod verify;

pub use encode::{encode, identity_holds, Block, EncodeError, Encoded};
pub use field::{Gf256, Gf256Ext, EXT_BETA, GF256_MODULUS};
pub use instance::{generate, Instance, PublicKey, SdParams, SecretKey, SDITH_L1_GF256};
pub use mpc::{Inputs, Triple};
pub use params::{forgery_bits, minimal_repetitions, MpcParams};
pub use poly::{Field, Poly};
pub use proof::{Params, Proof};
pub use prove::prove;
pub use share::{split_base, split_ext, Sharing};
pub use verify::verify;
