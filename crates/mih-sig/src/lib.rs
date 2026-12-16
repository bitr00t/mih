//! A Picnic-style signature from the KKW prover.
//!
//! The secret key is a LowMC key. The public key is that key applied to a fixed
//! public block, so knowing the secret key means knowing a preimage of the
//! public key under a one-way function that happens to have 600 AND gates. A
//! signature is a non-interactive proof of that knowledge, with the message
//! bound into the challenge so that the proof is about this message and no
//! other. Nothing about the key is revealed, which is the zero-knowledge
//! property the previous three phases were built to get.
//!
//! This is where the project's cost model stops being an abstraction. Phases 1
//! to 3 reported proof size against a baseline; a signature *is* its size, and
//! it is also a latency. Phase 3's parameter search optimised size alone and
//! said so; this phase has to resolve the trade, and [`params`] is where that
//! argument is written down with the measurements behind it.
//!
//! Phase 4 builds in modules, each one commit, in dependency order:
//!
//! 1. `params` - the parameter sets, and the time-against-size choice.
//! 2. `keys` - key generation, the key types, and their encoding.
//! 3. `binding` - the message and the salt, into the challenge.
//! 4. `signature` - what a signature is and how it encodes.
//! 5. `sign` - signing, deterministic and randomised.
//! 6. `verify` - verification, and what each rejection says.
//! 7. `kat` - known-answer tests over a message corpus.
//! 8. `timing` - the constant-time review, as findings rather than fixes.
//!
//! Modules 4 to 6 land in one commit rather than three. Each of them needs the
//! other two to be testable — a signature's encoding test has to sign, a
//! signing test has to verify, and a verification test has to have a signature
//! — so splitting them would produce commits whose tests describe code that is
//! not in them. The earlier phases committed one module at a time because their
//! modules were a chain; these three are a cycle.

pub mod binding;
pub mod kat;
pub mod keys;
pub mod params;
pub mod sign;
pub mod signature;
#[cfg(test)]
pub(crate) mod testing;
pub mod timing;
pub mod verify;

pub use binding::{context, Context, Salt, BINDING, SALT_LEN};
pub use keys::{KeyError, KeyPair, PublicKey, SecretKey};
pub use params::{curve, for_level, Level, SignatureParams};
pub use sign::{Scheme, SignError};
pub use signature::{Signature, SignatureError, SignatureSize};
pub use verify::VerifyError;
