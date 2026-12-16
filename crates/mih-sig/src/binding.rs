//! What a signature is *about*, hashed into one value the challenge absorbs.
//!
//! A proof of knowledge is transferable. Anyone holding a KKW proof that some
//! key maps to some image can present it again, to anyone, forever — it is a
//! true statement about the world and it stays true. A signature has to be
//! about one message and one key, and the only thing that makes it so is that
//! the challenge was drawn after absorbing them. Change the message and the
//! challenge moves, the opened instances move with it, and the proof that was
//! produced is a proof of nothing.
//!
//! So this module builds the bytes that [`mih_kkw::prove::Prover::prove_in_context`]
//! absorbs: a digest over the protocol name, the level, the public key, the
//! salt and the message.
//!
//! # Why the salt
//!
//! The message and the public key are what the signature has to be about. The
//! salt is not; it is there for what happens across many signatures.
//!
//! Without a salt, every signature under a given key draws its challenge from a
//! hash whose inputs the attacker controls one of (the message) and knows the
//! rest of. An attacker collecting `q` public keys can then look for a single
//! hash input that happens to produce a favourable challenge against *all* of
//! them at once, and the work of finding one is amortised over the whole
//! collection rather than paid per target. A per-signature salt separates the
//! hash inputs so that each target has to be attacked on its own, which is the
//! multi-target argument, and the same separation is what keeps two signatures
//! over the same message under the same key from having the same challenge.
//!
//! The salt also costs almost nothing: 32 bytes on a 25 KB signature, which the
//! size breakdown bears out.
//!
//! # Why a digest rather than the raw bytes
//!
//! The context could be the concatenation of these fields; it is their hash
//! instead, so that the context is a fixed 32 bytes however long the message
//! is. The fields go into a domain-separated transcript, each under its own
//! label and with its length, so no two different field sets collide — which a
//! concatenation would not guarantee. Hashing a long message once here is also
//! cheaper than carrying it into the challenge transcript, though that is a
//! side benefit rather than the reason.

use mih_core::Transcript;

use crate::keys::{level_tag, PublicKey};
use crate::params::Level;

/// Domain separator for the signature scheme's binding.
pub const BINDING: &str = "mih/sig/v1/binding";

/// Bytes in a salt.
pub const SALT_LEN: usize = 32;

/// A per-signature salt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Salt(pub [u8; SALT_LEN]);

impl Salt {
    pub fn as_bytes(&self) -> &[u8; SALT_LEN] {
        &self.0
    }
}

/// The bytes the KKW challenge binds.
///
/// Opaque by design: `mih-kkw` absorbs it without knowing it is a signature's
/// context, and nothing outside this module should need to look inside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context([u8; 32]);

impl Context {
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Bind a level, a public key, a salt and a message into one context.
///
/// The level and the public key are both absorbed even though the public key
/// carries its level: the key's level is data the verifier reads, and the
/// level here is the one the verifier is operating at. Absorbing both means a
/// signature made at one level cannot be checked at another even if the key
/// bytes somehow decoded at both.
pub fn context(level: Level, public_key: &PublicKey, salt: &Salt, message: &[u8]) -> Context {
    let mut transcript = Transcript::new(BINDING);
    transcript.absorb_u64("level", u64::from(level_tag(level)));
    transcript.absorb_u64("lambda", u64::from(level.lambda()));
    transcript.absorb_bits("public_key", public_key.image());
    transcript.absorb("salt", salt.as_bytes());
    transcript.absorb("message", message);
    Context(transcript.challenge_array::<32>("context"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::{from_seed, PublicKey};
    use crate::params::for_level;
    use mih_core::SEED_LEN;

    fn setup() -> (PublicKey, PublicKey, Salt) {
        let params = for_level(Level::L1);
        let instance = params.instance();
        let a = from_seed(&params, &instance, [0x11; SEED_LEN]).public;
        let b = from_seed(&params, &instance, [0x12; SEED_LEN]).public;
        (a, b, Salt([0x77; SALT_LEN]))
    }

    #[test]
    fn the_context_is_a_function_of_all_four_inputs() {
        let (key, other_key, salt) = setup();
        let base = context(Level::L1, &key, &salt, b"the message");

        assert_eq!(
            base,
            context(Level::L1, &key, &salt, b"the message"),
            "and a deterministic one"
        );
        assert_ne!(base, context(Level::L5, &key, &salt, b"the message"));
        assert_ne!(base, context(Level::L1, &other_key, &salt, b"the message"));
        assert_ne!(
            base,
            context(Level::L1, &key, &Salt([0x78; SALT_LEN]), b"the message")
        );
        assert_ne!(base, context(Level::L1, &key, &salt, b"the messagf"));
    }

    #[test]
    fn the_message_length_is_bound_and_not_just_its_bytes() {
        // The failure this rules out: if the fields were concatenated, "ab"
        // followed by "c" and "a" followed by "bc" would hash alike, and a
        // signature over one message would be a signature over another. The
        // transcript's per-field length prefixes are what prevent it; this is
        // the test that says so rather than trusting the framing.
        let (key, _, salt) = setup();
        assert_ne!(
            context(Level::L1, &key, &salt, b"abc"),
            context(Level::L1, &key, &salt, b"ab")
        );

        let long = vec![0x41u8; 4096];
        let longer = vec![0x41u8; 4097];
        assert_ne!(
            context(Level::L1, &key, &salt, &long),
            context(Level::L1, &key, &salt, &longer)
        );
    }

    #[test]
    fn the_empty_message_has_a_context_like_any_other() {
        // A signature over nothing is still a signature over a salt and a key,
        // so its context must not be empty or zero. If it were, the challenge
        // would be the one a plain KKW proof draws, and a bare proof would pass
        // as a signature.
        let (key, _, salt) = setup();
        let empty = context(Level::L1, &key, &salt, b"");
        assert_ne!(empty.as_bytes(), &[0u8; 32]);
        assert_ne!(empty, context(Level::L1, &key, &salt, b"\0"));
    }

    #[test]
    fn two_salts_separate_two_signatures_over_one_message() {
        // The multi-target argument, reduced to the property it rests on.
        let (key, _, _) = setup();
        let first = context(Level::L1, &key, &Salt([1; SALT_LEN]), b"pay alice 10");
        let second = context(Level::L1, &key, &Salt([2; SALT_LEN]), b"pay alice 10");
        assert_ne!(first, second);
    }

    #[test]
    fn the_domain_separator_is_not_the_proof_systems() {
        // A context must never be mistakable for a KKW transcript state, and
        // the only thing keeping them apart is that the two protocols hash
        // under different names.
        assert_ne!(BINDING, mih_kkw::proof::PROTOCOL);
        assert!(BINDING.starts_with("mih/sig/"));
    }
}
