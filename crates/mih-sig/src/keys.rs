//! Keys: what the secret is, what the public key says about it, and how both
//! are written down.
//!
//! The one-way function is `key -> LowMC_key(p)` for the level's fixed public
//! block `p`. A signing key is a LowMC key; a verification key is its image.
//! That is the whole of key generation: draw `k` bits, run the block cipher
//! once, keep both.
//!
//! What makes it a *key* rather than a pair of bit strings is that the image is
//! hard to invert. LowMC is a block cipher, and a block cipher with a fixed
//! plaintext and a varying key is a one-way function only if the cipher's key
//! schedule is not invertible from one plaintext-ciphertext pair — which for
//! LowMC with a full-width key is an assumption, inherited here rather than
//! argued. The assumption is what Phase 4's security rests on, and it is
//! written out alongside the EUF-CMA argument rather than hidden in a comment.

use mih_core::{CodecError, Decoder, Encoder, Prg};
use mih_sym::lowmc::LowMcInstance;
use subtle::ConstantTimeEq;

use crate::params::{Level, SignatureParams};

/// A signing key: the LowMC key, and nothing else.
///
/// Deliberately not `PartialEq`, `Hash` or `Display`. Comparing two signing
/// keys with `==` would compare them in variable time, printing one would put
/// it in a log, and neither operation has a legitimate caller in this crate.
/// Use [`SecretKey::ct_eq`] where a comparison is genuinely needed.
#[derive(Clone)]
pub struct SecretKey {
    level: Level,
    key: Vec<bool>,
}

impl SecretKey {
    /// Wrap raw key bits.
    ///
    /// Returns `None` if the width is wrong for the level, because a key of the
    /// wrong width is not a key at the wrong level — it is not a key at all,
    /// and the circuit would reject it later with a less obvious message.
    pub fn from_bits(level: Level, key: Vec<bool>) -> Option<Self> {
        if key.len() != level.lowmc().k {
            return None;
        }
        Some(SecretKey { level, key })
    }

    pub fn level(&self) -> Level {
        self.level
    }

    /// The key bits, which are the witness the prover is given.
    pub fn bits(&self) -> &[bool] {
        &self.key
    }

    /// Constant-time equality, for the one place a caller might want it.
    ///
    /// Branching on key equality leaks the position of the first differing bit
    /// to anything that can time it. This crate does not itself compare signing
    /// keys outside its tests; the method exists so that a caller who needs to
    /// does not reach for a `==` that is not there.
    pub fn ct_eq(&self, other: &SecretKey) -> bool {
        if self.level != other.level || self.key.len() != other.key.len() {
            return false;
        }
        let mine: Vec<u8> = self.key.iter().map(|&b| u8::from(b)).collect();
        let theirs: Vec<u8> = other.key.iter().map(|&b| u8::from(b)).collect();
        bool::from(mine.ct_eq(&theirs))
    }

    /// Recompute the matching verification key.
    ///
    /// The instance is passed in rather than built, because building it
    /// generates the LowMC matrices and a caller holding a key almost always
    /// holds an instance too.
    pub fn public_key(&self, params: &SignatureParams, instance: &LowMcInstance) -> PublicKey {
        debug_assert_eq!(params.level(), self.level, "key and parameters disagree");
        PublicKey {
            level: self.level,
            image: instance.encrypt(&self.level.plaintext(), &self.key),
        }
    }
}

impl core::fmt::Debug for SecretKey {
    /// Prints the level and the width, never the bits.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecretKey")
            .field("level", &self.level)
            .field("bits", &self.key.len())
            .finish_non_exhaustive()
    }
}

/// A verification key: the image of the signing key under the one-way function.
///
/// Public, so ordinary equality is correct here and constant time is not
/// needed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    level: Level,
    image: Vec<bool>,
}

impl PublicKey {
    /// Wrap a raw image, checking its width against the level.
    pub fn from_bits(level: Level, image: Vec<bool>) -> Option<Self> {
        if image.len() != level.lowmc().n {
            return None;
        }
        Some(PublicKey { level, image })
    }

    pub fn level(&self) -> Level {
        self.level
    }

    /// The image bits, which are the statement the verifier checks against.
    pub fn image(&self) -> &[bool] {
        &self.image
    }

    /// Canonical bytes: the level tag, then the image.
    ///
    /// The level is in the encoding rather than inferred from the length so
    /// that two levels of the same width could never be confused, and so that a
    /// decoder rejects a mislabelled key instead of reinterpreting it.
    ///
    /// The image goes through `write_bits`, which prefixes its length in bits.
    /// That prefix is redundant — the level already fixes the width — and it is
    /// eight bytes against a sixteen-byte payload, so an L1 public key is 25
    /// bytes where 17 would do. It is kept anyway for two reasons: `read_bits`
    /// rejects non-canonical padding in the final byte, which raw bytes would
    /// not, and the width check then becomes a second, independent check that a
    /// mislabelled key fails. Eight bytes is a price worth paying on a key. It
    /// would not be on something sent per signature, and the signature encoding
    /// is measured rather than assumed for that reason.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut encoder = Encoder::new();
        encoder.write_u8(level_tag(self.level));
        encoder.write_bits(&self.image);
        encoder.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, KeyError> {
        let mut decoder = Decoder::new(bytes);
        let level = level_from_tag(decoder.read_u8()?)?;
        let image = decoder.read_bits(level.lowmc().n)?;
        decoder.finish()?;
        PublicKey::from_bits(level, image).ok_or(KeyError::Width)
    }
}

/// A fresh key pair.
#[derive(Clone, Debug)]
pub struct KeyPair {
    pub secret: SecretKey,
    pub public: PublicKey,
}

/// Generate a key pair from a PRG.
///
/// The PRG must be freshly seeded from a real entropy source for a key that is
/// meant to be used. [`from_seed`] is the reproducible form, for tests and for
/// known-answer vectors.
pub fn generate(params: &SignatureParams, instance: &LowMcInstance, prg: &mut Prg) -> KeyPair {
    let level = params.level();
    let key: Vec<bool> = prg.next_bits(level.lowmc().k);
    let secret = SecretKey { level, key };
    let public = secret.public_key(params, instance);
    KeyPair { secret, public }
}

/// Generate a key pair deterministically from a 32-byte seed.
pub fn from_seed(params: &SignatureParams, instance: &LowMcInstance, seed: [u8; 32]) -> KeyPair {
    let mut prg = Prg::from_seed(seed);
    generate(params, instance, &mut prg)
}

/// What can go wrong reading a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyError {
    /// The bytes ran out, had trailing data, or the encoding was malformed.
    Codec(CodecError),
    /// The level tag is not one this build knows.
    UnknownLevel(u8),
    /// The payload width does not match the level it claims.
    Width,
}

impl From<CodecError> for KeyError {
    fn from(error: CodecError) -> Self {
        KeyError::Codec(error)
    }
}

impl core::fmt::Display for KeyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            KeyError::Codec(error) => write!(f, "malformed key encoding: {error}"),
            KeyError::UnknownLevel(tag) => write!(f, "unknown security level tag {tag}"),
            KeyError::Width => write!(f, "key width does not match its level"),
        }
    }
}

impl std::error::Error for KeyError {}

/// The byte a level is written as.
///
/// Explicit numbers rather than a cast of the enum's discriminant, so that
/// adding or reordering levels cannot silently change what an existing key
/// decodes to.
pub fn level_tag(level: Level) -> u8 {
    match level {
        Level::L1 => 1,
        Level::L5 => 5,
    }
}

pub fn level_from_tag(tag: u8) -> Result<Level, KeyError> {
    match tag {
        1 => Ok(Level::L1),
        5 => Ok(Level::L5),
        other => Err(KeyError::UnknownLevel(other)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::for_level;
    use mih_core::SEED_LEN;

    fn l1() -> (SignatureParams, LowMcInstance) {
        let params = for_level(Level::L1);
        let instance = params.instance();
        (params, instance)
    }

    #[test]
    fn a_generated_key_satisfies_the_statement_its_public_key_makes() {
        let (params, instance) = l1();
        let pair = from_seed(&params, &instance, [0x21; SEED_LEN]);
        let circuit = params.circuit(&instance);

        let image = circuit
            .evaluate(pair.secret.bits())
            .expect("the key is the circuit's input width");
        assert_eq!(image, pair.public.image());
        assert_eq!(pair.secret.bits().len(), params.key_bits());
        assert_eq!(pair.public.image().len(), params.image_bits());
    }

    #[test]
    fn key_generation_is_reproducible_from_its_seed_and_varies_without_it() {
        let (params, instance) = l1();
        let a = from_seed(&params, &instance, [0x07; SEED_LEN]);
        let b = from_seed(&params, &instance, [0x07; SEED_LEN]);
        let c = from_seed(&params, &instance, [0x08; SEED_LEN]);

        assert!(a.secret.ct_eq(&b.secret));
        assert_eq!(a.public, b.public);
        assert!(!a.secret.ct_eq(&c.secret));
        assert_ne!(a.public, c.public);
    }

    #[test]
    fn a_public_key_round_trips_through_its_encoding() {
        let (params, instance) = l1();
        let pair = from_seed(&params, &instance, [0x33; SEED_LEN]);
        let bytes = pair.public.to_bytes();
        assert_eq!(PublicKey::from_bytes(&bytes), Ok(pair.public.clone()));

        // One byte of tag, eight of length prefix, then the image packed.
        // The prefix is redundant given the tag; see `to_bytes` for why it is
        // there regardless.
        assert_eq!(bytes.len(), 1 + 8 + params.image_bits().div_ceil(8));
        assert_eq!(bytes.len(), 25);
    }

    #[test]
    fn a_mislabelled_or_truncated_public_key_is_rejected() {
        let (params, instance) = l1();
        let pair = from_seed(&params, &instance, [0x44; SEED_LEN]);
        let bytes = pair.public.to_bytes();

        let mut relabelled = bytes.clone();
        relabelled[0] = level_tag(Level::L5);
        assert!(
            matches!(
                PublicKey::from_bytes(&relabelled),
                Err(KeyError::Codec(_)) | Err(KeyError::Width)
            ),
            "an L1 image relabelled as L5 is the wrong width and must not decode"
        );

        let mut unknown = bytes.clone();
        unknown[0] = 9;
        assert_eq!(
            PublicKey::from_bytes(&unknown),
            Err(KeyError::UnknownLevel(9))
        );

        assert!(PublicKey::from_bytes(&bytes[..bytes.len() - 1]).is_err());

        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(
            PublicKey::from_bytes(&trailing).is_err(),
            "trailing bytes are not ignored"
        );
    }

    #[test]
    fn a_key_of_the_wrong_width_does_not_construct() {
        assert!(SecretKey::from_bits(Level::L1, vec![false; 127]).is_none());
        assert!(SecretKey::from_bits(Level::L1, vec![false; 128]).is_some());
        assert!(PublicKey::from_bits(Level::L1, vec![false; 129]).is_none());
        assert!(PublicKey::from_bits(Level::L1, vec![false; 128]).is_some());
    }

    #[test]
    fn the_debug_output_of_a_signing_key_does_not_contain_the_key() {
        // Not a cryptographic property, a hygiene one: the first place a secret
        // leaks is usually a log line somebody added while debugging.
        let (params, instance) = l1();
        let pair = from_seed(&params, &instance, [0xa5; SEED_LEN]);
        let printed = format!("{:?}", pair.secret);

        assert!(printed.contains("SecretKey"));
        assert!(printed.contains("128"), "the width is fine to print");
        assert!(!printed.contains("true"), "the bits are not: {printed}");
        assert!(!printed.contains("false"), "the bits are not: {printed}");
    }

    #[test]
    fn the_level_tags_are_fixed_numbers() {
        // If these ever change, every key already written down becomes
        // unreadable or, worse, readable as something else. The test is here to
        // make that a deliberate act.
        assert_eq!(level_tag(Level::L1), 1);
        assert_eq!(level_tag(Level::L5), 5);
        assert_eq!(level_from_tag(1), Ok(Level::L1));
        assert_eq!(level_from_tag(5), Ok(Level::L5));
        assert_eq!(level_from_tag(0), Err(KeyError::UnknownLevel(0)));
    }

    #[test]
    fn two_keys_differing_in_one_bit_have_unrelated_images() {
        // A sanity check on the one-way function rather than on this module:
        // if flipping one key bit moved one image bit, the preimage problem
        // would be solvable bit by bit and nothing above this would matter.
        let (params, instance) = l1();
        let mut bits = from_seed(&params, &instance, [0x5c; SEED_LEN])
            .secret
            .bits()
            .to_vec();
        let first = SecretKey::from_bits(Level::L1, bits.clone()).expect("the right width");
        bits[0] = !bits[0];
        let second = SecretKey::from_bits(Level::L1, bits).expect("the right width");

        let a = first.public_key(&params, &instance);
        let b = second.public_key(&params, &instance);
        let differing = a
            .image()
            .iter()
            .zip(b.image())
            .filter(|(x, y)| x != y)
            .count();
        assert!(
            differing > params.image_bits() / 4,
            "one key bit moved only {differing} of {} image bits",
            params.image_bits()
        );
    }
}
