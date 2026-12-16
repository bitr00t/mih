//! What a signature is, and what it costs.
//!
//! A signature is a salt and a KKW proof. The proof already carries its own
//! statement — the image the circuit produced — so the signature adds exactly
//! two things to it: one byte saying which level this is, and the salt that
//! [`crate::binding`] argues for.
//!
//! # Decoding needs the scheme
//!
//! [`Signature::from_bytes`] takes the parameters and the circuit, which makes
//! it look heavier than a decoder should be. It is deliberate. A proof's shape
//! — how many instances, how many parties, how many AND gates — determines how
//! many bytes every field holds, and a decoder that learned those numbers from
//! the proof's own length prefixes would allocate whatever a hostile encoding
//! asked it to. Phase 0 settled this for proofs and the same argument applies
//! here: the reader knows the shape in advance, from the scheme, and anything
//! that does not match is rejected rather than accommodated.
//!
//! The level byte is checked against the parameters for the same reason. A
//! signature that says L5 while the verifier is running L1 is not a signature
//! to reinterpret at L1; it is a mismatch, and it is an error.
//!
//! # The redundancy worth naming
//!
//! The proof's statement is the signing key's image, and the verifier already
//! holds that image as the public key. So every signature carries 24 bytes
//! restating something its reader knows. Stripping it would mean a second
//! proof encoding that differs from `mih-kkw`'s by one field, and 24 bytes on
//! 25 KB is a tenth of a percent. It is measured in [`SignatureSize`] and left
//! alone, which is a different thing from not having noticed it.

use mih_circuit::Circuit;
use mih_core::{CodecError, Encoder};
use mih_kkw::proof::{Proof, ProofError, ProofShape};

use crate::binding::{Salt, SALT_LEN};
use crate::keys::{level_from_tag, level_tag, KeyError};
use crate::params::{Level, SignatureParams};

/// A signature: a per-signature salt and the proof it salted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    level: Level,
    salt: Salt,
    proof: Proof,
}

impl Signature {
    /// Assemble a signature from its parts.
    pub fn new(level: Level, salt: Salt, proof: Proof) -> Self {
        Signature { level, salt, proof }
    }

    pub fn level(&self) -> Level {
        self.level
    }

    pub fn salt(&self) -> &Salt {
        &self.salt
    }

    /// The proof, whose statement is the image the signer claims to invert.
    pub fn proof(&self) -> &Proof {
        &self.proof
    }

    /// Canonical bytes: level tag, salt, proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut encoder = Encoder::new();
        encoder.write_u8(level_tag(self.level));
        encoder.write_fixed(self.salt.as_bytes());
        encoder.write_fixed(&self.proof.encode());
        encoder.finish()
    }

    /// Read a signature, with the scheme's shape known in advance.
    pub fn from_bytes(
        bytes: &[u8],
        params: &SignatureParams,
        circuit: &Circuit,
    ) -> Result<Self, SignatureError> {
        // The header is fixed-width, so it is read by slicing rather than
        // through a decoder: the proof body is "whatever is left", and a
        // decoder has no way to say that without a length prefix the format
        // does not need. `Proof::decode` is what checks that the remainder is
        // exactly the right size for this shape.
        const HEADER: usize = 1 + SALT_LEN;
        if bytes.len() < HEADER {
            return Err(SignatureError::Codec(CodecError::UnexpectedEnd {
                needed: HEADER,
                available: bytes.len(),
            }));
        }
        let level = level_from_tag(bytes[0])?;
        if level != params.level() {
            return Err(SignatureError::LevelMismatch {
                signature: level,
                expected: params.level(),
            });
        }
        let mut salt = [0u8; SALT_LEN];
        salt.copy_from_slice(&bytes[1..HEADER]);

        let shape = ProofShape::new(circuit, &params.kkw());
        let proof = Proof::decode(&bytes[HEADER..], shape)?;
        Ok(Signature {
            level,
            salt: Salt(salt),
            proof,
        })
    }

    pub fn encoded_len(&self) -> usize {
        1 + SALT_LEN + self.proof.encoded_len()
    }

    /// Where a signature's bytes go.
    pub fn size(&self) -> SignatureSize {
        let proof = self.proof.size_breakdown();
        SignatureSize {
            level_tag: 1,
            salt: SALT_LEN,
            statement: proof.statement,
            proof_without_statement: proof.total - proof.statement,
            total: self.encoded_len(),
        }
    }
}

/// A signature's bytes, split into the parts this crate adds and the parts it
/// inherits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignatureSize {
    pub level_tag: usize,
    pub salt: usize,
    /// The image, restated inside the proof. See the module documentation.
    pub statement: usize,
    pub proof_without_statement: usize,
    pub total: usize,
}

impl SignatureSize {
    /// Bytes this crate adds on top of the proof.
    pub fn overhead(&self) -> usize {
        self.level_tag + self.salt
    }
}

/// What can go wrong reading or checking a signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignatureError {
    /// The bytes ran out, had trailing data, or were malformed.
    Codec(CodecError),
    /// The level tag is not one this build knows.
    Key(KeyError),
    /// The signature is for a different security level than the verifier runs.
    LevelMismatch { signature: Level, expected: Level },
    /// The proof inside did not decode at this scheme's shape.
    Proof(ProofError),
}

impl From<CodecError> for SignatureError {
    fn from(error: CodecError) -> Self {
        SignatureError::Codec(error)
    }
}

impl From<KeyError> for SignatureError {
    fn from(error: KeyError) -> Self {
        SignatureError::Key(error)
    }
}

impl From<ProofError> for SignatureError {
    fn from(error: ProofError) -> Self {
        SignatureError::Proof(error)
    }
}

impl core::fmt::Display for SignatureError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SignatureError::Codec(error) => write!(f, "malformed signature encoding: {error}"),
            SignatureError::Key(error) => write!(f, "{error}"),
            SignatureError::LevelMismatch {
                signature,
                expected,
            } => write!(
                f,
                "signature is for {signature:?} but the verifier runs {expected:?}"
            ),
            SignatureError::Proof(error) => write!(f, "malformed proof: {error}"),
        }
    }
}

impl std::error::Error for SignatureError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{fast_scheme, keys, prg};

    #[test]
    fn a_signature_round_trips_through_its_encoding() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x31);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"round trip", &mut prg(1))
            .expect("signing succeeds");

        let bytes = signature.to_bytes();
        assert_eq!(bytes.len(), signature.encoded_len());
        let read = Signature::from_bytes(&bytes, scheme.params(), scheme.circuit())
            .expect("its own encoding decodes");
        assert_eq!(read, signature);
        assert_eq!(read.to_bytes(), bytes, "and re-encodes identically");
    }

    #[test]
    fn the_size_breakdown_adds_up_to_the_encoding() {
        // The check that caught a 64-byte discrepancy in Phase 1 and a missing
        // commitment in Phase 3, applied one level up.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x32);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"accounting", &mut prg(2))
            .expect("signing succeeds");

        let size = signature.size();
        assert_eq!(
            size.level_tag + size.salt + size.statement + size.proof_without_statement,
            size.total
        );
        assert_eq!(size.total, signature.to_bytes().len());
        assert_eq!(size.overhead(), 33, "one tag byte and a 32-byte salt");
    }

    #[test]
    fn what_this_crate_adds_to_a_proof_is_negligible() {
        // The salt's cost, stated as a fraction rather than asserted to be
        // small. If the proof ever shrinks by two orders of magnitude this
        // test is the thing that notices the salt has become significant.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x33);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"overhead", &mut prg(3))
            .expect("signing succeeds");

        let size = signature.size();
        let share = 100.0 * size.overhead() as f64 / size.total as f64;
        assert!(
            share < 1.0,
            "the salt and tag are {share:.2}% of a signature"
        );
    }

    #[test]
    fn a_signature_for_another_level_is_rejected_rather_than_reinterpreted() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x34);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"level", &mut prg(4))
            .expect("signing succeeds");

        let mut bytes = signature.to_bytes();
        bytes[0] = level_tag(Level::L5);
        assert_eq!(
            Signature::from_bytes(&bytes, scheme.params(), scheme.circuit()),
            Err(SignatureError::LevelMismatch {
                signature: Level::L5,
                expected: Level::L1,
            })
        );

        bytes[0] = 200;
        assert_eq!(
            Signature::from_bytes(&bytes, scheme.params(), scheme.circuit()),
            Err(SignatureError::Key(KeyError::UnknownLevel(200)))
        );
    }

    #[test]
    fn truncated_and_extended_signatures_do_not_decode() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x35);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"framing", &mut prg(5))
            .expect("signing succeeds");
        let bytes = signature.to_bytes();

        for cut in [0usize, 1, 16, 33, bytes.len() / 2, bytes.len() - 1] {
            assert!(
                Signature::from_bytes(&bytes[..cut], scheme.params(), scheme.circuit()).is_err(),
                "a signature truncated to {cut} bytes should not decode"
            );
        }

        let mut extended = bytes.clone();
        extended.push(0);
        assert!(
            Signature::from_bytes(&extended, scheme.params(), scheme.circuit()).is_err(),
            "trailing bytes are not ignored"
        );
    }

    #[test]
    fn the_salt_survives_the_encoding_unchanged() {
        // It is written raw, with no length prefix, so a byte lost or gained
        // anywhere before it would show up here rather than as a mysterious
        // challenge mismatch later.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x36);
        let salt = Salt([0x5e; SALT_LEN]);
        let signature = scheme
            .sign_with(&pair.secret, &pair.public, b"salt", salt, &mut prg(6))
            .expect("signing succeeds");

        let bytes = signature.to_bytes();
        assert_eq!(&bytes[1..1 + SALT_LEN], salt.as_bytes());
        let read = Signature::from_bytes(&bytes, scheme.params(), scheme.circuit())
            .expect("its own encoding decodes");
        assert_eq!(read.salt(), &salt);
    }
}
