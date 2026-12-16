//! Verification, and what a rejection is allowed to say.
//!
//! Three things have to hold. The signature must decode at this scheme's
//! shape. Its proof's statement must be the public key's image — otherwise it
//! is a proof about somebody else's key. And the proof must verify against the
//! challenge drawn from this level, this key, this salt and this message,
//! which is the step that makes it a signature rather than a transferable
//! claim.
//!
//! # Why the errors are specific
//!
//! Every earlier phase reports which check failed. A signature verifier is
//! usually expected not to: telling an attacker *why* their forgery was
//! rejected is giving away an oracle. Here it costs nothing, and the reason is
//! worth stating rather than assuming. Everything verification touches is
//! public — the public key, the message, the signature, the parameters — and
//! the verifier holds no secret to leak. A caller who disagrees, or who worries
//! about timing rather than content, can discard the variant and report a bare
//! failure; [`VerifyError`] is deliberately small enough to collapse.
//!
//! The one thing that would change this is batch verification against secret
//! data, which this phase does not have.

use mih_circuit::Circuit;
use mih_kkw::verify::VerifyError as ProofVerifyError;
use mih_kkw::verify_in_context;

use crate::binding::context;
use crate::keys::PublicKey;
use crate::params::Level;
use crate::sign::Scheme;
use crate::signature::{Signature, SignatureError};

impl Scheme {
    /// Check `signature` against `public` and `message`.
    pub fn verify(
        &self,
        public: &PublicKey,
        message: &[u8],
        signature: &Signature,
    ) -> Result<(), VerifyError> {
        if public.level() != self.level() {
            return Err(VerifyError::LevelMismatch {
                found: public.level(),
                expected: self.level(),
            });
        }
        if signature.level() != self.level() {
            return Err(VerifyError::LevelMismatch {
                found: signature.level(),
                expected: self.level(),
            });
        }

        // The statement the proof carries has to be the key being verified
        // against. `verify_in_context` checks this too, but checking it here
        // names it: a proof about another image is a valid proof of the wrong
        // thing, which is a different failure from a broken one.
        if signature.proof().output() != public.image() {
            return Err(VerifyError::WrongKey);
        }

        let bound = context(self.level(), public, signature.salt(), message);
        verify_in_context(
            self.circuit(),
            self.params().kkw(),
            public.image(),
            signature.proof(),
            bound.as_bytes(),
        )
        .map_err(VerifyError::Proof)
    }

    /// Decode and check in one step.
    pub fn verify_bytes(
        &self,
        public: &PublicKey,
        message: &[u8],
        bytes: &[u8],
    ) -> Result<(), VerifyError> {
        let signature = Signature::from_bytes(bytes, self.params(), self.circuit())
            .map_err(VerifyError::Encoding)?;
        self.verify(public, message, &signature)
    }
}

/// Why a signature was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The bytes are not a well-formed signature for this scheme.
    Encoding(SignatureError),
    /// The key or the signature is for a different security level.
    LevelMismatch { found: Level, expected: Level },
    /// The proof proves something about a different public key.
    WrongKey,
    /// The proof itself did not check out.
    ///
    /// For a forged or altered signature this is almost always
    /// [`ProofVerifyError::ChallengeMismatch`], because the challenge is one
    /// hash over the whole proof and its context: a changed message, a changed
    /// salt, a changed byte anywhere in the proof, all move it. The more
    /// specific variants appear when the proof is internally inconsistent
    /// rather than merely wrong, which is the signature of a bug rather than
    /// of an attack.
    Proof(ProofVerifyError),
}

impl core::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VerifyError::Encoding(error) => write!(f, "{error}"),
            VerifyError::LevelMismatch { found, expected } => {
                write!(f, "level {found:?} where {expected:?} was expected")
            }
            VerifyError::WrongKey => write!(f, "the proof is about a different public key"),
            VerifyError::Proof(error) => write!(f, "the proof did not verify: {error}"),
        }
    }
}

impl std::error::Error for VerifyError {}

/// Verify a signature's bytes without a prebuilt scheme.
///
/// Convenient and slow: it builds the LowMC matrices and the circuit on every
/// call. Use [`Scheme`] for anything that verifies more than once.
pub fn verify_bytes(
    level: Level,
    public: &PublicKey,
    message: &[u8],
    bytes: &[u8],
) -> Result<(), VerifyError> {
    Scheme::new(level).verify_bytes(public, message, bytes)
}

/// Verify against a caller-supplied circuit.
///
/// For a caller that already has the circuit and the parameters but not a
/// [`Scheme`] — the benchmarks, mostly.
pub fn verify_with_circuit(
    params: &crate::params::SignatureParams,
    circuit: &Circuit,
    public: &PublicKey,
    message: &[u8],
    signature: &Signature,
) -> Result<(), VerifyError> {
    if public.level() != params.level() || signature.level() != params.level() {
        return Err(VerifyError::LevelMismatch {
            found: signature.level(),
            expected: params.level(),
        });
    }
    if signature.proof().output() != public.image() {
        return Err(VerifyError::WrongKey);
    }
    let bound = context(params.level(), public, signature.salt(), message);
    verify_in_context(
        circuit,
        params.kkw(),
        public.image(),
        signature.proof(),
        bound.as_bytes(),
    )
    .map_err(VerifyError::Proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binding::{Salt, SALT_LEN};
    use crate::keys::PublicKey;
    use crate::signature::Signature;
    use crate::testing::{fast_scheme, keys, prg};
    use mih_kkw::verify::VerifyError as ProofError;

    #[test]
    fn a_signature_does_not_verify_under_another_message() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x51);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"pay alice 10", &mut prg(1))
            .expect("signing succeeds");

        scheme
            .verify(&pair.public, b"pay alice 10", &signature)
            .expect("its own message");
        assert_eq!(
            scheme.verify(&pair.public, b"pay alice 20", &signature),
            Err(VerifyError::Proof(ProofError::ChallengeMismatch))
        );
        assert_eq!(
            scheme.verify(&pair.public, b"pay alice 10 ", &signature),
            Err(VerifyError::Proof(ProofError::ChallengeMismatch)),
            "a trailing space is a different message"
        );
        assert_eq!(
            scheme.verify(&pair.public, b"", &signature),
            Err(VerifyError::Proof(ProofError::ChallengeMismatch))
        );
    }

    #[test]
    fn a_signature_does_not_verify_under_another_public_key() {
        let scheme = fast_scheme();
        let mine = keys(&scheme, 0x52);
        let theirs = keys(&scheme, 0x53);
        let signature = scheme
            .sign(&mine.secret, &mine.public, b"mine", &mut prg(2))
            .expect("signing succeeds");

        assert_eq!(
            scheme.verify(&theirs.public, b"mine", &signature),
            Err(VerifyError::WrongKey),
            "the statement names the key, so this fails before the proof is touched"
        );
    }

    #[test]
    fn a_tampered_salt_invalidates_the_signature() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x54);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"salted", &mut prg(3))
            .expect("signing succeeds");

        let mut salt = *signature.salt().as_bytes();
        salt[0] ^= 1;
        let altered = Signature::new(signature.level(), Salt(salt), signature.proof().clone());
        assert_eq!(
            scheme.verify(&pair.public, b"salted", &altered),
            Err(VerifyError::Proof(ProofError::ChallengeMismatch))
        );
    }

    #[test]
    fn flipping_any_single_byte_of_a_signature_invalidates_it() {
        // The property a signature scheme is for, measured rather than spot
        // checked. Every byte is sampled across the encoding; none of them may
        // be free.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x55);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"integrity", &mut prg(4))
            .expect("signing succeeds");
        let bytes = signature.to_bytes();

        let step = (bytes.len() / 200).max(1);
        let mut checked = 0;
        for index in (0..bytes.len()).step_by(step) {
            let mut altered = bytes.clone();
            altered[index] ^= 0x01;
            assert!(
                scheme
                    .verify_bytes(&pair.public, b"integrity", &altered)
                    .is_err(),
                "flipping a bit of byte {index} of {} left the signature valid",
                bytes.len()
            );
            checked += 1;
        }
        assert!(checked >= 150, "only {checked} bytes were sampled");
    }

    #[test]
    fn a_signature_from_a_key_the_signer_does_not_hold_cannot_be_made() {
        // The forgery the scheme exists to prevent, as close as a test can get
        // to it: take a real signature, point it at a key whose preimage the
        // forger does not know, and rewrite the statement to match. The proof
        // is then about an image nobody proved anything about.
        let scheme = fast_scheme();
        let victim = keys(&scheme, 0x56);
        let forger = keys(&scheme, 0x57);

        let own = scheme
            .sign(&forger.secret, &forger.public, b"transfer", &mut prg(5))
            .expect("signing succeeds");

        // Presented as-is against the victim's key: the statement gives it away.
        assert_eq!(
            scheme.verify(&victim.public, b"transfer", &own),
            Err(VerifyError::WrongKey)
        );

        // So the forger rewrites the statement. It sits at the front of the
        // proof encoding: one byte of level tag, the salt, then the proof,
        // which opens with a bit-length prefix and the image itself.
        let mut bytes = own.to_bytes();
        let statement_at = 1 + SALT_LEN + 8;
        for (i, bit) in victim.public.image().iter().enumerate() {
            let byte = statement_at + i / 8;
            let mask = 1u8 << (i % 8);
            if *bit {
                bytes[byte] |= mask;
            } else {
                bytes[byte] &= !mask;
            }
        }

        // The rewrite has to have worked, or this test is only flipping bytes
        // in the middle of a proof and proving nothing about statements.
        let rewritten = Signature::from_bytes(&bytes, scheme.params(), scheme.circuit())
            .expect("the rewrite keeps the encoding well formed");
        assert_eq!(
            rewritten.proof().output(),
            victim.public.image(),
            "the statement should now name the victim's key"
        );

        // And now it fails, earlier than expected. `WrongKey` is passed,
        // because the statement does match the victim's key. What catches it is
        // not the challenge but the replay: the verifier runs the online
        // instances and each one produces the image the forger's key really
        // maps to, which is not the statement any more. The challenge would
        // have caught it a step later; the output check gets there first and
        // names an instance while doing it.
        //
        // Worth knowing, because it says the output check is not redundant with
        // the challenge comparison. Phase 3 kept both on the strength of a
        // measurement over broadcast flips; this is a second case where only
        // one of them fires.
        let error = scheme
            .verify(&victim.public, b"transfer", &rewritten)
            .expect_err("rewriting the statement must not produce a valid signature");
        assert!(
            matches!(error, VerifyError::Proof(ProofError::OutputMismatch { .. })),
            "expected a replayed output to disagree, got {error:?}"
        );
    }

    #[test]
    fn a_key_or_signature_from_another_level_is_refused() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x58);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"levels", &mut prg(6))
            .expect("signing succeeds");

        let foreign = PublicKey::from_bits(Level::L5, vec![false; 256]).expect("L5 width");
        assert_eq!(
            scheme.verify(&foreign, b"levels", &signature),
            Err(VerifyError::LevelMismatch {
                found: Level::L5,
                expected: Level::L1,
            })
        );

        let relabelled = Signature::new(Level::L5, *signature.salt(), signature.proof().clone());
        assert_eq!(
            scheme.verify(&pair.public, b"levels", &relabelled),
            Err(VerifyError::LevelMismatch {
                found: Level::L5,
                expected: Level::L1,
            })
        );
    }

    #[test]
    fn malformed_bytes_are_an_encoding_error_and_not_a_proof_failure() {
        // So that a caller can tell "this is not a signature" from "this is a
        // signature that does not check out". The two mean different things
        // about whoever sent it.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x59);

        let error = scheme
            .verify_bytes(&pair.public, b"nothing", b"not a signature")
            .expect_err("fifteen bytes is not a signature");
        assert!(
            matches!(error, VerifyError::Encoding(_)),
            "got {error:?} where an encoding error belongs"
        );
    }

    #[test]
    fn a_message_corpus_round_trips() {
        // Breadth rather than depth: lengths around the hash's block boundary,
        // bytes outside ASCII, and the empty message, which is the one most
        // likely to be special-cased by accident somewhere.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x5a);
        let long = vec![0xa7u8; 1000];
        let corpus: [&[u8]; 8] = [
            b"",
            b"a",
            b"the quick brown fox",
            &[0u8; 32],
            &[0xffu8; 64],
            &[0x80u8; 65],
            "nachricht mit umlauten: äöü".as_bytes(),
            &long,
        ];

        for (index, message) in corpus.iter().enumerate() {
            let signature = scheme
                .sign(&pair.secret, &pair.public, message, &mut prg(index as u8))
                .expect("signing succeeds");
            scheme
                .verify(&pair.public, message, &signature)
                .unwrap_or_else(|error| panic!("message {index} failed: {error}"));

            let bytes = signature.to_bytes();
            scheme
                .verify_bytes(&pair.public, message, &bytes)
                .unwrap_or_else(|error| panic!("message {index} failed after decoding: {error}"));
        }
    }

    #[test]
    fn every_message_in_the_corpus_is_bound_to_its_own_signature() {
        // The corpus checked crosswise: no signature in it verifies under any
        // other message in it. One pair of messages that collided would be a
        // break, and a corpus that only ever checks each message against itself
        // would not see it.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x5b);
        let corpus: [&[u8]; 4] = [b"", b"a", b"aa", b"ab"];

        let signatures: Vec<_> = corpus
            .iter()
            .enumerate()
            .map(|(i, m)| {
                scheme
                    .sign(&pair.secret, &pair.public, m, &mut prg(i as u8))
                    .expect("signing succeeds")
            })
            .collect();

        for (i, signature) in signatures.iter().enumerate() {
            for (j, message) in corpus.iter().enumerate() {
                let result = scheme.verify(&pair.public, message, signature);
                if i == j {
                    result.expect("a signature verifies under its own message");
                } else {
                    assert_eq!(
                        result,
                        Err(VerifyError::Proof(ProofError::ChallengeMismatch)),
                        "signature {i} verified under message {j}"
                    );
                }
            }
        }
    }
}
