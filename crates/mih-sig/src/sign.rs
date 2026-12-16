//! Signing, in both of the modes a scheme needs.
//!
//! # The scheme object
//!
//! [`Scheme`] exists because the expensive part of this scheme is not the
//! proof. Generating LowMC's matrices and building the circuit from them costs
//! most of a second at L1 and several at L5, and neither depends on the key,
//! the message or the signature. A caller that signs twice should pay for it
//! once, so the circuit is built when the scheme is and borrowed thereafter.
//!
//! # Randomised and deterministic
//!
//! [`Scheme::sign`] takes a PRG and draws the salt and the proof's randomness
//! from it. [`Scheme::sign_deterministically`] derives both from the signing
//! key and the message instead, so the same key and message always produce the
//! same bytes.
//!
//! Determinism is what makes known-answer tests possible, and it removes a
//! whole class of failure: a signature scheme whose randomness repeats across
//! two different messages leaks the witness, and an entropy source that
//! silently returns zeroes is a real thing that happens on embedded targets
//! and in containers at first boot. Against that, determinism makes fault
//! attacks easier — an attacker who can make the same signing operation run
//! twice with one bit flipped gets two proofs over one challenge, which is
//! exactly the pair the soundness argument says should not exist. Neither mode
//! is safer than the other in the abstract; they fail differently. The
//! randomised one is the default here because this code has no countermeasures
//! against faults and no way to detect them.
//!
//! The derivation hashes the signing key, so the per-signature seed is as
//! secret as the key. If it leaks, the salt and every seed in the proof leak
//! with it, and the proof's zero-knowledge property goes. It is domain
//! separated from the binding transcript so that no value derived here can
//! ever equal a context.

use mih_circuit::Circuit;
use mih_core::{Prg, Transcript, SEED_LEN};
use mih_kkw::prove::{ProveError, Prover};
use mih_sym::lowmc::LowMcInstance;

use crate::binding::{context, Salt, SALT_LEN};
use crate::keys::{level_tag, PublicKey, SecretKey};
use crate::params::{Level, SignatureParams};
use crate::signature::Signature;

/// Domain separator for deterministic signing.
pub const DERANDOMISE: &str = "mih/sig/v1/derandomise";

/// A scheme instance: parameters, the LowMC instance, and the circuit over it.
///
/// Build once, sign and verify many times.
pub struct Scheme {
    params: SignatureParams,
    instance: LowMcInstance,
    circuit: Circuit,
}

impl Scheme {
    /// Build the scheme for a level, generating the LowMC matrices.
    ///
    /// This is the slow constructor. At L1 it is a fraction of a second; at L5
    /// it is several, because the circuit it produces has two and a half
    /// million gates.
    pub fn new(level: Level) -> Self {
        let params = crate::params::for_level(level);
        let instance = params.instance();
        let circuit = params.circuit(&instance);
        Scheme {
            params,
            instance,
            circuit,
        }
    }

    /// Build a scheme from parts a caller already has.
    ///
    /// The circuit must be the one `params` describes, over `instance`. This
    /// exists for the benchmarks, which walk the party-count curve and would
    /// otherwise regenerate identical matrices for every point, and for tests,
    /// which need a one-way function that is cheap rather than hard: a LowMC of
    /// the right width but very few rounds gives a circuit small enough to sign
    /// over in milliseconds while leaving the proof system at full strength.
    /// Everything this crate is responsible for is exercised that way; the
    /// rounds are the one-way function's business and are tested where LowMC
    /// is.
    pub fn from_parts(params: SignatureParams, instance: LowMcInstance, circuit: Circuit) -> Self {
        Scheme {
            params,
            instance,
            circuit,
        }
    }

    pub fn params(&self) -> &SignatureParams {
        &self.params
    }

    pub fn instance(&self) -> &LowMcInstance {
        &self.instance
    }

    pub fn circuit(&self) -> &Circuit {
        &self.circuit
    }

    pub fn level(&self) -> Level {
        self.params.level()
    }

    /// Generate a key pair from a seed.
    pub fn keypair_from_seed(&self, seed: [u8; SEED_LEN]) -> crate::keys::KeyPair {
        crate::keys::from_seed(&self.params, &self.instance, seed)
    }

    /// Sign `message`, drawing the salt and the proof's randomness from `prg`.
    ///
    /// `prg` must be freshly seeded from a real entropy source. Two signatures
    /// produced from the same PRG state are two proofs under one challenge,
    /// which is the pair the soundness argument rules out.
    pub fn sign(
        &self,
        secret: &SecretKey,
        public: &PublicKey,
        message: &[u8],
        prg: &mut Prg,
    ) -> Result<Signature, SignError> {
        self.check_key(secret, public)?;
        let mut salt = [0u8; SALT_LEN];
        prg.fill_bytes(&mut salt);
        self.sign_with(secret, public, message, Salt(salt), prg)
    }

    /// Sign `message` with randomness derived from the key and the message.
    ///
    /// The same key and message always give the same signature. See the module
    /// documentation for what that buys and what it costs.
    pub fn sign_deterministically(
        &self,
        secret: &SecretKey,
        public: &PublicKey,
        message: &[u8],
    ) -> Result<Signature, SignError> {
        self.check_key(secret, public)?;
        let mut prg = Prg::from_seed(self.derandomise(secret, public, message));
        let mut salt = [0u8; SALT_LEN];
        prg.fill_bytes(&mut salt);
        self.sign_with(secret, public, message, Salt(salt), &mut prg)
    }

    /// Sign with a caller-chosen salt.
    ///
    /// Exposed for the known-answer vectors, which fix the salt so that a
    /// change in the proof encoding shows up as a changed vector rather than
    /// being absorbed by a changed salt. A caller choosing salts for any other
    /// reason should read [`crate::binding`] first: reusing one across two
    /// signatures gives up the separation the salt was added for.
    pub fn sign_with(
        &self,
        secret: &SecretKey,
        public: &PublicKey,
        message: &[u8],
        salt: Salt,
        prg: &mut Prg,
    ) -> Result<Signature, SignError> {
        self.check_key(secret, public)?;
        let bound = context(self.level(), public, &salt, message);
        let proof = Prover::new(&self.circuit, self.params.kkw())
            .prove_in_context(secret.bits(), bound.as_bytes(), prg)
            .map_err(SignError::Prove)?;
        Ok(Signature::new(self.level(), salt, proof))
    }

    /// The per-signature seed for deterministic signing.
    fn derandomise(
        &self,
        secret: &SecretKey,
        public: &PublicKey,
        message: &[u8],
    ) -> [u8; SEED_LEN] {
        let mut transcript = Transcript::new(DERANDOMISE);
        transcript.absorb_u64("level", u64::from(level_tag(self.level())));
        transcript.absorb_bits("secret_key", secret.bits());
        transcript.absorb_bits("public_key", public.image());
        transcript.absorb("message", message);
        transcript.challenge_array::<SEED_LEN>("seed")
    }

    /// Reject a key pair that does not belong to this scheme or to each other.
    ///
    /// The level check is cheap and catches the common mistake. The membership
    /// check — that the public key really is the secret key's image — is not
    /// cheap, so it is a debug assertion rather than a release one: signing
    /// under a mismatched pair produces a proof of a true statement about the
    /// wrong image, which the signer's own verifier would reject immediately.
    /// Getting that wrong is a caller bug, not an attack.
    fn check_key(&self, secret: &SecretKey, public: &PublicKey) -> Result<(), SignError> {
        if secret.level() != self.level() || public.level() != self.level() {
            return Err(SignError::LevelMismatch {
                secret: secret.level(),
                public: public.level(),
                scheme: self.level(),
            });
        }
        debug_assert_eq!(
            &secret.public_key(&self.params, &self.instance),
            public,
            "the public key is not the secret key's image"
        );
        Ok(())
    }
}

/// What can go wrong signing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignError {
    /// The keys and the scheme are not all at one level.
    LevelMismatch {
        secret: Level,
        public: Level,
        scheme: Level,
    },
    /// The prover refused the witness.
    Prove(ProveError),
}

impl core::fmt::Display for SignError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SignError::LevelMismatch {
                secret,
                public,
                scheme,
            } => write!(
                f,
                "level mismatch: secret {secret:?}, public {public:?}, scheme {scheme:?}"
            ),
            SignError::Prove(error) => write!(f, "could not prove: {error}"),
        }
    }
}

impl std::error::Error for SignError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{fast_scheme, keys, prg};

    #[test]
    fn a_signature_verifies_under_the_key_and_message_it_was_made_for() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x41);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"hello", &mut prg(1))
            .expect("signing succeeds");
        scheme
            .verify(&pair.public, b"hello", &signature)
            .expect("its own message and key");
    }

    #[test]
    fn two_signatures_over_one_message_differ_but_both_verify() {
        // The randomised mode's defining property. Identical signatures would
        // mean the salt was not doing its job; a failure to verify would mean
        // the context and the proof had come apart.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x42);
        let first = scheme
            .sign(&pair.secret, &pair.public, b"same message", &mut prg(1))
            .expect("signing succeeds");
        let second = scheme
            .sign(&pair.secret, &pair.public, b"same message", &mut prg(2))
            .expect("signing succeeds");

        assert_ne!(first.salt(), second.salt());
        assert_ne!(first.to_bytes(), second.to_bytes());
        scheme
            .verify(&pair.public, b"same message", &first)
            .expect("the first");
        scheme
            .verify(&pair.public, b"same message", &second)
            .expect("the second");
    }

    #[test]
    fn deterministic_signing_repeats_itself_exactly() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x43);
        let first = scheme
            .sign_deterministically(&pair.secret, &pair.public, b"fixed")
            .expect("signing succeeds");
        let second = scheme
            .sign_deterministically(&pair.secret, &pair.public, b"fixed")
            .expect("signing succeeds");

        assert_eq!(first.to_bytes(), second.to_bytes());
        scheme
            .verify(&pair.public, b"fixed", &first)
            .expect("valid");
    }

    #[test]
    fn deterministic_signing_separates_messages_and_keys() {
        // Two messages under one key, or one message under two keys, must not
        // share a seed. Sharing one would mean two proofs drawn from the same
        // randomness, which is the pair that gives up the witness.
        let scheme = fast_scheme();
        let first = keys(&scheme, 0x44);
        let second = keys(&scheme, 0x45);

        let a = scheme
            .sign_deterministically(&first.secret, &first.public, b"message one")
            .expect("signing succeeds");
        let b = scheme
            .sign_deterministically(&first.secret, &first.public, b"message two")
            .expect("signing succeeds");
        let c = scheme
            .sign_deterministically(&second.secret, &second.public, b"message one")
            .expect("signing succeeds");

        assert_ne!(a.salt(), b.salt(), "two messages, one key");
        assert_ne!(a.salt(), c.salt(), "one message, two keys");
    }

    #[test]
    fn the_derandomising_seed_depends_on_the_secret_key_and_not_only_its_image() {
        // The seed has to be as secret as the key. If it were derived from the
        // public key and the message alone, anyone could recompute every seed
        // in the proof and the zero-knowledge property would be gone.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x46);

        let mut altered_bits = pair.secret.bits().to_vec();
        altered_bits[3] = !altered_bits[3];
        let altered = crate::keys::SecretKey::from_bits(scheme.level(), altered_bits)
            .expect("the right width");

        let with_real = scheme.derandomise(&pair.secret, &pair.public, b"m");
        let with_altered = scheme.derandomise(&altered, &pair.public, b"m");
        assert_ne!(
            with_real, with_altered,
            "one key bit must move the seed even with the image held fixed"
        );
    }

    #[test]
    fn the_two_modes_do_not_produce_the_same_signature() {
        // Not a security property, a plumbing one: if they agreed, the
        // deterministic path would not be deriving its own randomness and the
        // known-answer vectors would be testing the wrong thing.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x47);
        let randomised = scheme
            .sign(&pair.secret, &pair.public, b"modes", &mut prg(9))
            .expect("signing succeeds");
        let derived = scheme
            .sign_deterministically(&pair.secret, &pair.public, b"modes")
            .expect("signing succeeds");
        assert_ne!(randomised.salt(), derived.salt());
    }

    #[test]
    fn a_key_from_another_level_is_refused() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x48);
        let foreign =
            crate::keys::PublicKey::from_bits(Level::L5, vec![false; 256]).expect("L5 image width");

        let error = scheme
            .sign(&pair.secret, &foreign, b"wrong level", &mut prg(10))
            .expect_err("a level mismatch is not signable");
        assert!(matches!(error, SignError::LevelMismatch { .. }));
    }

    #[test]
    fn signing_with_a_fixed_salt_is_reproducible_given_the_same_prg() {
        // What the known-answer vectors rest on: fix the salt and the PRG and
        // the bytes are fixed, so a change in the proof encoding shows up as a
        // changed vector instead of hiding behind a fresh salt.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x49);
        let salt = Salt([0x11; SALT_LEN]);

        let a = scheme
            .sign_with(&pair.secret, &pair.public, b"kat", salt, &mut prg(7))
            .expect("signing succeeds");
        let b = scheme
            .sign_with(&pair.secret, &pair.public, b"kat", salt, &mut prg(7))
            .expect("signing succeeds");
        assert_eq!(a.to_bytes(), b.to_bytes());

        let c = scheme
            .sign_with(&pair.secret, &pair.public, b"kat", salt, &mut prg(8))
            .expect("signing succeeds");
        assert_ne!(
            a.to_bytes(),
            c.to_bytes(),
            "the proof's randomness still moves it"
        );
    }
}
