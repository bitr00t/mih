//! Known-answer vectors: the bytes this code produced, frozen.
//!
//! Every other test in this crate checks a property — that a signature
//! verifies, that a tampered one does not, that two salts differ. Properties
//! survive a change of encoding. These do not, and that is the point: a vector
//! is the output itself, so anything that moves the output breaks it, whether
//! or not the properties still hold.
//!
//! What a broken vector means, in rough order of likelihood: the proof encoding
//! changed, a transcript label or domain separator changed, the parameter
//! search started returning a different `(M, tau)`, LowMC's matrix generation
//! changed, or the PRG did. Each of those is a thing a reader of this project
//! might reasonably do, and each of them silently changes every signature ever
//! produced. A failing vector is not a bug report; it is a question — was that
//! on purpose? If it was, regenerate with `cargo run --release -p mih-sig
//! --example vectors` and say so in the commit.
//!
//! The vectors use deterministic signing, which is the only mode that can have
//! vectors at all: the randomised one takes a PRG the caller seeds, and fixing
//! that seed would be testing the PRG rather than the scheme.
//!
//! They run at the real L1 parameters, not the fast test scheme. That is
//! deliberate and it costs about five seconds: the fast scheme's weak LowMC
//! would freeze the wrong bytes, and the whole value here is that the bytes are
//! the ones a real signature has.
//!
//! The signature is recorded by its SHA-256 digest rather than inline, because
//! inlining 25 KB of it three times over would be 75 KB of source for no
//! additional coverage. The length is recorded separately, because a digest
//! says nothing about what went wrong and a length sometimes does.

/// One frozen signature.
#[derive(Clone, Copy, Debug)]
pub struct Vector {
    /// Seed the signing key was generated from.
    pub key_seed: u8,
    /// Message signed.
    pub message: &'static [u8],
    /// The public key's canonical encoding, hex.
    pub public_key: &'static str,
    /// The salt deterministic signing derived, hex.
    pub salt: &'static str,
    /// Length of the signature's encoding, in bytes.
    pub signature_len: usize,
    /// Bytes of `aux` in the proof.
    pub aux_bytes: usize,
    /// Bytes of cut-and-choose tree cover in the proof.
    pub cut_and_choose_bytes: usize,
    /// SHA-256 of the signature's encoding, hex.
    pub signature_sha256: &'static str,
}

/// The vectors, at [`crate::Level::L1`].
///
/// Generated on 2026-12-16, at `N = 8, M = 187, tau = 49`.
pub const L1: &[Vector] = &[
    Vector {
        key_seed: 0x01,
        message: b"",
        public_key: "018000000000000000c3557009c727912b57732c0ccff86015",
        salt: "e53b57df519c6aee918d8d7f91e19db1738582c81b29d94bad6cea9eb7b1fce9",
        signature_len: 25398,
        aux_bytes: 3225,
        cut_and_choose_bytes: 2240,
        signature_sha256: "274b4330fb868cb4d9fc8b44acf14be5a7016fb759740fcd33eee6bb1df8f438",
    },
    Vector {
        key_seed: 0x02,
        message: b"mih phase 4",
        public_key: "01800000000000000027126ad429bbf972af4a3d45caf5c28e",
        salt: "d391a422a2a0fe67289d951e65ba58d7192704455acd94b9935b26cff99eae84",
        signature_len: 25315,
        aux_bytes: 3150,
        cut_and_choose_bytes: 2240,
        signature_sha256: "06cf1dee377d4b6cdf1df761173b7cda1394acc50e2499170d6b7d8b4eb2e2b1",
    },
    Vector {
        key_seed: 0x03,
        message: &[0xff; 100],
        public_key: "01800000000000000034ccf291b3e9c2504d7ff4701461a9dd",
        salt: "66d4126c3d7bb7b568ddf5fc4d7b50ee51bf88cbad78e563807c808410951f0c",
        signature_len: 25443,
        aux_bytes: 3150,
        cut_and_choose_bytes: 2368,
        signature_sha256: "d7586f43a66510f660661de59cfef35f8af6b73b4be95046cbc584cedb74c905",
    },
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::Level;
    use crate::sign::Scheme;
    use sha2::{Digest, Sha256};

    fn hex(bytes: &[u8]) -> String {
        use core::fmt::Write;
        bytes.iter().fold(String::new(), |mut out, b| {
            let _ = write!(out, "{b:02x}");
            out
        })
    }

    #[test]
    fn the_l1_vectors_still_hold() {
        let scheme = Scheme::new(Level::L1);

        // The parameters are part of the vector set, so a search that starts
        // returning something else fails here with a readable message instead
        // of three digest mismatches.
        let k = scheme.params().kkw();
        assert_eq!(
            (k.parties(), k.instances(), k.online()),
            (8, 187, 49),
            "the parameter search moved; the vectors were generated at (8, 187, 49)"
        );

        for vector in L1 {
            let pair = scheme.keypair_from_seed([vector.key_seed; 32]);
            assert_eq!(
                hex(&pair.public.to_bytes()),
                vector.public_key,
                "key {:#04x}: the public key changed",
                vector.key_seed
            );

            let signature = scheme
                .sign_deterministically(&pair.secret, &pair.public, vector.message)
                .expect("signing succeeds");
            assert_eq!(
                hex(signature.salt().as_bytes()),
                vector.salt,
                "key {:#04x}: the derived salt changed",
                vector.key_seed
            );

            let bytes = signature.to_bytes();
            assert_eq!(
                bytes.len(),
                vector.signature_len,
                "key {:#04x}: the signature length changed",
                vector.key_seed
            );
            assert_eq!(
                hex(&Sha256::digest(&bytes)),
                vector.signature_sha256,
                "key {:#04x}: the signature bytes changed",
                vector.key_seed
            );

            let breakdown = signature.proof().size_breakdown();
            assert_eq!(
                (breakdown.aux, breakdown.cut_and_choose_tree),
                (vector.aux_bytes, vector.cut_and_choose_bytes),
                "key {:#04x}: the variable-size components changed",
                vector.key_seed
            );

            scheme
                .verify(&pair.public, vector.message, &signature)
                .expect("a frozen signature should still verify");
        }
    }

    #[test]
    fn a_signature_has_two_variable_size_components_and_not_one() {
        // Phase 3 found that a KKW proof's size is a distribution rather than a
        // number, and attributed it to `aux`: the last party's correction bits
        // travel only in the runs that do not seal that party, 75 bytes a run
        // at 600 AND gates. These three vectors say that account was
        // incomplete. They span 128 bytes, which is not a multiple of 75, and
        // measuring the components shows why: the cut-and-choose tree moves
        // too.
        //
        // Its cover is minimal for the subset the challenge picked, and how
        // many nodes that takes depends on *which* instances were picked, not
        // just how many. A subset that clusters costs fewer nodes than one that
        // scatters. Phase 3 counted the nodes for one challenge and took the
        // number as fixed.
        //
        // So a reader sizing a buffer from one signature is wrong twice over,
        // and the two effects are independent: vector 2 differs from vector 1
        // in `aux` alone, and vector 3 from vector 2 in the tree alone.
        let lengths: Vec<usize> = L1.iter().map(|v| v.signature_len).collect();
        assert!(
            lengths.iter().min() < lengths.iter().max(),
            "three signatures, one length: {lengths:?}"
        );

        let aux: Vec<usize> = L1.iter().map(|v| v.aux_bytes).collect();
        let tree: Vec<usize> = L1.iter().map(|v| v.cut_and_choose_bytes).collect();
        assert!(
            aux.iter().min() < aux.iter().max(),
            "aux should vary: {aux:?}"
        );
        assert!(
            tree.iter().min() < tree.iter().max(),
            "the tree cover should vary: {tree:?}"
        );

        // `aux` moves in blocks of one bit per AND gate, the tree in whole
        // 32-byte nodes. Checking the granularity is what distinguishes a real
        // second effect from noise in the measurement.
        let spread = |v: &[usize]| v.iter().max().unwrap() - v.iter().min().unwrap();
        assert_eq!(spread(&aux) % 75, 0, "aux spread {} bytes", spread(&aux));
        assert_eq!(spread(&tree) % 32, 0, "tree spread {} bytes", spread(&tree));
    }

    #[test]
    fn the_vectors_cover_an_empty_message_and_a_long_one() {
        // Coverage of the vector set itself. An empty message is the case most
        // likely to be special-cased by accident, and a message past the hash's
        // block size is the case where a length prefix error would show.
        assert!(L1.iter().any(|v| v.message.is_empty()));
        assert!(L1.iter().any(|v| v.message.len() > 64));
        assert!(L1.len() >= 3);
    }

    #[test]
    fn every_vector_uses_a_different_key() {
        // Three vectors under one key would freeze one key's behaviour three
        // times rather than three keys' once.
        let mut seeds: Vec<u8> = L1.iter().map(|v| v.key_seed).collect();
        seeds.sort_unstable();
        let before = seeds.len();
        seeds.dedup();
        assert_eq!(seeds.len(), before);

        let mut keys: Vec<&str> = L1.iter().map(|v| v.public_key).collect();
        keys.sort_unstable();
        let before = keys.len();
        keys.dedup();
        assert_eq!(keys.len(), before);
    }
}
