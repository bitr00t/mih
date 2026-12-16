//! The constant-time review, as findings rather than fixes.
//!
//! The roadmap asked for a pass over the secret-dependent code paths with the
//! results written down instead of quietly repaired. Quietly repairing them
//! would be the worse outcome: a reader would see code that looks careful and
//! have no way to tell which parts were examined, and a half-hardened
//! implementation invites exactly the trust it has not earned.
//!
//! The scope is signing. Verification touches nothing secret — the public key,
//! the message, the signature and the parameters are all public, and the
//! verifier holds no key — so its timing leaks nothing there is anything to
//! learn from.
//!
//! **Nothing here makes this implementation safe to deploy.** That is not a
//! disclaimer attached to findings that were mostly fine; it follows from
//! finding 1, which is unfixed and not fixable without a different memory
//! discipline than this code has.
//!
//! # 1. Nothing is wiped. Unfixed, and the dominant finding
//!
//! No secret in this crate or the three below it is zeroed on drop. The signing
//! key, every mask and product share, every seed in every tree, and the
//! derandomising seed all live in `Vec<bool>` and `Vec<u8>` that are freed with
//! their contents intact. A later allocation can read them; a core dump
//! contains them; a `Vec` that reallocates while growing leaves a copy behind
//! that nothing will ever overwrite.
//!
//! The honest fix is a `Zeroizing` wrapper over every secret buffer and a
//! review of every clone and every growth. That is a dependency and a pass over
//! four crates, and it is the single largest piece of work this project would
//! need before any of it could be taken seriously. It is not done.
//!
//! Note what this does to finding 4 below: a constant-time comparison that
//! leaves two unwiped copies of the key on the heap has solved the smaller
//! problem.
//!
//! # 2. Branch-free by accident, not by construction. Unfixed, by choice
//!
//! Reading the signing path, there is no branch on secret data at the Rust
//! level. The online phase's AND rule is `&` and `^` on `bool`, which do not
//! short-circuit the way `&&` would. LowMC's S-box is the same. `mul_vec`
//! filters on the matrix's bits and the matrix is public; the secret vector is
//! only indexed, and only at public positions. The `match` on gate kind is a
//! branch on circuit structure, which the verifier also knows.
//!
//! But none of that is *guaranteed*. Rust promises no timing behaviour for
//! `bool` arithmetic, LLVM is free to compile `a & b` into a branch if it
//! thinks that is faster, and nothing here stops it: there are no `black_box`
//! barriers and `subtle` is used for commitment comparison and key comparison
//! only, not in the hot paths. So the claim is "the source has no secret
//! branches", which is weaker than "the binary has none", and only the second
//! one matters. Checking the second needs the generated assembly or a
//! measurement harness, and neither exists here.
//!
//! # 3. Memory footprint of a `bool`. Unfixed, by choice
//!
//! Secrets are stored one bit per byte. A 128-bit key occupies 128 bytes, and
//! the per-party masks for a LowMC circuit occupy hundreds of kilobytes across
//! the instances. That is a large surface for finding 1 to apply to, and it is
//! also the reason signing takes a second. A bitsliced representation would fix
//! the performance and shrink the surface at the same time; it is the obvious
//! next piece of work and it is not this phase's.
//!
//! # 4. `SecretKey::ct_eq` allocates. Fixed as far as it goes
//!
//! The comparison itself is constant time, via `subtle`. Getting there converts
//! two `&[bool]` into two `Vec<u8>`, so a caller who compares keys leaves two
//! copies of key material on the heap for finding 1 to not clean up. The
//! allocation sizes depend on the key width, which is public, so the allocation
//! leaks nothing by itself.
//!
//! # 5. The debug assertion in `check_key`. Fixed
//!
//! Signing checks that the public key really is the secret key's image, which
//! costs a full LowMC encryption. It is a `debug_assert` so release builds do
//! not pay for it, and the mismatch it catches is a caller bug that the
//! signer's own verifier would reject anyway.
//!
//! # 6. Error paths do not depend on secrets. Fixed
//!
//! Signing fails for two reasons, a level mismatch and a witness of the wrong
//! width, and both are properties of the arguments rather than of the key's
//! contents. There is no early return anywhere in signing that a particular
//! key value could trigger, so no "this key took a different path" signal.
//!
//! # 7. Deterministic signing concentrates the risk. Documented
//!
//! The derandomising seed is a hash of the signing key. Everything in the
//! proof is derived from it, so it is exactly as secret as the key and leaking
//! it leaks the proof's randomness entirely. [`crate::sign`] says this where a
//! caller choosing the mode will read it. The seed itself is subject to
//! finding 1 like everything else.
//!
//! # What was not done
//!
//! No timing measurements were taken. Measuring would have confirmed finding 1
//! is irrelevant to timing and finding 2 is unresolved, neither of which needs
//! a measurement, and a noisy measurement that showed nothing would have been
//! read as evidence of safety. The tests below pin the structural facts the
//! findings rest on, which is what a test can actually do here.

#[cfg(test)]
mod tests {
    use crate::keys::SecretKey;
    use crate::params::Level;
    use crate::sign::Scheme;
    use crate::testing::{fast_scheme, keys, prg, FAST_LOWMC};
    use mih_sym::lowmc::LowMcInstance;

    /// The weak LowMC instance `fast_scheme` is built on.
    fn instance() -> LowMcInstance {
        LowMcInstance::generate(FAST_LOWMC, Level::L1.instance_seed())
    }

    /// Finding 6: the number of signing operations does not depend on the key.
    ///
    /// Not a timing measurement — a structural one. Two keys at opposite
    /// extremes of Hamming weight must produce signatures of the same shape,
    /// because the proof's structure is a function of the parameters and the
    /// challenge, never of the witness. A difference here would mean some
    /// quantity in the proof was witness-dependent, which is a far worse
    /// problem than a timing leak.
    #[test]
    fn the_shape_of_a_signature_does_not_depend_on_the_key() {
        let scheme = fast_scheme();
        let width = scheme.params().key_bits();

        let all_zero = SecretKey::from_bits(Level::L1, vec![false; width]).expect("right width");
        let all_one = SecretKey::from_bits(Level::L1, vec![true; width]).expect("right width");

        let zero_public = all_zero.public_key(scheme.params(), scheme.instance());
        let one_public = all_one.public_key(scheme.params(), scheme.instance());

        let zero_sig = scheme
            .sign(&all_zero, &zero_public, b"weight", &mut prg(1))
            .expect("signing succeeds");
        let one_sig = scheme
            .sign(&all_one, &one_public, b"weight", &mut prg(1))
            .expect("signing succeeds");

        let a = zero_sig.proof().size_breakdown();
        let b = one_sig.proof().size_breakdown();
        assert_eq!(a.sealed_broadcasts, b.sealed_broadcasts);
        assert_eq!(a.masked_inputs, b.masked_inputs);
        assert_eq!(a.party_trees, b.party_trees);
        assert_eq!(a.opened_online_commitments, b.opened_online_commitments);

        // `aux` and the tree cover do differ between these two, and that is
        // correct: they follow the challenge, which follows the statement,
        // which differs because the keys do. What must not happen is a
        // dependence on the key's *weight* at fixed parameters, and the
        // components above are the ones that would show it.
        assert_eq!(scheme.verify(&zero_public, b"weight", &zero_sig), Ok(()));
        assert_eq!(scheme.verify(&one_public, b"weight", &one_sig), Ok(()));
    }

    /// Finding 6, continued: signing an all-zero key is not a special case.
    ///
    /// Worth its own test because a zero key is the value most likely to take a
    /// shortcut somewhere — an early return on an empty mask, a skipped
    /// multiplication — and because it is what a failed entropy source
    /// produces.
    #[test]
    fn an_all_zero_key_signs_and_verifies_like_any_other() {
        let scheme = fast_scheme();
        let width = scheme.params().key_bits();
        let secret = SecretKey::from_bits(Level::L1, vec![false; width]).expect("right width");
        let public = secret.public_key(scheme.params(), scheme.instance());

        let signature = scheme
            .sign(&secret, &public, b"zero", &mut prg(2))
            .expect("signing succeeds");
        scheme
            .verify(&public, b"zero", &signature)
            .expect("a zero key is still a witness");

        // And it is a witness for a non-zero image, which is the thing worth
        // checking: if LowMC mapped zero to zero the statement would be
        // trivially satisfiable.
        assert!(
            public.image().iter().any(|&bit| bit),
            "the all-zero key must not map to the all-zero image"
        );
    }

    /// Finding 4: `ct_eq` agrees with what equality would have said.
    ///
    /// The constant-time path has to be correct before it is worth anything,
    /// and a hand-written comparison is exactly the kind of code that is
    /// subtly wrong — off by one, or short-circuiting on length and reporting
    /// equal.
    #[test]
    fn the_constant_time_key_comparison_is_correct() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x61);
        let same = keys(&scheme, 0x61);
        let other = keys(&scheme, 0x62);

        assert!(pair.secret.ct_eq(&same.secret));
        assert!(!pair.secret.ct_eq(&other.secret));

        // Differing in exactly one bit, at each end and in the middle.
        for position in [0usize, 1, 63, 126, 127] {
            let mut bits = pair.secret.bits().to_vec();
            bits[position] = !bits[position];
            let altered = SecretKey::from_bits(Level::L1, bits).expect("right width");
            assert!(
                !pair.secret.ct_eq(&altered),
                "a flip at {position} went unnoticed"
            );
        }

        // Differing in level, which must not be reported as equal even when
        // the bits would match.
        let wide = SecretKey::from_bits(Level::L5, vec![false; 256]).expect("L5 width");
        let narrow = SecretKey::from_bits(Level::L1, vec![false; 128]).expect("L1 width");
        assert!(!wide.ct_eq(&narrow));
        assert!(!narrow.ct_eq(&wide));
    }

    /// Finding 5: the expensive key check is a debug assertion.
    ///
    /// Checked by cost rather than by reading: if the membership check ran in
    /// release builds, signing twice would cost two extra LowMC encryptions,
    /// and `Scheme::sign` would be measurably slower than the prover it wraps.
    /// This is a weak test and it is honest about being one — it exists so that
    /// turning the `debug_assert` into an `assert` does not go unnoticed.
    #[test]
    fn signing_does_not_recompute_the_public_key_in_release_builds() {
        if cfg!(debug_assertions) {
            return;
        }
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x63);

        let mismatched = keys(&scheme, 0x64).public;
        let result = scheme.sign(&pair.secret, &mismatched, b"mismatch", &mut prg(3));
        assert!(
            result.is_ok(),
            "release builds should not verify key membership while signing"
        );

        // And the signature it produced is a valid proof about the key the
        // signer actually holds, which is why getting this wrong is a caller
        // bug rather than a vulnerability: it fails closed at the verifier.
        let signature = result.expect("checked above");
        assert_eq!(signature.proof().output(), pair.public.image());
        assert!(scheme.verify(&mismatched, b"mismatch", &signature).is_err());
    }

    /// Finding 1, stated as a test so it cannot be forgotten.
    ///
    /// There is no way to assert "this memory was wiped" from inside safe Rust,
    /// so this asserts the next best thing: that nothing in this crate claims
    /// to wipe anything. If a `Zeroizing` wrapper ever appears, this test
    /// fails, and whoever added it has to come here and rewrite finding 1 —
    /// which is the whole point, because a partial fix documented as a full one
    /// is worse than no fix.
    #[test]
    fn no_secret_in_this_crate_is_zeroed_on_drop() {
        let sources = [
            include_str!("keys.rs"),
            include_str!("sign.rs"),
            include_str!("binding.rs"),
        ];
        for source in sources {
            assert!(
                !source.contains("Zeroizing") && !source.contains("zeroize"),
                "something now zeroes its secrets; finding 1 needs rewriting"
            );
        }
    }

    /// The scheme is reusable, which finding 3 depends on being true.
    ///
    /// If `Scheme` rebuilt the circuit per signature the cost would be a
    /// different shape and the timing discussion would be about matrix
    /// generation rather than about the online phase.
    #[test]
    fn one_scheme_signs_repeatedly_without_rebuilding_anything() {
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x65);
        let before = scheme.circuit().gates().len();

        for index in 0..3u8 {
            let signature = scheme
                .sign(&pair.secret, &pair.public, b"reuse", &mut prg(index))
                .expect("signing succeeds");
            scheme
                .verify(&pair.public, b"reuse", &signature)
                .expect("each one verifies");
        }
        assert_eq!(scheme.circuit().gates().len(), before);
    }

    /// Verification needs no secret, which is what finding 6's scope rests on.
    #[test]
    fn verification_runs_from_public_data_alone() {
        // Expressed as: a verifier built from scratch, holding only the level,
        // the public key, the message and the bytes, reaches the same verdict.
        let scheme = fast_scheme();
        let pair = keys(&scheme, 0x66);
        let signature = scheme
            .sign(&pair.secret, &pair.public, b"public", &mut prg(4))
            .expect("signing succeeds");
        let bytes = signature.to_bytes();

        let fresh = Scheme::from_parts(
            scheme.params().clone(),
            instance(),
            scheme.circuit().clone(),
        );
        fresh
            .verify_bytes(&pair.public, b"public", &bytes)
            .expect("a verifier that never saw the key");
    }
}
