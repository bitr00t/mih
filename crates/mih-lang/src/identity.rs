//! Byte-identity, carried all the way out to a signature.
//!
//! [`crate::programs`] asserts that the typed circuits equal the hand-written
//! ones gate for gate. That is the hard part, but it is not what the roadmap
//! asked for: it asked for a *prover* whose output is byte-identical. A circuit
//! is an input to the prover, and an input matching is only evidence that the
//! output will.
//!
//! So this module closes the loop. It builds proofs and a signature over the
//! typed circuits and compares the encoded bytes against the hand-written path,
//! and in one case against bytes that were frozen in Phase 4, before this
//! frontend existed.
//!
//! That last one is the test worth having. Everything else here compares two
//! things built in the same run, which catches a frontend that diverges but not
//! one that was written to match a moving target. The known-answer vectors were
//! written down a phase ago and cannot have been written to match this.
//!
//! There is no code in this module outside its tests. The identity is a
//! property of [`crate::programs`]; this is where it is checked.

#[cfg(test)]
mod tests {
    use crate::programs::{lowmc_owf_circuit, sha256_block_circuit};
    use mih_core::{Prg, SEED_LEN};
    use mih_kkw::params::Parameters;
    use mih_kkw::prove::Prover;
    use mih_sig::params::Level;
    use mih_sig::sign::Scheme;
    use mih_sym::lowmc::{LowMcInstance, LowMcParams, PICNIC_L1};
    use sha2::{Digest, Sha256};

    const SMALL: LowMcParams = LowMcParams {
        n: 48,
        k: 48,
        m: 10,
        r: 3,
    };

    fn hex(bytes: &[u8]) -> String {
        use core::fmt::Write;
        bytes.iter().fold(String::new(), |mut out, b| {
            let _ = write!(out, "{b:02x}");
            out
        })
    }

    #[test]
    fn a_kkw_proof_over_the_typed_circuit_is_byte_identical() {
        // The roadmap's requirement, stated about the prover rather than the
        // circuit. Same witness, same seed, same parameters; the only thing
        // that differs is which code built the circuit.
        let instance = LowMcInstance::generate(SMALL, [0x31; 32]);
        let plaintext: Vec<bool> = (0..SMALL.n).map(|i| i % 3 == 0).collect();
        let typed = lowmc_owf_circuit(&instance, &plaintext);
        let hand = instance.owf_circuit(&plaintext);

        let key: Vec<bool> = (0..SMALL.k).map(|i| i % 5 == 2).collect();
        let parameters = Parameters::new(128, 8, 187, 49);

        let from_typed = Prover::new(&typed, parameters)
            .prove(&key, &mut Prg::from_seed([0x77; SEED_LEN]))
            .expect("the key fits");
        let from_hand = Prover::new(&hand, parameters)
            .prove(&key, &mut Prg::from_seed([0x77; SEED_LEN]))
            .expect("the key fits");

        assert_eq!(
            from_typed.encode(),
            from_hand.encode(),
            "the encoded proofs must agree byte for byte"
        );
        assert_eq!(from_typed.encoded_len(), from_hand.encoded_len());

        // And both verify against the other's circuit, which is the statement
        // that the circuits are interchangeable and not merely similar.
        let output = typed.evaluate(&key).expect("the key fits");
        mih_kkw::verify(&hand, parameters, &output, &from_typed)
            .expect("typed proof, hand circuit");
        mih_kkw::verify(&typed, parameters, &output, &from_hand)
            .expect("hand proof, typed circuit");
    }

    #[test]
    fn a_zkboo_proof_over_the_typed_circuit_is_byte_identical() {
        // Phase 1's prover as well as Phase 3's, because the two bind the
        // circuit differently — ZKBoo commits per repetition and KKW through a
        // single challenge over all instances — and a frontend could in
        // principle satisfy one and not the other.
        let instance = LowMcInstance::generate(SMALL, [0x55; 32]);
        let plaintext: Vec<bool> = (0..SMALL.n).map(|i| i % 4 == 1).collect();
        let typed = lowmc_owf_circuit(&instance, &plaintext);
        let hand = instance.owf_circuit(&plaintext);

        let key: Vec<bool> = (0..SMALL.k).map(|i| i % 3 == 0).collect();
        let parameters = mih_zkboo::params::Parameters::new(32);

        let from_typed = mih_zkbpp::Prover::new(&typed, parameters)
            .prove(&key, &mut Prg::from_seed([0x21; SEED_LEN]))
            .expect("the key fits");
        let from_hand = mih_zkbpp::Prover::new(&hand, parameters)
            .prove(&key, &mut Prg::from_seed([0x21; SEED_LEN]))
            .expect("the key fits");

        assert_eq!(from_typed.encode(), from_hand.encode());
    }

    #[test]
    fn a_signature_over_the_typed_circuit_matches_phase_fours_frozen_bytes() {
        // The test this module exists for.
        //
        // Phase 4 froze three signatures at the real L1 parameters, by digest,
        // before this frontend was written. This builds a scheme whose circuit
        // came out of the typed frontend and reproduces them. There is no way
        // to pass this by having written the frontend to match: the bytes
        // predate it.
        let level = Level::L1;
        let params = mih_sig::for_level(level);
        let instance = LowMcInstance::generate(level.lowmc(), level.instance_seed());
        let typed = lowmc_owf_circuit(&instance, &level.plaintext());

        let scheme = Scheme::from_parts(params, instance, typed);

        for vector in mih_sig::kat::L1 {
            let pair = scheme.keypair_from_seed([vector.key_seed; 32]);
            assert_eq!(
                hex(&pair.public.to_bytes()),
                vector.public_key,
                "key {:#04x}: the public key differs, so the circuit differs",
                vector.key_seed
            );

            let signature = scheme
                .sign_deterministically(&pair.secret, &pair.public, vector.message)
                .expect("signing succeeds");
            let bytes = signature.to_bytes();

            assert_eq!(
                bytes.len(),
                vector.signature_len,
                "key {:#04x}: length differs",
                vector.key_seed
            );
            assert_eq!(
                hex(&Sha256::digest(&bytes)),
                vector.signature_sha256,
                "key {:#04x}: the signature differs",
                vector.key_seed
            );

            scheme
                .verify(&pair.public, vector.message, &signature)
                .expect("and it still verifies");
        }
    }

    #[test]
    fn the_typed_sha256_circuit_proves_the_same_statement() {
        // SHA-256 at the real size, through the prover rather than only the
        // gate comparison. One repetition is enough: the question is whether
        // the bytes agree, not whether 219 of them agree.
        let typed = sha256_block_circuit();
        let hand = mih_sym::sha256::sha256_block_circuit();
        let block = mih_sym::sha256::pad_message(b"identity");

        let parameters = mih_zkboo::params::Parameters::new(2);
        let from_typed = mih_zkbpp::Prover::new(&typed, parameters)
            .prove(&block, &mut Prg::from_seed([0x09; SEED_LEN]))
            .expect("a padded block");
        let from_hand = mih_zkbpp::Prover::new(&hand, parameters)
            .prove(&block, &mut Prg::from_seed([0x09; SEED_LEN]))
            .expect("a padded block");

        assert_eq!(from_typed.encode(), from_hand.encode());

        let statement = typed.evaluate(&block).expect("a padded block");
        mih_zkbpp::verify(&hand, parameters, &statement, &from_typed)
            .expect("typed proof against the hand-written circuit");
    }

    #[test]
    fn the_derived_decomposition_agrees_at_the_real_circuit_size() {
        // `derive` checks itself against Phase 1 on a small mixed circuit,
        // exhaustively. This checks it once on LowMC at L1, which is the
        // circuit a signature is actually produced over and 8,243 gates deep.
        // Exhaustive is impossible there; one witness at full size catches a
        // walk that only works on short circuits.
        let instance = LowMcInstance::generate(PICNIC_L1, [0x11; 32]);
        let plaintext: Vec<bool> = (0..PICNIC_L1.n)
            .map(|i| i % 7 == 0 || i % 11 == 3)
            .collect();
        let circuit = lowmc_owf_circuit(&instance, &plaintext);
        let key: Vec<bool> = (0..PICNIC_L1.k).map(|i| i % 3 == 0).collect();

        let mut prg = Prg::from_seed([0x64; SEED_LEN]);
        let sharing = mih_zkboo::share::Sharing::split(&key, &mut prg);
        let and_gates = circuit.and_gates() as usize;
        let tape_bits: [Vec<bool>; 3] = core::array::from_fn(|_| prg.next_bits(and_gates));
        let tapes = mih_zkboo::decompose::Tapes::from_bits(tape_bits.clone());
        let share_bits: [Vec<bool>; 3] =
            core::array::from_fn(|party| sharing.share(party).to_vec());

        let mine = crate::derive::execute(&circuit, &share_bits, &tape_bits).expect("shapes agree");
        let theirs =
            mih_zkboo::decompose::execute(&circuit, &sharing, &tapes).expect("shapes agree");

        for party in 0..3 {
            assert_eq!(
                mine.and_outputs(party),
                theirs.and_outputs(party),
                "party {party}"
            );
        }
        assert_eq!(
            mine.reconstructed(),
            circuit.evaluate(&key).expect("the key fits")
        );
    }
}
