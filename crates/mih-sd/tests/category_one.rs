//! The published Category 1 parameters, end to end.
//!
//! The unit tests run on a 20-entry instance because they run a few hundred
//! times. This runs once, at `m = 230, k = 126, w = 79` with 256 parties and 17
//! repetitions, because a protocol that only works at toy sizes is not a
//! protocol. It also checks the size the structure predicts against a file
//! rather than against a formula.
//!
//! It takes about 0.8 seconds a side in release and twelve in debug. The
//! difference is the base field multiply, which is a carry-less loop rather
//! than a table. Phase 5 established that the debug profile gets run too, so
//! the figure is recorded here rather than discovered later.

use mih_core::prg::Prg;
use mih_sd::instance::{generate, Instance, SDITH_L1_GF256};
use mih_sd::params::{forgery_bits, MpcParams};
use mih_sd::proof::{breakdown, decode, encode, expected_size, Params};
use mih_sd::prove::{prove, prove_cheating, Cheat};
use mih_sd::verify::verify;

fn category_one() -> Params {
    Params {
        sd: SDITH_L1_GF256,
        mpc: MpcParams {
            parties: 256,
            points: 3,
            repetitions: 17,
        },
    }
}

#[test]
fn the_published_parameters_prove_and_verify() {
    let params = category_one();
    params.validate();
    assert!(
        forgery_bits(params.sd, params.mpc) >= 128.0,
        "these parameters should reach 128 bits"
    );

    let mut prg = Prg::from_seed([1u8; 32]);
    let (secret, public) = generate(params.sd, &mut prg);
    let instance = Instance::new(public);

    let proof = prove(&instance, &secret, &params, &mut prg).expect("proves");
    assert_eq!(verify(&instance, &params, &proof), Ok(()));

    // Through the bytes, which is what a verifier actually receives.
    let bytes = encode(&params, &proof);
    let decoded = decode(&params, &bytes).expect("decodes");
    assert_eq!(verify(&instance, &params, &decoded), Ok(()));

    // The size, measured and not modelled.
    assert_eq!(bytes.len(), 11_201);
    assert_eq!(bytes.len(), expected_size(&params));
    let parts = breakdown(&params, &proof);
    assert_eq!(parts.total(), bytes.len());
    assert_eq!(parts.openings, 17 * (8 + 8 * 32));
    assert_eq!(parts.corrections, 17 * (1 + 126 + 2 * 79 + 9 * 4));
}

#[test]
fn a_tampered_proof_at_full_size_is_rejected() {
    // The toy-size tests cover the tampering cases one by one. This checks the
    // same thing survives the real parameter set, where the correction share is
    // 320 bytes rather than 28 and a single byte of it is a much smaller part
    // of the whole.
    let params = category_one();
    let mut prg = Prg::from_seed([2u8; 32]);
    let (secret, public) = generate(params.sd, &mut prg);
    let instance = Instance::new(public);
    let proof = prove(&instance, &secret, &params, &mut prg).expect("proves");

    let bytes = encode(&params, &proof);
    for position in [0usize, 33, 100, bytes.len() / 2, bytes.len() - 1] {
        let mut altered = bytes.clone();
        altered[position] ^= 1;
        let rejected = match decode(&params, &altered) {
            Ok(decoded) => verify(&instance, &params, &decoded).is_err(),
            Err(_) => true,
        };
        assert!(rejected, "a flipped bit at {position} was accepted");
    }
}

#[test]
fn a_cheating_prover_does_not_get_through_at_full_size() {
    // At 256 parties and 17 repetitions the cheat of parking the discrepancy on
    // one party succeeds with probability 2^-136. A handful of attempts is not
    // a measurement of that rate. It's a check that the machinery producing
    // the rate is wired up at the real parameters too, where the toy tests
    // measured it at 1/8.
    let params = category_one();
    let mut prg = Prg::from_seed([3u8; 32]);
    let (secret, public) = generate(params.sd, &mut prg);
    let instance = Instance::new(public);

    for target in [0usize, 1, 255] {
        let proof = prove_cheating(&instance, &secret, &params, &mut prg, Cheat { target })
            .expect("produces something");
        assert!(
            verify(&instance, &params, &proof).is_err(),
            "a cheating proof targeting party {target} was accepted"
        );
    }
}
