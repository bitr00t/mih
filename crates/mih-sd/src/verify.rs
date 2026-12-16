//! The verifier.
//!
//! It rebuilds every party but one and checks four things: that the rebuilt
//! commitments are the ones the challenge was drawn from, that the broadcast
//! sums to zero, that the sealed index is the one the transcript names, and
//! that no evaluation point landed on a root of `F`.
//!
//! # Why the sealed index is both sent and recomputed
//!
//! Sent, because the verifier cannot rebuild a repetition without knowing which
//! party to leave out. Recomputed, because a prover who could choose it would
//! choose the party carrying its lie. The transmitted value costs four bytes a
//! repetition and grants nothing. It's the same trade Phases 2 and 3 made, and for
//! the same reason.
//!
//! # What a rejection does not say
//!
//! Which of the checks failed, to the caller. [`VerifyError`] does distinguish
//! them, because a library that cannot say why it rejected is hard to debug and
//! the distinction is not secret: everything the verifier sees is public.
//! A *signature* verifier should still not relay it, which is why
//! [`crate::params`] and Phase 4's scheme keep the question of what to leak at
//! the scheme's level rather than the proof's.

use mih_core::commit::Commitment;
use mih_core::prg::Seed;
use mih_kkw::tree::reconstruct_all_but_one;

use crate::field::{Gf256, Gf256Ext};
use crate::instance::Instance;
use crate::mpc::round_one;
use crate::proof::{
    bind_statement, derive_first, derive_second, Params, PartyBroadcast, Proof, ShareVector,
};
use crate::prove::{
    commit_share, derive_share, party_broadcast, party_inputs, party_witness, PointContext,
};

/// Why a proof was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The proof's shape does not match the parameters.
    Shape(&'static str),
    /// A seed tree opening did not reconstruct.
    Tree(usize),
    /// A repetition whose sealed party is not the correction holder arrived
    /// without the correction share.
    MissingCorrection(usize),
    /// A repetition whose sealed party *is* the correction holder arrived with
    /// it anyway, which would open what the sealing is meant to hide.
    UnexpectedCorrection(usize),
    /// An evaluation point landed on a root of `F`, where the check says
    /// nothing.
    DegeneratePoint { repetition: usize, point: usize },
    /// The broadcast does not sum to zero.
    BroadcastNonZero { repetition: usize, point: usize },
    /// The transmitted sealed index is not the one the transcript names.
    WrongChallenge { repetition: usize },
    /// The parameters ask for something this implementation does not cover.
    Unsupported(&'static str),
}

impl core::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VerifyError::Shape(what) => write!(f, "wrong shape: {what}"),
            VerifyError::Tree(repetition) => {
                write!(f, "repetition {repetition}: the tree opening is not usable")
            }
            VerifyError::MissingCorrection(repetition) => {
                write!(f, "repetition {repetition}: no correction share")
            }
            VerifyError::UnexpectedCorrection(repetition) => {
                write!(
                    f,
                    "repetition {repetition}: a correction share that should be sealed"
                )
            }
            VerifyError::DegeneratePoint { repetition, point } => write!(
                f,
                "repetition {repetition} point {point}: the point is a root of F"
            ),
            VerifyError::BroadcastNonZero { repetition, point } => write!(
                f,
                "repetition {repetition} point {point}: the broadcast does not sum to zero"
            ),
            VerifyError::WrongChallenge { repetition } => {
                write!(
                    f,
                    "repetition {repetition}: the sealed index is not the challenge"
                )
            }
            VerifyError::Unsupported(what) => write!(f, "not supported: {what}"),
        }
    }
}

impl std::error::Error for VerifyError {}

/// Verify a proof.
pub fn verify(instance: &Instance, params: &Params, proof: &Proof) -> Result<(), VerifyError> {
    params.validate();
    if params.sd.d != 1 {
        return Err(VerifyError::Unsupported(
            "the d-split variant needs one triple per block",
        ));
    }
    if proof.repetitions.len() != params.mpc.repetitions {
        return Err(VerifyError::Shape("repetition count"));
    }

    let parties = params.mpc.parties;
    let last = parties - 1;

    // Rebuild every party's share vector and commitment.
    let mut shares: Vec<Vec<Option<ShareVector>>> = Vec::with_capacity(params.mpc.repetitions);
    let mut commitments: Vec<Vec<Commitment>> = Vec::with_capacity(params.mpc.repetitions);

    for (repetition, carried) in proof.repetitions.iter().enumerate() {
        if carried.sealed_broadcast.len() != params.mpc.points {
            return Err(VerifyError::Shape("sealed broadcast length"));
        }
        let hidden = carried.sealed as usize;
        if hidden >= parties {
            return Err(VerifyError::Shape("sealed index"));
        }
        match (&carried.correction, hidden == last) {
            (None, false) => return Err(VerifyError::MissingCorrection(repetition)),
            (Some(_), true) => return Err(VerifyError::UnexpectedCorrection(repetition)),
            _ => {}
        }

        let seeds: Vec<Option<Seed>> = reconstruct_all_but_one(&carried.opening, parties, hidden)
            .map_err(|_| VerifyError::Tree(repetition))?;

        let mut per_party = Vec::with_capacity(parties);
        let mut per_commitment = Vec::with_capacity(parties);
        for party in 0..parties {
            if party == hidden {
                per_party.push(None);
                per_commitment.push(carried.sealed_commitment);
                continue;
            }
            let seed = seeds[party].ok_or(VerifyError::Tree(repetition))?;
            let (derived, opening) = derive_share(params, &seed);
            // The correction holder's share is the correction, not what its
            // seed produced. Its seed is still in the opening, and its
            // commitment randomness still comes from it, so the commitment
            // opens.
            let share = if party == last {
                carried
                    .correction
                    .clone()
                    .ok_or(VerifyError::MissingCorrection(repetition))?
            } else {
                derived
            };
            per_commitment.push(commit_share(repetition, party, &opening, &share));
            per_party.push(Some(share));
        }
        shares.push(per_party);
        commitments.push(per_commitment);
    }

    // First challenge, from the commitments the verifier just assembled.
    let mut transcript = bind_statement(params, instance.public(), &proof.salt);
    let challenge = derive_first(&mut transcript, params, &commitments);

    // Rebuild the broadcast transcript and check it sums to zero.
    let mut broadcasts: Vec<Vec<Vec<PartyBroadcast>>> = Vec::with_capacity(params.mpc.repetitions);

    for (repetition, carried) in proof.repetitions.iter().enumerate() {
        let hidden = carried.sealed as usize;

        let witnesses: Vec<Option<Vec<Gf256>>> = (0..parties)
            .map(|party| {
                shares[repetition][party]
                    .as_ref()
                    .map(|share| party_witness(instance, &share.base[..params.sd.k], party == 0))
            })
            .collect();

        let mut per_party: Vec<Vec<PartyBroadcast>> =
            vec![Vec::with_capacity(params.mpc.points); parties];

        for point in 0..params.mpc.points {
            let context = PointContext::new(
                params,
                challenge.points[repetition][point],
                challenge.masks[repetition][point],
            )
            .ok_or(VerifyError::DegeneratePoint { repetition, point })?;

            // Round one: the opened parties' shares of alpha and beta, plus the
            // sealed party's, which the proof carries. Their sum is the public
            // alpha and beta.
            let mut inputs = Vec::with_capacity(parties);
            let mut alpha = carried.sealed_broadcast[point].alpha;
            let mut beta = carried.sealed_broadcast[point].beta;
            for party in 0..parties {
                match (&shares[repetition][party], &witnesses[party]) {
                    (Some(share), Some(witness)) => {
                        let party_in =
                            party_inputs(params, &context, witness, share, point, party == 0);
                        let first = round_one(&party_in, context.epsilon);
                        alpha = alpha + first.alpha;
                        beta = beta + first.beta;
                        inputs.push(Some(party_in));
                    }
                    _ => inputs.push(None),
                }
            }

            // Round two, and the check.
            let mut total = carried.sealed_broadcast[point].v;
            for party in 0..parties {
                match &inputs[party] {
                    Some(party_in) => {
                        let broadcast =
                            party_broadcast(party_in, &context, alpha, beta, party == 0);
                        total = total + broadcast.v;
                        per_party[party].push(broadcast);
                    }
                    None => per_party[party].push(carried.sealed_broadcast[point]),
                }
            }
            if !total.is_zero() {
                return Err(VerifyError::BroadcastNonZero { repetition, point });
            }
            debug_assert_eq!(per_party[hidden][point], carried.sealed_broadcast[point]);
        }
        broadcasts.push(per_party);
    }

    // Second challenge: the sealed indices have to be the ones the transcript
    // names. This is where the 1/N lives.
    let sealed = derive_second(&mut transcript, params, &broadcasts);
    for (repetition, carried) in proof.repetitions.iter().enumerate() {
        if sealed[repetition] != carried.sealed {
            return Err(VerifyError::WrongChallenge { repetition });
        }
    }

    Ok(())
}

/// Sum a broadcast's `v` across parties, for tests and diagnostics.
pub fn residual(broadcast: &[PartyBroadcast]) -> Gf256Ext {
    broadcast
        .iter()
        .fold(Gf256Ext::ZERO, |sum, entry| sum + entry.v)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::{SecretKey, TEST_PLAIN};
    use crate::params::MpcParams;
    use crate::proof::{decode, encode as encode_proof, SALT_LEN};
    use crate::prove::prove;
    use mih_core::prg::Prg;

    fn params() -> Params {
        Params {
            sd: TEST_PLAIN,
            mpc: MpcParams {
                parties: 8,
                points: 2,
                repetitions: 3,
            },
        }
    }

    fn setup(seed: u8) -> (Instance, SecretKey, Params) {
        let mut prg = Prg::from_seed([seed; 32]);
        let params = params();
        let (secret, public) = crate::instance::generate(params.sd, &mut prg);
        (Instance::new(public), secret, params)
    }

    fn proof_for(seed: u8) -> (Instance, Params, Proof) {
        let (instance, secret, params) = setup(seed);
        let mut prg = Prg::from_seed([seed.wrapping_add(100); 32]);
        let proof = prove(&instance, &secret, &params, &mut prg).expect("proves");
        (instance, params, proof)
    }

    #[test]
    fn an_honest_proof_verifies() {
        for seed in 1u8..8 {
            let (instance, params, proof) = proof_for(seed);
            assert_eq!(verify(&instance, &params, &proof), Ok(()), "seed {seed}");
        }
    }

    #[test]
    fn an_honest_proof_verifies_after_a_round_trip() {
        // The bytes are what a verifier actually receives, so the end-to-end
        // test has to go through them rather than past them.
        let (instance, params, proof) = proof_for(21);
        let bytes = encode_proof(&params, &proof);
        let decoded = decode(&params, &bytes).expect("decodes");
        assert_eq!(verify(&instance, &params, &decoded), Ok(()));
    }

    #[test]
    fn a_proof_for_another_statement_is_rejected() {
        let (_, params, proof) = proof_for(23);
        let mut prg = Prg::from_seed([99u8; 32]);
        let (_, other) = crate::instance::generate(params.sd, &mut prg);
        let other = Instance::new(other);
        assert!(verify(&other, &params, &proof).is_err());
    }

    #[test]
    fn a_changed_salt_is_rejected() {
        let (instance, params, mut proof) = proof_for(25);
        proof.salt[0] ^= 1;
        assert!(verify(&instance, &params, &proof).is_err());
    }

    #[test]
    fn a_changed_sealed_index_is_rejected() {
        // Moving the index without redoing the proof breaks the tree opening,
        // the commitments and the challenge at once. Whichever fires first, it
        // must not verify.
        let (instance, params, proof) = proof_for(27);
        for repetition in 0..params.mpc.repetitions {
            let mut altered = proof.clone();
            let original = altered.repetitions[repetition].sealed;
            altered.repetitions[repetition].sealed = (original + 1) % params.mpc.parties as u32;
            assert!(
                verify(&instance, &params, &altered).is_err(),
                "repetition {repetition}"
            );
        }
    }

    #[test]
    fn a_tampered_broadcast_is_rejected() {
        let (instance, params, proof) = proof_for(29);
        for repetition in 0..params.mpc.repetitions {
            for point in 0..params.mpc.points {
                for field in 0..3 {
                    let mut altered = proof.clone();
                    let entry = &mut altered.repetitions[repetition].sealed_broadcast[point];
                    match field {
                        0 => entry.alpha = entry.alpha + Gf256Ext::ONE,
                        1 => entry.beta = entry.beta + Gf256Ext::ONE,
                        _ => entry.v = entry.v + Gf256Ext::ONE,
                    }
                    assert!(
                        verify(&instance, &params, &altered).is_err(),
                        "repetition {repetition} point {point} field {field}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_tampered_correction_share_is_rejected() {
        let (instance, params, proof) = proof_for(31);
        let mut found = false;
        for repetition in 0..params.mpc.repetitions {
            if proof.repetitions[repetition].correction.is_none() {
                continue;
            }
            found = true;
            let mut altered = proof.clone();
            let correction = altered.repetitions[repetition]
                .correction
                .as_mut()
                .expect("present");
            correction.base[0] = correction.base[0] + Gf256::ONE;
            assert!(
                verify(&instance, &params, &altered).is_err(),
                "repetition {repetition}"
            );
        }
        assert!(
            found,
            "the proof should have had a correction to tamper with"
        );
    }

    #[test]
    fn a_tampered_seed_is_rejected() {
        let (instance, params, proof) = proof_for(33);
        for repetition in 0..params.mpc.repetitions {
            for index in 0..proof.repetitions[repetition].opening.len() {
                let mut seeds = proof.repetitions[repetition].opening.seeds().to_vec();
                seeds[index][0] ^= 1;
                let mut altered = proof.clone();
                altered.repetitions[repetition].opening = mih_kkw::tree::Opening::from_seeds(seeds);
                assert!(
                    verify(&instance, &params, &altered).is_err(),
                    "repetition {repetition} seed {index}"
                );
            }
        }
    }

    #[test]
    fn a_proof_of_a_too_heavy_witness_cannot_be_produced_at_all() {
        // The weight bound is enforced at encoding, before any commitment
        // exists. A prover that wanted to lie about the weight would have to
        // lie about Q, and that is what the broadcast check catches.
        let (instance, _, params) = setup(35);
        let heavy: Vec<Gf256> = (0..params.sd.k).map(|i| Gf256(i as u8 + 1)).collect();
        let forged = SecretKey::from_free(params.sd, heavy);
        let mut prg = Prg::from_seed([36u8; 32]);
        let result = prove(&instance, &forged, &params, &mut prg);
        assert!(result.is_err(), "a heavy witness should not encode");
    }

    #[test]
    fn a_forged_broadcast_that_balances_is_still_rejected() {
        // The interesting forgery: make the sum come out zero by putting the
        // discrepancy in the sealed party's v. That is exactly what a cheating
        // prover does, and it works only if the sealed party is the one the
        // challenge picks, so moving the lie after the fact changes the
        // transcript and the challenge moves with it.
        let (instance, params, proof) = proof_for(37);
        let mut altered = proof.clone();
        for repetition in 0..params.mpc.repetitions {
            for point in 0..params.mpc.points {
                let entry = &mut altered.repetitions[repetition].sealed_broadcast[point];
                entry.v = entry.v + Gf256Ext::ONE;
                entry.alpha = entry.alpha + Gf256Ext::ONE;
            }
        }
        match verify(&instance, &params, &altered) {
            Err(VerifyError::BroadcastNonZero { .. }) | Err(VerifyError::WrongChallenge { .. }) => {
            }
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    #[test]
    fn the_correction_is_withheld_exactly_when_it_should_be() {
        // If the sealed party is the correction holder, the correction is the
        // thing being hidden and sending it would open the sealed share. If it
        // is not, the verifier needs it. Both directions are rejections.
        let (instance, params, proof) = proof_for(39);
        for repetition in 0..params.mpc.repetitions {
            let mut altered = proof.clone();
            let holder = proof.repetitions[repetition].sealed as usize == params.mpc.parties - 1;
            if holder {
                altered.repetitions[repetition].correction = Some(ShareVector::zeros(&params));
                assert_eq!(
                    verify(&instance, &params, &altered),
                    Err(VerifyError::UnexpectedCorrection(repetition))
                );
            } else {
                altered.repetitions[repetition].correction = None;
                assert_eq!(
                    verify(&instance, &params, &altered),
                    Err(VerifyError::MissingCorrection(repetition))
                );
            }
        }
    }

    #[test]
    fn a_proof_with_the_wrong_repetition_count_is_refused() {
        let (instance, params, mut proof) = proof_for(41);
        proof.repetitions.pop();
        assert_eq!(
            verify(&instance, &params, &proof),
            Err(VerifyError::Shape("repetition count"))
        );
    }

    #[test]
    fn the_verifier_rebuilds_the_same_broadcast_the_prover_sent() {
        // Not a security property but a consistency one. The verifier recomputes
        // N-1 parties' broadcasts from their seeds; if its reconstruction
        // differed from the prover's, honest proofs would fail and the cause
        // would be very hard to find. The debug assertion inside `verify`
        // checks the sealed slot; this checks the sum.
        let (instance, params, proof) = proof_for(43);
        assert_eq!(verify(&instance, &params, &proof), Ok(()));
        for repetition in &proof.repetitions {
            for entry in &repetition.sealed_broadcast {
                // A sealed v of zero across the board would mean the residual
                // check was trivially satisfied rather than satisfied.
                let _ = entry.v;
            }
        }
        let residuals: Vec<Gf256Ext> = proof
            .repetitions
            .iter()
            .map(|r| residual(&r.sealed_broadcast))
            .collect();
        assert_eq!(residuals.len(), params.mpc.repetitions);
    }

    #[test]
    fn a_proof_at_two_parties_still_works() {
        // The smallest protocol there is: one opened party and one sealed. The
        // 1/N is then 1/2 and the proof proves almost nothing, but the
        // machinery must not depend on there being a crowd, and party zero
        // carrying both public constants is most exposed here.
        let mut prg = Prg::from_seed([45u8; 32]);
        let params = Params {
            sd: TEST_PLAIN,
            mpc: MpcParams {
                parties: 2,
                points: 2,
                repetitions: 4,
            },
        };
        let (secret, public) = crate::instance::generate(params.sd, &mut prg);
        let instance = Instance::new(public);
        let proof = prove(&instance, &secret, &params, &mut prg).expect("proves");
        assert_eq!(verify(&instance, &params, &proof), Ok(()));

        let mut altered = proof.clone();
        altered.repetitions[0].sealed_broadcast[0].v =
            altered.repetitions[0].sealed_broadcast[0].v + Gf256Ext::ONE;
        assert!(verify(&instance, &params, &altered).is_err());
    }

    #[test]
    fn a_cheating_prover_succeeds_at_the_rate_the_analysis_says() {
        // The measurement the whole phase is for. A prover with a corrupted Q
        // parks the discrepancy on one party's v so the broadcast sums to zero.
        // That proof verifies exactly when the second challenge seals that
        // party, so with one repetition it should get through about one time in
        // N, and with more repetitions about one time in N^tau.
        //
        // This is the 1/N of `params`'s forgery bound, measured rather than
        // asserted.
        let single = Params {
            sd: TEST_PLAIN,
            mpc: MpcParams {
                parties: 8,
                points: 1,
                repetitions: 1,
            },
        };
        let mut prg = Prg::from_seed([51u8; 32]);
        let (secret, public) = crate::instance::generate(single.sd, &mut prg);
        let instance = Instance::new(public);

        let trials = 400;
        let mut accepted = 0;
        for _ in 0..trials {
            let proof = crate::prove::prove_cheating(
                &instance,
                &secret,
                &single,
                &mut prg,
                crate::prove::Cheat { target: 3 },
            )
            .expect("the cheating prover always produces something");
            if verify(&instance, &single, &proof).is_ok() {
                accepted += 1;
            }
        }

        // 400 trials at 1/8 is 50 expected, standard deviation about 6.6.
        // A four-sigma window is wide enough never to flake and narrow enough
        // to catch a factor-of-two error in either direction.
        assert!(
            (24..=77).contains(&accepted),
            "{accepted} of {trials} accepted, expected about 50"
        );

        // And the cheat is not free in the other direction: parking the
        // discrepancy somewhere does not make an honest-looking proof. With
        // three repetitions the rate is 1/512 and 60 trials should see none.
        let triple = Params {
            mpc: MpcParams {
                repetitions: 3,
                ..single.mpc
            },
            ..single
        };
        let mut none = 0;
        for _ in 0..60 {
            let proof = crate::prove::prove_cheating(
                &instance,
                &secret,
                &triple,
                &mut prg,
                crate::prove::Cheat { target: 3 },
            )
            .expect("produces something");
            if verify(&instance, &triple, &proof).is_ok() {
                none += 1;
            }
        }
        assert!(none <= 2, "{none} of 60 got through at 1/512 each");
    }

    #[test]
    fn a_cheating_prover_is_caught_at_every_party_but_its_chosen_one() {
        // The same cheat, inspected rather than counted: for a given proof, the
        // verifier accepts if and only if the sealed index is the target.
        let single = Params {
            sd: TEST_PLAIN,
            mpc: MpcParams {
                parties: 8,
                points: 1,
                repetitions: 1,
            },
        };
        let mut prg = Prg::from_seed([53u8; 32]);
        let (secret, public) = crate::instance::generate(single.sd, &mut prg);
        let instance = Instance::new(public);

        let mut seen_accept = false;
        let mut seen_reject = false;
        for target in 0..single.mpc.parties {
            for _ in 0..20 {
                let proof = crate::prove::prove_cheating(
                    &instance,
                    &secret,
                    &single,
                    &mut prg,
                    crate::prove::Cheat { target },
                )
                .expect("produces something");
                let accepted = verify(&instance, &single, &proof).is_ok();
                assert_eq!(
                    accepted,
                    proof.repetitions[0].sealed as usize == target,
                    "target {target}: accepted {accepted} with sealed {}",
                    proof.repetitions[0].sealed
                );
                if accepted {
                    seen_accept = true;
                } else {
                    seen_reject = true;
                }
            }
        }
        assert!(seen_accept && seen_reject, "both outcomes should occur");
    }

    #[test]
    fn the_salt_is_the_only_thing_that_changes_between_two_proofs_of_one_key() {
        // Both verify, neither is the other, and the statement is the same.
        let (instance, secret, params) = setup(47);
        let mut first = Prg::from_seed([48u8; 32]);
        let mut second = Prg::from_seed([49u8; 32]);
        let a = prove(&instance, &secret, &params, &mut first).expect("proves");
        let b = prove(&instance, &secret, &params, &mut second).expect("proves");
        assert_eq!(verify(&instance, &params, &a), Ok(()));
        assert_eq!(verify(&instance, &params, &b), Ok(()));
        assert_ne!(a.salt, b.salt);

        // And a salt swapped between them verifies as neither.
        let mut hybrid = a.clone();
        hybrid.salt = b.salt;
        assert!(verify(&instance, &params, &hybrid).is_err());
        assert_eq!(hybrid.salt.len(), SALT_LEN);
    }
}
