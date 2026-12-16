//! The prover, and the party machinery the verifier re-runs.
//!
//! The verifier's whole job is to redo what the prover did for every party but
//! one, so the functions that build a party live here and both sides call
//! them. Two implementations of "what party `i` holds" would be two protocols.
//!
//! # The two public constants
//!
//! Phase 1 established the rule for additive sharing: a linear function can be
//! applied share by share, an affine one has a constant that exactly one party
//! must carry. Both appear here.
//!
//! The witness is the obvious one. Parties share the free part `x_A`, and the
//! rest follows from `x_B = y - H'·x_A`. The matrix part is linear and applies
//! to each share; the syndrome `y` is a public constant and goes to party zero
//! alone.
//!
//! The second is easy to miss. `Q` is monic of degree `w`, so its leading
//! coefficient is the public `1`, and only the lower coefficients are shared.
//! Party zero adds `r^w` when evaluating; the others do not. Leave that out and
//! every party's `Q(r)` is short by the same amount, the sum is off by `N·r^w`,
//! and at odd `N`, the parity [`crate::mpc`] already got wrong once, the
//! error vanishes and the bug hides.
//!
//! # Degenerate challenges
//!
//! The evaluation points come from a hash and nothing stops one from landing on
//! a root of `F`. There the check is vacuous: `F(r) = 0` makes `z` zero whatever
//! `P` is, so the identity says nothing. [`crate::mpc`] has a test for it.
//!
//! A point also cannot be used to evaluate `S`, since the Lagrange denominators
//! run through `r - gamma_i`.
//!
//! So such a proof is refused rather than accepted, and the prover draws a
//! fresh salt and tries again. The chance is `m/|K|` a point, about `2^-24`
//! here and `2^-18.5` across a whole Category 1 proof. Small enough never to
//! be seen and large enough that leaving it to chance would be a bug waiting
//! for a few hundred thousand signatures.

use mih_core::commit::{commit, Commitment, Position, OPENING_LEN};
use mih_core::prg::{Prg, Seed};
use mih_kkw::tree::SeedTree;

use crate::encode::{encode, evaluation_points, vanishing, EncodeError};
use crate::field::{Gf256, Gf256Ext};
use crate::instance::{Instance, SecretKey};
use crate::mpc::{round_one, round_two, Inputs, Triple};
use crate::poly::Poly;
use crate::proof::{
    bind_statement, derive_first, derive_second, Params, PartyBroadcast, Proof, Repetition,
    ShareVector, SALT_LEN,
};

/// How many salts the prover will try before giving up.
///
/// Each attempt fails with probability about `2^-18.5` at Category 1, so eight
/// is far past paranoid; the point of the bound is that the loop terminates.
pub const SALT_ATTEMPTS: usize = 8;

/// What can stop a proof being produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The witness does not satisfy the statement.
    NotAWitness,
    /// The witness is over the weight bound, or the wrong length.
    Encoding(EncodeError),
    /// Every salt produced a challenge on a root of `F`.
    NoUsableSalt,
    /// The parameters ask for something this implementation does not cover.
    Unsupported(&'static str),
}

impl core::fmt::Display for ProveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ProveError::NotAWitness => write!(f, "the secret does not satisfy the syndrome"),
            ProveError::Encoding(error) => write!(f, "{error}"),
            ProveError::NoUsableSalt => {
                write!(f, "no salt gave a challenge off the roots of F")
            }
            ProveError::Unsupported(what) => write!(f, "not supported: {what}"),
        }
    }
}

impl std::error::Error for ProveError {}

/// Derive one party's share vector and commitment randomness from its leaf
/// seed.
///
/// The opening randomness comes from the same seed as the shares, so revealing
/// the seed reveals both and the commitment opens; and a sealed party's
/// randomness stays sealed with it.
pub fn derive_share(params: &Params, seed: &Seed) -> (ShareVector, [u8; OPENING_LEN]) {
    let mut prg = Prg::from_seed(*seed);
    let opening = prg.next_bytes::<OPENING_LEN>();
    let base = (0..params.base_width())
        .map(|_| Gf256(prg.next_bytes::<1>()[0]))
        .collect();
    let ext = (0..params.ext_width())
        .map(|_| Gf256Ext::from_bytes(prg.next_bytes::<4>()))
        .collect();
    (ShareVector { base, ext }, opening)
}

/// Commit to a party's share vector.
pub fn commit_share(
    repetition: usize,
    party: usize,
    opening: &[u8; OPENING_LEN],
    share: &ShareVector,
) -> Commitment {
    let mut bytes = Vec::with_capacity(share.base.len() + share.ext.len() * 4);
    for element in &share.base {
        bytes.push(element.0);
    }
    for element in &share.ext {
        bytes.extend_from_slice(&element.to_bytes());
    }
    commit(
        opening,
        Position {
            repetition: repetition as u32,
            party: party as u32,
        },
        &bytes,
    )
}

/// One party's share of the full witness.
///
/// Linear in the party's share of `x_A`, plus the public syndrome for party
/// zero alone.
pub fn party_witness(instance: &Instance, free: &[Gf256], carries_constant: bool) -> Vec<Gf256> {
    let params = instance.params();
    let matrix = instance.matrix();
    let mut full = Vec::with_capacity(params.m);
    full.extend_from_slice(free);
    for row in 0..params.syndrome_len() {
        let mut acc = if carries_constant {
            instance.public().syndrome()[row]
        } else {
            Gf256::ZERO
        };
        for column in 0..params.k {
            acc = acc - matrix[row * params.k + column] * free[column];
        }
        full.push(acc);
    }
    full
}

/// The Lagrange basis of the evaluation points, evaluated at `r`.
///
/// `L_j(r) = F(r) / ((r - gamma_j) * prod_{i != j} (gamma_j - gamma_i))`.
/// Returns `None` when `r` is one of the points, which makes the whole check
/// vacuous and is refused by both sides.
pub fn lagrange_at(points: &[Gf256], r: Gf256Ext) -> Option<Vec<Gf256Ext>> {
    let mut f_at_r = Gf256Ext::ONE;
    for point in points {
        f_at_r = f_at_r * (r - Gf256Ext::from_base(*point));
    }
    if f_at_r.is_zero() {
        return None;
    }

    let mut basis = Vec::with_capacity(points.len());
    for (j, point_j) in points.iter().enumerate() {
        let mut denominator = Gf256::ONE;
        for (i, point_i) in points.iter().enumerate() {
            if i != j {
                denominator = denominator * (*point_j - *point_i);
            }
        }
        let shifted = r - Gf256Ext::from_base(*point_j);
        // Both inverses exist: `f_at_r` being non-zero means no `r - gamma_j`
        // is zero, and the evaluation points are distinct so no denominator
        // is either.
        let shifted = shifted.inverse().expect("r is not an evaluation point");
        let denominator = Gf256Ext::from_base(denominator)
            .inverse()
            .expect("the evaluation points are distinct");
        basis.push(f_at_r * shifted * denominator);
    }
    Some(basis)
}

/// What both sides need at one evaluation point, computed once per repetition
/// rather than once per party.
#[derive(Clone, Debug)]
pub struct PointContext {
    /// The point itself.
    pub r: Gf256Ext,
    /// The mask.
    pub epsilon: Gf256Ext,
    /// `F(r)`.
    pub f_at_r: Gf256Ext,
    /// The Lagrange basis at `r`.
    pub basis: Vec<Gf256Ext>,
    /// `r^w`, the public leading term of the monic `Q`.
    pub leading: Gf256Ext,
}

impl PointContext {
    /// Build the context, or `None` if `r` is a root of `F`.
    pub fn new(params: &Params, r: Gf256Ext, epsilon: Gf256Ext) -> Option<Self> {
        let points = evaluation_points(params.sd.m);
        let basis = lagrange_at(&points, r)?;
        let f_at_r = vanishing(params.sd).evaluate_ext(r);
        debug_assert!(!f_at_r.is_zero());
        Some(PointContext {
            r,
            epsilon,
            f_at_r,
            basis,
            leading: r.pow(params.sd.w as u64),
        })
    }
}

/// One party's MPC inputs at one point.
pub fn party_inputs(
    params: &Params,
    context: &PointContext,
    witness: &[Gf256],
    share: &ShareVector,
    point_index: usize,
    carries_constant: bool,
) -> Inputs {
    let mut s = Gf256Ext::ZERO;
    for (value, basis) in witness.iter().zip(context.basis.iter()) {
        s = s + basis.scale(*value);
    }

    let mut q = horner(
        &share.base[params.q_offset()..params.q_offset() + params.sd.w],
        context.r,
    );
    if carries_constant {
        q = q + context.leading;
    }
    let p = horner(
        &share.base[params.p_offset()..params.p_offset() + params.sd.w],
        context.r,
    );

    let base = 3 * point_index;
    Inputs {
        s,
        q,
        p,
        triple: Triple {
            a: share.ext[base],
            b: share.ext[base + 1],
            c: share.ext[base + 2],
        },
    }
}

/// Horner over base-field coefficients at an extension point, lowest first.
fn horner(coefficients: &[Gf256], r: Gf256Ext) -> Gf256Ext {
    let mut acc = Gf256Ext::ZERO;
    for coefficient in coefficients.iter().rev() {
        acc = acc * r + Gf256Ext::from_base(*coefficient);
    }
    acc
}

/// One party's full broadcast at one point.
pub fn party_broadcast(
    inputs: &Inputs,
    context: &PointContext,
    alpha: Gf256Ext,
    beta: Gf256Ext,
    carries_constant: bool,
) -> PartyBroadcast {
    let first = round_one(inputs, context.epsilon);
    PartyBroadcast {
        alpha: first.alpha,
        beta: first.beta,
        v: round_two(
            inputs,
            context.epsilon,
            alpha,
            beta,
            context.f_at_r,
            carries_constant,
        ),
    }
}

/// Produce a proof.
pub fn prove(
    instance: &Instance,
    secret: &SecretKey,
    params: &Params,
    prg: &mut Prg,
) -> Result<Proof, ProveError> {
    params.validate();
    if params.sd.d != 1 {
        // The d-split variant needs one polynomial triple per block per point,
        // and the proof structure in `proof` carries one. Category 1 uses
        // d = 1, so the gap costs nothing here, and saying so is better than a
        // silently wrong proof for d > 1.
        return Err(ProveError::Unsupported(
            "the d-split variant needs one triple per block",
        ));
    }

    let witness = instance.complete(secret.free());
    if !instance.satisfies_syndrome(&witness) {
        return Err(ProveError::NotAWitness);
    }
    // Padding roots for `Q`, in case the witness came in under the bound. They
    // are drawn from the prover's randomness rather than picked off the grid in
    // order, because `encode` warns that choosing them at the witness's zero
    // positions would leak which positions those are.
    let grid = evaluation_points(params.sd.m);
    let padding: Vec<Gf256> = (0..params.sd.w)
        .map(|_| grid[prg.next_bytes::<4>()[0] as usize % grid.len()])
        .collect();
    let encoded = encode(params.sd, &witness, &padding).map_err(ProveError::Encoding)?;
    let block = &encoded.blocks()[0];

    for _ in 0..SALT_ATTEMPTS {
        let salt = prg.next_bytes::<SALT_LEN>();
        match attempt(instance, secret, params, prg, salt, block, None) {
            Some(proof) => return Ok(proof),
            None => continue,
        }
    }
    Err(ProveError::NoUsableSalt)
}

/// One attempt at a given salt. `None` when the challenge landed on a root.
/// A prover that does not have a witness, for measuring what the protocol
/// actually costs an attacker.
///
/// It corrupts `Q` so the identity fails, computes every party's honest
/// broadcast, and then parks the whole discrepancy on one chosen party's `v` so
/// the sum comes out zero. That proof verifies exactly when the second
/// challenge happens to seal the chosen party, which is the `1/N` factor, and
/// a test measures it rather than taking the analysis's word for it.
#[derive(Clone, Copy, Debug)]
pub struct Cheat {
    /// Which party the discrepancy is parked on.
    pub target: usize,
}

/// Produce a proof without a valid witness. Only useful for measuring
/// soundness; it verifies with probability `1/N` per repetition.
pub fn prove_cheating(
    instance: &Instance,
    secret: &SecretKey,
    params: &Params,
    prg: &mut Prg,
    cheat: Cheat,
) -> Result<Proof, ProveError> {
    params.validate();
    assert!(cheat.target < params.mpc.parties);
    let witness = instance.complete(secret.free());
    let encoded = encode(params.sd, &witness, &[]).map_err(ProveError::Encoding)?;
    let block = encoded.blocks()[0].clone();
    for _ in 0..SALT_ATTEMPTS {
        let salt = prg.next_bytes::<SALT_LEN>();
        if let Some(proof) = attempt(instance, secret, params, prg, salt, &block, Some(cheat)) {
            return Ok(proof);
        }
    }
    Err(ProveError::NoUsableSalt)
}

fn attempt(
    instance: &Instance,
    secret: &SecretKey,
    params: &Params,
    prg: &mut Prg,
    salt: [u8; SALT_LEN],
    block: &crate::encode::Block,
    cheat: Option<Cheat>,
) -> Option<Proof> {
    let parties = params.mpc.parties;
    let last = parties - 1;

    // The plain values every repetition shares: the free witness part, Q below
    // its leading one, and P. Q and P are padded to the fixed widths the proof
    // structure expects, so a lighter witness does not produce a shorter proof
    // and leak its weight.
    let mut plain_base = Vec::with_capacity(params.base_width());
    plain_base.extend_from_slice(secret.free());
    plain_base.extend(padded(&block.q, params.sd.w, true));
    plain_base.extend(padded(&block.p, params.sd.w, false));
    debug_assert_eq!(plain_base.len(), params.base_width());

    if cheat.is_some() {
        // Corrupt Q so that S*Q = P*F no longer holds. A single coefficient is
        // enough: the identity is exact, not approximate.
        let offset = params.q_offset();
        plain_base[offset] = plain_base[offset] + Gf256::ONE;
    }

    // Per repetition: a seed tree, a share of everything, commitments.
    let mut trees = Vec::with_capacity(params.mpc.repetitions);
    let mut shares = Vec::with_capacity(params.mpc.repetitions);
    let mut corrections = Vec::with_capacity(params.mpc.repetitions);
    let mut commitments = Vec::with_capacity(params.mpc.repetitions);
    let mut triples = Vec::with_capacity(params.mpc.repetitions);

    for repetition in 0..params.mpc.repetitions {
        let tree = SeedTree::from_root(prg.next_seed(), parties);

        // A fresh triple per point, honest by construction.
        let mut plain_ext = Vec::with_capacity(params.ext_width());
        for _ in 0..params.mpc.points {
            let a = Gf256Ext::from_bytes(prg.next_bytes::<4>());
            let b = Gf256Ext::from_bytes(prg.next_bytes::<4>());
            let triple = Triple::honest(a, b);
            plain_ext.extend_from_slice(&[triple.a, triple.b, triple.c]);
        }

        let mut per_party = Vec::with_capacity(parties);
        let mut openings = Vec::with_capacity(parties);
        for party in 0..parties {
            let (share, opening) = derive_share(params, tree.leaf(party));
            per_party.push(share);
            openings.push(opening);
        }

        // The last party holds the correction, so the shares sum to the plain
        // values. Its seed still produced a share vector; the correction
        // replaces it rather than adding to it, which keeps the verifier's job
        // a subtraction it can check.
        let mut correction = ShareVector::zeros(params);
        for index in 0..params.base_width() {
            let mut sum = Gf256::ZERO;
            for share in per_party.iter().take(last) {
                sum = sum + share.base[index];
            }
            correction.base[index] = plain_base[index] - sum;
        }
        for index in 0..params.ext_width() {
            let mut sum = Gf256Ext::ZERO;
            for share in per_party.iter().take(last) {
                sum = sum + share.ext[index];
            }
            correction.ext[index] = plain_ext[index] - sum;
        }
        per_party[last] = correction.clone();

        let party_commitments: Vec<Commitment> = (0..parties)
            .map(|party| commit_share(repetition, party, &openings[party], &per_party[party]))
            .collect();

        trees.push(tree);
        shares.push(per_party);
        corrections.push(correction);
        commitments.push(party_commitments);
        triples.push(plain_ext);
    }

    // First challenge.
    let mut transcript = bind_statement(params, instance.public(), &salt);
    let challenge = derive_first(&mut transcript, params, &commitments);

    // Round three: every party's broadcast at every point.
    let mut contexts = Vec::with_capacity(params.mpc.repetitions);
    for repetition in 0..params.mpc.repetitions {
        let mut per_point = Vec::with_capacity(params.mpc.points);
        for point in 0..params.mpc.points {
            per_point.push(PointContext::new(
                params,
                challenge.points[repetition][point],
                challenge.masks[repetition][point],
            )?);
        }
        contexts.push(per_point);
    }

    let mut broadcasts = Vec::with_capacity(params.mpc.repetitions);
    for repetition in 0..params.mpc.repetitions {
        let witnesses: Vec<Vec<Gf256>> = (0..parties)
            .map(|party| {
                party_witness(
                    instance,
                    &shares[repetition][party].base[..params.sd.k],
                    party == 0,
                )
            })
            .collect();

        let mut per_party: Vec<Vec<PartyBroadcast>> =
            vec![Vec::with_capacity(params.mpc.points); parties];
        for point in 0..params.mpc.points {
            let context = &contexts[repetition][point];
            let inputs: Vec<Inputs> = (0..parties)
                .map(|party| {
                    party_inputs(
                        params,
                        context,
                        &witnesses[party],
                        &shares[repetition][party],
                        point,
                        party == 0,
                    )
                })
                .collect();

            let mut alpha = Gf256Ext::ZERO;
            let mut beta = Gf256Ext::ZERO;
            for party in &inputs {
                let first = round_one(party, context.epsilon);
                alpha = alpha + first.alpha;
                beta = beta + first.beta;
            }
            for (party, party_inputs) in inputs.iter().enumerate() {
                per_party[party].push(party_broadcast(
                    party_inputs,
                    context,
                    alpha,
                    beta,
                    party == 0,
                ));
            }

            if let Some(cheat) = cheat {
                // Make the sum come out zero by absorbing the residual into the
                // target party's v. Every other party's broadcast stays the one
                // its committed shares produce, so the lie is detectable at
                // exactly one party.
                let mut total = Gf256Ext::ZERO;
                for party in 0..parties {
                    total = total + per_party[party][point].v;
                }
                per_party[cheat.target][point].v = per_party[cheat.target][point].v - total;
            }
        }
        broadcasts.push(per_party);
    }

    // Second challenge.
    let sealed = derive_second(&mut transcript, params, &broadcasts);

    let repetitions = (0..params.mpc.repetitions)
        .map(|repetition| {
            let hidden = sealed[repetition] as usize;
            Repetition {
                sealed: sealed[repetition],
                sealed_commitment: commitments[repetition][hidden],
                opening: trees[repetition].open_all_but_one(hidden),
                correction: if hidden == last {
                    None
                } else {
                    Some(corrections[repetition].clone())
                },
                sealed_broadcast: broadcasts[repetition][hidden].clone(),
            }
        })
        .collect();

    Some(Proof { salt, repetitions })
}

/// A polynomial's coefficients at a fixed width, dropping a monic leading one.
fn padded(poly: &Poly<Gf256>, width: usize, monic: bool) -> Vec<Gf256> {
    let mut out = poly.coefficients().to_vec();
    if monic {
        // The leading coefficient is the public 1 and is not shared.
        debug_assert_eq!(out.len(), width + 1);
        out.pop();
    }
    out.resize(width, Gf256::ZERO);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::identity_holds;
    use crate::instance::TEST_PLAIN;
    use crate::params::MpcParams;
    use crate::proof::encode as encode_proof;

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

    #[test]
    fn a_proof_is_produced_and_has_the_shape_the_parameters_say() {
        let (instance, secret, params) = setup(1);
        let mut prg = Prg::from_seed([2u8; 32]);
        let proof = prove(&instance, &secret, &params, &mut prg).expect("proves");

        assert_eq!(proof.repetitions.len(), params.mpc.repetitions);
        for repetition in &proof.repetitions {
            assert!((repetition.sealed as usize) < params.mpc.parties);
            assert_eq!(repetition.sealed_broadcast.len(), params.mpc.points);
            assert_eq!(repetition.opening.len(), 3);
            assert_eq!(
                repetition.correction.is_none(),
                repetition.sealed as usize == params.mpc.parties - 1
            );
        }
        let bytes = encode_proof(&params, &proof);
        assert!(!bytes.is_empty());
    }

    #[test]
    fn the_broadcast_sums_to_zero_for_an_honest_prover() {
        // The property the verifier checks, asserted here from the prover's
        // side so a failure says which half is wrong.
        let (instance, secret, params) = setup(3);
        let witness = instance.complete(secret.free());
        let encoded = encode(params.sd, &witness, &[]).expect("encodes");
        assert!(identity_holds(params.sd, &encoded));

        let mut prg = Prg::from_seed([4u8; 32]);
        let proof = prove(&instance, &secret, &params, &mut prg).expect("proves");
        // The sealed party's v is whatever makes the sum zero, so a non-zero
        // sum would show up as the verifier rejecting; that is the next test
        // module's job. Here: the sealed broadcast is not trivially zero, which
        // it would be if the whole MPC had silently done nothing.
        let all_zero = proof.repetitions.iter().all(|r| {
            r.sealed_broadcast
                .iter()
                .all(|b| b.alpha.is_zero() && b.beta.is_zero())
        });
        assert!(!all_zero, "the broadcast should not be trivially zero");
    }

    #[test]
    fn the_lagrange_basis_reproduces_the_polynomial_it_interpolates() {
        // S(r) computed as a dot product against the basis has to equal S(r)
        // computed by interpolating and evaluating. The dot product is what
        // makes a party's work O(m) instead of O(m^2), and it is the only place
        // in the protocol where S is touched at all.
        let points = evaluation_points(TEST_PLAIN.m);
        let values: Vec<Gf256> = (0..TEST_PLAIN.m)
            .map(|i| Gf256((i * 7 + 3) as u8))
            .collect();
        let interpolated = Poly::interpolate(&points, &values).expect("interpolates");

        for raw in [5u32, 1_000, 123_456, 4_000_000_000] {
            let r = Gf256Ext::from_bytes(raw.to_le_bytes());
            let basis = match lagrange_at(&points, r) {
                Some(basis) => basis,
                None => continue,
            };
            let mut dotted = Gf256Ext::ZERO;
            for (value, b) in values.iter().zip(basis.iter()) {
                dotted = dotted + b.scale(*value);
            }
            assert_eq!(dotted, interpolated.evaluate_ext(r), "at {raw}");
        }
    }

    #[test]
    fn a_point_on_the_evaluation_grid_is_refused_rather_than_used() {
        // F(r) = 0 makes the check vacuous. The basis is where it is caught,
        // because the same root divides by zero there.
        let points = evaluation_points(TEST_PLAIN.m);
        for point in &points {
            let r = Gf256Ext::from_base(*point);
            assert!(
                lagrange_at(&points, r).is_none(),
                "the grid point {} should be refused",
                point.0
            );
        }
        // And a point off the grid is fine.
        assert!(lagrange_at(&points, Gf256Ext::from_bytes([1, 2, 3, 4])).is_some());
    }

    #[test]
    fn the_party_witnesses_sum_to_the_real_one() {
        // The affine completion, which only works because exactly one party
        // carries the syndrome.
        let (instance, secret, params) = setup(5);
        let mut prg = Prg::from_seed([6u8; 32]);
        let tree = SeedTree::from_root(prg.next_seed(), params.mpc.parties);
        let mut frees: Vec<Vec<Gf256>> = Vec::new();
        for party in 0..params.mpc.parties {
            let (share, _) = derive_share(&params, tree.leaf(party));
            frees.push(share.base[..params.sd.k].to_vec());
        }
        // Make the shares sum to the real free part.
        let mut sum = vec![Gf256::ZERO; params.sd.k];
        for free in frees.iter().take(params.mpc.parties - 1) {
            for (index, value) in free.iter().enumerate() {
                sum[index] = sum[index] + *value;
            }
        }
        let last = params.mpc.parties - 1;
        for index in 0..params.sd.k {
            frees[last][index] = secret.free()[index] - sum[index];
        }

        let mut reconstructed = vec![Gf256::ZERO; params.sd.m];
        for (party, free) in frees.iter().enumerate() {
            let witness = party_witness(&instance, free, party == 0);
            for (index, value) in witness.iter().enumerate() {
                reconstructed[index] = reconstructed[index] + *value;
            }
        }
        assert_eq!(reconstructed, instance.complete(secret.free()));
    }

    #[test]
    fn the_syndrome_is_carried_by_one_party_and_not_by_all() {
        // Phase 1's affine rule, and the parity that caught `mpc` out: adding a
        // constant N times equals adding it once exactly when N is odd. At the
        // even party count below, giving every party the syndrome breaks the
        // reconstruction, which is the easy case; the test is here so the odd
        // case cannot pass by luck either.
        let (instance, secret, _) = setup(7);
        for parties in [2usize, 3, 4, 8] {
            let mut everyone = vec![Gf256::ZERO; instance.params().m];
            for party in 0..parties {
                let free = if party == 0 {
                    secret.free().to_vec()
                } else {
                    vec![Gf256::ZERO; instance.params().k]
                };
                // Every party carries the constant, which is the bug.
                let witness = party_witness(&instance, &free, true);
                for (index, value) in witness.iter().enumerate() {
                    everyone[index] = everyone[index] + *value;
                }
            }
            let correct = instance.complete(secret.free());
            if parties % 2 == 0 {
                assert_ne!(everyone, correct, "{parties} parties");
            } else {
                // Odd party counts hide it, which is exactly why the rule has
                // to be enforced rather than tested at one party count.
                assert_eq!(everyone, correct, "{parties} parties");
            }
        }
    }

    #[test]
    fn a_secret_that_is_not_a_witness_is_refused() {
        let (instance, secret, params) = setup(9);
        let mut broken = secret.free().to_vec();
        broken[0] = broken[0] + Gf256::ONE;
        let forged = SecretKey::from_free(params.sd, broken);
        let mut prg = Prg::from_seed([10u8; 32]);
        // The free part always satisfies the syndrome by construction, so the
        // refusal that fires is the weight bound rather than the linear one.
        // Both are refusals; the test asserts it does not silently prove.
        let result = prove(&instance, &forged, &params, &mut prg);
        assert!(result.is_err(), "a non-witness should not prove");
    }

    #[test]
    fn the_split_variant_is_refused_rather_than_proved_wrongly() {
        let params = Params {
            sd: crate::instance::TEST_SPLIT,
            mpc: MpcParams {
                parties: 4,
                points: 1,
                repetitions: 1,
            },
        };
        let mut prg = Prg::from_seed([11u8; 32]);
        let (secret, public) = crate::instance::generate(params.sd, &mut prg);
        let instance = Instance::new(public);
        assert_eq!(
            prove(&instance, &secret, &params, &mut prg),
            Err(ProveError::Unsupported(
                "the d-split variant needs one triple per block"
            ))
        );
    }

    #[test]
    fn two_proofs_of_one_statement_differ() {
        // Different salts, different seed trees, different proofs. If they
        // matched, the proof would be deterministic in the witness and two
        // signatures would leak their relation.
        let (instance, secret, params) = setup(13);
        let mut first = Prg::from_seed([14u8; 32]);
        let mut second = Prg::from_seed([15u8; 32]);
        let a = prove(&instance, &secret, &params, &mut first).expect("proves");
        let b = prove(&instance, &secret, &params, &mut second).expect("proves");
        assert_ne!(a.salt, b.salt);
        assert_ne!(
            encode_proof(&params, &a),
            encode_proof(&params, &b),
            "two proofs should not be byte-identical"
        );
    }
}
