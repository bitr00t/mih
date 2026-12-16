//! The multiplication check: verifying `S·Q = P·F` in shares.
//!
//! The parties hold shares of `x_A`, `Q` and `P`. They don't hold `S`, which is
//! a linear function of `x_A` and the public syndrome, so each party computes
//! its own share of it locally, which is what [`crate::share`]'s linearity
//! test is about.
//!
//! The verifier picks evaluation points `r` from the extension field. At each
//! one the parties have shares of three values, `S(r)`, `Q(r)` and `P(r)`, and
//! `F(r)` is public. The relation to check is
//!
//! ```text
//! S(r) · Q(r) = P(r) · F(r)
//! ```
//!
//! which is a *product* of two shared values. Addition and public scaling are
//! free in an additive sharing; multiplying two shared values is not, and that
//! is the one thing this module has to arrange.
//!
//! # Why an extension field, in one line
//!
//! `S·Q - P·F` has degree at most `m + w - 1`. If it is not the zero
//! polynomial, it vanishes at a random point of a field `K` with probability
//! at most `(m + w - 1)/|K|`. For the Category 1 parameters that is about
//! `308/|K|`: a coin flip over GF(256), and about `2^-23.4` over GF(2^32).
//! Hence the second field, and hence `t` points rather than one.
//!
//! # The product, by sacrificing a triple
//!
//! The standard trick, from Beaver and in this form from Baum and Nof. The
//! prover supplies shares of a triple `(a, b, c)` over the extension, claiming
//! `c = a·b`. To check `z = x·y` given shares of `x`, `y`, `z`:
//!
//! ```text
//! open  alpha = x + a,  beta = y + b
//! then  v = z - c + alpha·b + beta·a - alpha·beta
//! ```
//!
//! Expanding gives `v = z - x·y` exactly, so the parties broadcast shares of
//! `v` and accept if it reconstructs to zero. Everything on the right is either
//! a public value times a share, or a share, so each party computes its share
//! of `v` locally.
//!
//! The name "sacrificing" is the point: the triple is consumed. Reusing one
//! would let an attacker difference two checks and recover the masks.
//!
//! # What a cheating prover gets
//!
//! Three ways past, and they are what [`crate::params`] budgets for.
//!
//! A false witness can still give `S·Q = P·F` at the chosen points, which is
//! the Schwartz–Zippel term above.
//!
//! A false triple, one where `c != a*b`, shifts `v` by `a*b - c`, a value the prover
//! chose before seeing the point *and before seeing the mask*. The check
//! passes when `epsilon*E(r) = -delta`, so cancelling a non-zero error means
//! guessing `epsilon`, which is `1/|K|` per check. Without the mask that term
//! would not be `1/|K|` but one: see [`round_one`] for the constant-error
//! attack that makes it so.
//!
//! And the prover can guess which party stays unopened, which is `1/N` and is
//! the term every phase of this project has paid.
//!
//! The first two are why one repetition is not enough even with a big field,
//! and the third is why there are `N` parties at all.
//!
//! # What this module is not
//!
//! The specification's MPC runs in a hypercube or threshold structure that
//! makes the party count cheap. This runs the parties flat, which is the
//! `N`-party protocol written out. The cost shows up in `params` as a worse
//! size for the same soundness, and it is reported there rather than hidden.

use crate::field::{Gf256, Gf256Ext};
use crate::poly::Poly;

/// A Beaver triple over the extension field, as the prover supplies it.
///
/// `c` is *claimed* to be `a * b`. Nothing checks that here, and the protocol
/// does not need it to: a false triple is one of the ways past the check and
/// it is budgeted for rather than prevented.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Triple {
    pub a: Gf256Ext,
    pub b: Gf256Ext,
    pub c: Gf256Ext,
}

impl Triple {
    /// An honest triple.
    pub fn honest(a: Gf256Ext, b: Gf256Ext) -> Triple {
        Triple { a, b, c: a * b }
    }

    /// Whether the triple is honest, for tests and for a prover checking
    /// itself.
    pub fn is_honest(&self) -> bool {
        self.c == self.a * self.b
    }
}

/// One party's share of the values a single check consumes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inputs {
    /// Share of `S(r)`.
    pub s: Gf256Ext,
    /// Share of `Q(r)`.
    pub q: Gf256Ext,
    /// Share of `P(r)`.
    pub p: Gf256Ext,
    /// Share of the triple.
    pub triple: Triple,
}

/// What a party broadcasts in the first round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Broadcast {
    pub alpha: Gf256Ext,
    pub beta: Gf256Ext,
}

/// The first round: each party's share of `alpha` and `beta`.
///
/// `alpha = epsilon*S(r) + a` and `beta = Q(r) + b`, both masked by the triple,
/// which is why opening them reveals nothing about `S(r)` or `Q(r)`.
///
/// # Why epsilon is there
///
/// It was not, in the first version of this module, and writing the soundness
/// analysis in [`crate::params`] is what found that out. Without it the check
/// at a point `r` passes exactly when `E(r) = -delta`, where `E = P*F - S*Q` is
/// the prover's error and `delta = a*b - c` is its lie about the triple.
///
/// A prover can arrange for `E` to be a non-zero *constant*: at every
/// evaluation point `E(gamma_i) = -x_i*Q(gamma_i)`, and nothing stops those
/// from all being the same value. Setting `delta` to that constant then makes
/// the check pass at every point in the field, however many are drawn. One
/// escape, unlimited repetitions, no soundness at all.
///
/// With `epsilon` drawn after the commitment, the check passes when
/// `epsilon*E(r) = -delta`, so cancelling a non-zero error means guessing
/// `epsilon`. That is `1/|K|`, and it is the second term of the bound.
pub fn round_one(inputs: &Inputs, epsilon: Gf256Ext) -> Broadcast {
    Broadcast {
        alpha: inputs.s * epsilon + inputs.triple.a,
        beta: inputs.q + inputs.triple.b,
    }
}

/// The second round: each party's share of `v`.
///
/// `alpha` and `beta` are the reconstructed public values from round one, and
/// `f_at_r` is the public `F(r)`. The party holding index zero carries the
/// `- alpha·beta` term, because that is a public constant and adding it to
/// every share would add it `N` times.
pub fn round_two(
    inputs: &Inputs,
    epsilon: Gf256Ext,
    alpha: Gf256Ext,
    beta: Gf256Ext,
    f_at_r: Gf256Ext,
    carries_constant: bool,
) -> Gf256Ext {
    // v = epsilon*z - c + alpha*b + beta*a - alpha*beta, with z = P(r) * F(r).
    // Epsilon scales the same side it scaled in round one, so the identity is
    // multiplied through by it and `v` comes out as epsilon * (z - S(r)*Q(r)).
    let z = inputs.p * f_at_r * epsilon;
    let mut v = z - inputs.triple.c + inputs.triple.b * alpha + inputs.triple.a * beta;
    if carries_constant {
        v = v - alpha * beta;
    }
    v
}

/// Run the whole check across all parties, for tests and for the prover.
///
/// Returns the reconstructed `v`, which is zero exactly when the relation held
/// or one of the escapes in the module documentation fired.
pub fn run(parties: &[Inputs], epsilon: Gf256Ext, f_at_r: Gf256Ext) -> Gf256Ext {
    assert!(!parties.is_empty(), "there is at least one party");

    let broadcasts: Vec<Broadcast> = parties
        .iter()
        .map(|party| round_one(party, epsilon))
        .collect();
    let alpha = broadcasts
        .iter()
        .fold(Gf256Ext::ZERO, |sum, b| sum + b.alpha);
    let beta = broadcasts
        .iter()
        .fold(Gf256Ext::ZERO, |sum, b| sum + b.beta);

    parties
        .iter()
        .enumerate()
        .fold(Gf256Ext::ZERO, |sum, (index, party)| {
            sum + round_two(party, epsilon, alpha, beta, f_at_r, index == 0)
        })
}

/// Evaluate a block's polynomials at a point, in the clear.
///
/// The shared version evaluates each party's share of the coefficients; this is
/// the reconstruction of that, used by tests and by the prover to check its own
/// work before committing to it.
pub fn evaluate_block(
    s: &Poly<Gf256>,
    q: &Poly<Gf256>,
    p: &Poly<Gf256>,
    r: Gf256Ext,
) -> (Gf256Ext, Gf256Ext, Gf256Ext) {
    (s.evaluate_ext(r), q.evaluate_ext(r), p.evaluate_ext(r))
}

/// Evaluate a sharing of a polynomial's coefficients at an extension point.
///
/// Horner over one party's shares. Because evaluation is linear in the
/// coefficients, the shares of the evaluation add up to the evaluation of the
/// shared polynomial, which is why no communication happens here.
pub fn evaluate_share(coefficients: &[Gf256], r: Gf256Ext) -> Gf256Ext {
    let mut accumulator = Gf256Ext::ZERO;
    for &coefficient in coefficients.iter().rev() {
        accumulator = accumulator * r + Gf256Ext::from_base(coefficient);
    }
    accumulator
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::{encode, evaluation_points, vanishing};
    use crate::instance::{generate, Instance, SdParams, TEST_PLAIN};
    use crate::share::{draw_ext, split_base, split_ext};
    use mih_core::{Prg, SEED_LEN};

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn point(seed: u8) -> Gf256Ext {
        draw_ext(&mut prg(seed))
    }

    /// Shares of one block's check, built honestly.
    fn honest_inputs(
        params: SdParams,
        witness: &[Gf256],
        r: Gf256Ext,
        parties: usize,
        seed: u8,
    ) -> Vec<Inputs> {
        let encoded = encode(params, witness, &[]).expect("a valid witness");
        let block = &encoded.blocks()[0];
        let mut rng = prg(seed);

        let s_shares = split_base(block.s.coefficients(), parties, &mut rng);
        let q_shares = split_base(block.q.coefficients(), parties, &mut rng);
        let p_shares = split_base(block.p.coefficients(), parties, &mut rng);

        let a = draw_ext(&mut rng);
        let b = draw_ext(&mut rng);
        let triple = Triple::honest(a, b);
        let triple_shares = split_ext(&[triple.a, triple.b, triple.c], parties, &mut rng);

        (0..parties)
            .map(|party| Inputs {
                s: evaluate_share(s_shares.share(party), r),
                q: evaluate_share(q_shares.share(party), r),
                p: evaluate_share(p_shares.share(party), r),
                triple: Triple {
                    a: triple_shares.share(party)[0],
                    b: triple_shares.share(party)[1],
                    c: triple_shares.share(party)[2],
                },
            })
            .collect()
    }

    fn real_witness(params: SdParams, seed: u8) -> Vec<Gf256> {
        let (secret, public) = generate(params, &mut prg(seed));
        Instance::new(public).complete(secret.free())
    }

    #[test]
    fn the_sacrificing_identity_is_exactly_the_error() {
        // `v = z - x*y`, which is the algebra the whole check rests on. Tested
        // in the clear, before any sharing, because if this is wrong nothing
        // above it can be right.
        for seed in 0..8u8 {
            let mut rng = prg(seed);
            let x = draw_ext(&mut rng);
            let y = draw_ext(&mut rng);
            let z = draw_ext(&mut rng);
            let triple = Triple::honest(draw_ext(&mut rng), draw_ext(&mut rng));

            let alpha = x + triple.a;
            let beta = y + triple.b;
            let v = z - triple.c + triple.b * alpha + triple.a * beta - alpha * beta;

            assert_eq!(v, z - x * y, "seed {seed}");
            assert!(v.is_zero() == (z == x * y));
        }
    }

    #[test]
    fn an_honest_witness_passes_at_every_point() {
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x11);
        let f = vanishing(params);

        for seed in 0..6u8 {
            let r = point(seed);
            let parties = honest_inputs(params, &witness, r, 5, seed.wrapping_add(0x40));
            let v = run(&parties, Gf256Ext::ONE, f.evaluate_ext(r));
            assert!(v.is_zero(), "seed {seed}: v = {v}");
        }
    }

    #[test]
    fn the_shared_evaluation_is_the_evaluation_of_the_shared_polynomial() {
        // The reason the parties do not have to talk to evaluate. Evaluation is
        // linear in the coefficients, so the shares of `S(r)` add up to `S(r)`.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x22);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let s = &encoded.blocks()[0].s;

        let mut rng = prg(0x23);
        let shares = split_base(s.coefficients(), 7, &mut rng);
        let r = point(0x24);

        let summed = (0..7).fold(Gf256Ext::ZERO, |sum, party| {
            sum + evaluate_share(shares.share(party), r)
        });
        assert_eq!(summed, s.evaluate_ext(r));
    }

    #[test]
    fn opening_alpha_and_beta_reveals_nothing_about_the_witness() {
        // They are masked by the triple, which is fresh and uniform. Two
        // different witnesses with the same triple randomness give the same
        // `alpha` and `beta` whenever the triple absorbs the difference,
        // stated here as: changing the witness changes `alpha` only through the
        // mask, so a verifier seeing `alpha` learns nothing without `a`.
        let params = TEST_PLAIN;
        let r = point(0x31);
        let f = vanishing(params);

        let first = real_witness(params, 0x32);
        let second = real_witness(params, 0x33);
        let a = honest_inputs(params, &first, r, 4, 0x34);
        let b = honest_inputs(params, &second, r, 4, 0x34);

        // Both pass, and the opened values differ. That's what a mask does:
        // it does not make the values equal, it makes them independent of the
        // witness given the mask.
        assert!(run(&a, Gf256Ext::ONE, f.evaluate_ext(r)).is_zero());
        assert!(run(&b, Gf256Ext::ONE, f.evaluate_ext(r)).is_zero());

        // The partial view of `N - 1` parties is the thing that must not
        // determine the secret, and that is `share`'s property; here it is
        // enough that no single party's share of `alpha` equals `alpha`.
        let broadcasts: Vec<Broadcast> = a.iter().map(|p| round_one(p, Gf256Ext::ONE)).collect();
        let alpha = broadcasts
            .iter()
            .fold(Gf256Ext::ZERO, |sum, b| sum + b.alpha);
        assert!(
            broadcasts.iter().all(|b| b.alpha != alpha),
            "no single share should equal the opened value"
        );
    }

    #[test]
    fn a_tampered_witness_polynomial_is_caught() {
        // The soundness direction, through the protocol rather than by
        // inspecting the division. One coefficient of `P` moved, and `v` stops
        // being zero.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x41);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let block = &encoded.blocks()[0];
        let f = vanishing(params);

        let mut caught = 0;
        let trials = 16;
        for seed in 0..trials {
            let r = point(seed as u8 ^ 0x50);
            let mut rng = prg(seed as u8);

            let mut bad_p = block.p.coefficients().to_vec();
            bad_p[0] += Gf256::ONE;
            let bad_p = Poly::from_coefficients(bad_p);

            let s_shares = split_base(block.s.coefficients(), 4, &mut rng);
            let q_shares = split_base(block.q.coefficients(), 4, &mut rng);
            let p_shares = split_base(bad_p.coefficients(), 4, &mut rng);
            let triple = Triple::honest(draw_ext(&mut rng), draw_ext(&mut rng));
            let triple_shares = split_ext(&[triple.a, triple.b, triple.c], 4, &mut rng);

            let parties: Vec<Inputs> = (0..4)
                .map(|party| Inputs {
                    s: evaluate_share(s_shares.share(party), r),
                    q: evaluate_share(q_shares.share(party), r),
                    p: evaluate_share(p_shares.share(party), r),
                    triple: Triple {
                        a: triple_shares.share(party)[0],
                        b: triple_shares.share(party)[1],
                        c: triple_shares.share(party)[2],
                    },
                })
                .collect();

            if !run(&parties, Gf256Ext::ONE, f.evaluate_ext(r)).is_zero() {
                caught += 1;
            }
        }
        assert_eq!(caught, trials, "every point should catch a tampered P");
    }

    #[test]
    fn a_false_triple_can_hide_exactly_one_error_and_no_more() {
        // The second escape, measured rather than asserted. A prover who knows
        // the error it is about to make can set `c = a*b - error` and cancel
        // it. But the error depends on the evaluation point, which the prover
        // has not seen, so the cancellation works at one point and fails at the
        // others.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x61);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let block = &encoded.blocks()[0];
        let f = vanishing(params);

        let mut bad_p = block.p.coefficients().to_vec();
        bad_p[1] += Gf256(0x0f);
        let bad_p = Poly::from_coefficients(bad_p);

        let targeted = point(0x62);
        // The error at the targeted point, which the prover can compute.
        let error = bad_p.evaluate_ext(targeted) * f.evaluate_ext(targeted)
            - block.s.evaluate_ext(targeted) * block.q.evaluate_ext(targeted);
        assert!(!error.is_zero());

        let mut rng = prg(0x63);
        let a = draw_ext(&mut rng);
        let b = draw_ext(&mut rng);
        // c = a*b + error, so the triple's error cancels the witness's.
        let dishonest = Triple {
            a,
            b,
            c: a * b + error,
        };
        assert!(!dishonest.is_honest());

        let build = |r: Gf256Ext, rng: &mut Prg| -> Vec<Inputs> {
            let s_shares = split_base(block.s.coefficients(), 3, rng);
            let q_shares = split_base(block.q.coefficients(), 3, rng);
            let p_shares = split_base(bad_p.coefficients(), 3, rng);
            let triple_shares = split_ext(&[dishonest.a, dishonest.b, dishonest.c], 3, rng);
            (0..3)
                .map(|party| Inputs {
                    s: evaluate_share(s_shares.share(party), r),
                    q: evaluate_share(q_shares.share(party), r),
                    p: evaluate_share(p_shares.share(party), r),
                    triple: Triple {
                        a: triple_shares.share(party)[0],
                        b: triple_shares.share(party)[1],
                        c: triple_shares.share(party)[2],
                    },
                })
                .collect()
        };

        // At the point the prover aimed at, the check passes with a false
        // witness. This is the escape, and it is real.
        let aimed = build(targeted, &mut prg(0x64));
        assert!(
            run(&aimed, Gf256Ext::ONE, f.evaluate_ext(targeted)).is_zero(),
            "the targeted point should be fooled"
        );

        // At every other point it does not, because the error moved and the
        // triple did not.
        let mut missed = 0;
        for seed in 0..12u8 {
            let r = point(seed ^ 0x70);
            if r == targeted {
                continue;
            }
            let parties = build(r, &mut prg(seed));
            if !run(&parties, Gf256Ext::ONE, f.evaluate_ext(r)).is_zero() {
                missed += 1;
            }
        }
        assert_eq!(missed, 12, "every other point should catch it");
    }

    #[test]
    fn the_mask_is_what_makes_a_false_triple_cost_a_guess() {
        // Why `epsilon` exists, as a measurement rather than an argument.
        //
        // A prover with a bad witness computes its error at the point it is
        // about to be checked at and sets the triple to cancel it. Without a
        // mask that cancellation is exact and the check passes. With a mask the
        // cancellation only works for the one `epsilon` the prover guessed, and
        // this counts how many of a sample it works for.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0xb1);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let block = &encoded.blocks()[0];
        let f = vanishing(params);

        let mut bad_p = block.p.coefficients().to_vec();
        bad_p[0] += Gf256(0x21);
        let bad_p = Poly::from_coefficients(bad_p);

        let r = point(0xb2);
        let f_at_r = f.evaluate_ext(r);
        // The error the prover will make at this point.
        let error =
            bad_p.evaluate_ext(r) * f_at_r - block.s.evaluate_ext(r) * block.q.evaluate_ext(r);
        assert!(!error.is_zero());

        // It guesses epsilon = 1 and sets the triple to cancel the error there.
        let guessed = Gf256Ext::ONE;
        let mut rng = prg(0xb3);
        let a = draw_ext(&mut rng);
        let b = draw_ext(&mut rng);
        let dishonest = Triple {
            a,
            b,
            c: a * b + error * guessed,
        };

        let build = |rng: &mut Prg| -> Vec<Inputs> {
            let s_shares = split_base(block.s.coefficients(), 3, rng);
            let q_shares = split_base(block.q.coefficients(), 3, rng);
            let p_shares = split_base(bad_p.coefficients(), 3, rng);
            let triple_shares = split_ext(&[dishonest.a, dishonest.b, dishonest.c], 3, rng);
            (0..3)
                .map(|party| Inputs {
                    s: evaluate_share(s_shares.share(party), r),
                    q: evaluate_share(q_shares.share(party), r),
                    p: evaluate_share(p_shares.share(party), r),
                    triple: Triple {
                        a: triple_shares.share(party)[0],
                        b: triple_shares.share(party)[1],
                        c: triple_shares.share(party)[2],
                    },
                })
                .collect()
        };

        // The guessed mask: the attack works.
        assert!(
            run(&build(&mut prg(0xb4)), guessed, f_at_r).is_zero(),
            "the mask the prover guessed should let the attack through"
        );

        // Any other mask: it does not. Sampling a few dozen, where the real
        // probability of a hit is 2^-32.
        let mut survived = 0;
        let trials = 48;
        for seed in 0..trials {
            let epsilon = point(seed as u8 ^ 0xc0);
            if epsilon == guessed {
                continue;
            }
            if run(&build(&mut prg(seed as u8)), epsilon, f_at_r).is_zero() {
                survived += 1;
            }
        }
        assert_eq!(
            survived, 0,
            "a guessed cancellation should not survive a different mask"
        );
    }

    #[test]
    fn the_constant_term_is_carried_once_and_not_per_party() {
        // `- alpha*beta` is a public constant, and exactly one party carries
        // it. Letting everyone carry it adds it `N` times, and in
        // characteristic two adding a constant `N` times equals adding it once
        // precisely when `N` is odd.
        //
        // So the bug is invisible at odd party counts and visible at even ones.
        // That is Phase 1's affine-gate rule in a different costume: there the
        // note was that at three parties both conventions are correct "because
        // an odd number of GF(2) additions is one addition", and that the
        // single-party convention is the one that survives an even party count.
        // The same arithmetic, five phases and two fields later.
        //
        // The first version of this test asserted the opposite parity and
        // failed at two parties. `N` times equals once when `N - 1` is even,
        // which is when `N` is odd, not the other way round.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x81);
        let f = vanishing(params);

        for parties in [2usize, 3, 4, 5, 8] {
            let r = point(parties as u8);
            let inputs = honest_inputs(params, &witness, r, parties, 0x82);
            assert!(
                run(&inputs, Gf256Ext::ONE, f.evaluate_ext(r)).is_zero(),
                "{parties} parties"
            );

            // Everyone carrying it: wrong for every party count but one.
            let broadcasts: Vec<Broadcast> =
                inputs.iter().map(|p| round_one(p, Gf256Ext::ONE)).collect();
            let alpha = broadcasts
                .iter()
                .fold(Gf256Ext::ZERO, |sum, b| sum + b.alpha);
            let beta = broadcasts
                .iter()
                .fold(Gf256Ext::ZERO, |sum, b| sum + b.beta);
            let everyone = inputs.iter().fold(Gf256Ext::ZERO, |sum, party| {
                sum + round_two(party, Gf256Ext::ONE, alpha, beta, f.evaluate_ext(r), true)
            });
            if parties % 2 == 1 {
                assert!(
                    everyone.is_zero(),
                    "{parties} is odd, so N additions equal one and the bug hides"
                );
            } else {
                assert!(
                    !everyone.is_zero(),
                    "{parties} is even, so the constant survives and the bug shows"
                );
            }
        }
    }

    #[test]
    fn evaluate_block_agrees_with_the_shared_path() {
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0x91);
        let encoded = encode(params, &witness, &[]).expect("valid");
        let block = &encoded.blocks()[0];
        let r = point(0x92);

        let (s, q, p) = evaluate_block(&block.s, &block.q, &block.p, r);
        assert_eq!(s, block.s.evaluate_ext(r));
        assert_eq!(q, block.q.evaluate_ext(r));
        assert_eq!(p, block.p.evaluate_ext(r));

        // And the identity holds at that point, which is what the shared check
        // is an elaborate way of discovering.
        let f = vanishing(params);
        assert_eq!(s * q, p * f.evaluate_ext(r));
    }

    #[test]
    fn the_evaluation_points_of_the_block_are_not_where_the_check_happens() {
        // A subtlety worth pinning. `F` vanishes at every `gamma_i`, so a check
        // performed at one of those points is vacuous: both sides are zero
        // whatever the witness. The protocol draws its points from the
        // extension field, where the `gamma_i` are a vanishing fraction, but a
        // caller that embedded a `gamma` would get a check that always passes.
        let params = TEST_PLAIN;
        let witness = real_witness(params, 0xa1);
        let f = vanishing(params);
        let gamma = Gf256Ext::from_base(evaluation_points(params.split_len())[3]);

        assert!(f.evaluate_ext(gamma).is_zero(), "F vanishes there");

        // A deliberately wrong `P` still passes at such a point.
        let encoded = encode(params, &witness, &[]).expect("valid");
        let block = &encoded.blocks()[0];
        let mut bad_p = block.p.coefficients().to_vec();
        bad_p[0] += Gf256(0x33);
        let bad_p = Poly::from_coefficients(bad_p);

        let left = block.s.evaluate_ext(gamma) * block.q.evaluate_ext(gamma);
        let right = bad_p.evaluate_ext(gamma) * f.evaluate_ext(gamma);
        assert!(left.is_zero() && right.is_zero(), "both sides vacuous");
    }
}
