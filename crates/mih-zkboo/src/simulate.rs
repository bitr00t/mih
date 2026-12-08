//! The simulator: zero-knowledge as a runnable test.
//!
//! Zero-knowledge is usually argued on paper. The argument is that a verifier
//! learns nothing from a proof, and the way it is made precise is by exhibiting
//! a simulator: an algorithm that, knowing the statement but *not* the witness,
//! produces transcripts distributed exactly like real ones. If such a thing
//! exists, whatever a verifier could extract from a proof it could have produced
//! by itself, so the proof told it nothing.
//!
//! For ZKBoo the simulator is short. Given the challenge, it needs to produce
//! the two views that will be opened. Two of the three input shares are jointly
//! uniform, so it draws them at random. The successor's AND outputs each carry a
//! tape bit belonging to the third party, which the verifier never sees, so they
//! are uniform too and are also drawn at random. Everything else about the first
//! party's view is then forced, and [`crate::decompose::replay`] computes it.
//! The remaining output share is fixed by the requirement that the three
//! reconstruct to the public output. The sealed view is never opened, so the
//! simulator commits to arbitrary bytes.
//!
//! The distribution is exact rather than approximate, apart from the sealed
//! commitment, which is indistinguishable because the commitment scheme hides.
//!
//! # The uncomfortable part
//!
//! This is the same algorithm as the cheating prover in the verifier's tests.
//! The only difference is whether the output handed to it is the true one.
//!
//! That is not a flaw in either; it is the shape of the whole construction. A
//! transcript for a known challenge can always be manufactured. What a real
//! prover cannot do is manufacture one before knowing which challenge it will
//! face, and that is why the commitments have to be fixed first. Soundness and
//! zero-knowledge are the same fact seen from two sides: the simulator's power
//! is exactly what the challenge ordering denies to a cheating prover.
//!
//! Which is also why [`simulate`] takes the challenges as an argument. It cannot
//! be otherwise, and a simulator that appeared not to need them would be doing
//! something wrong.

use mih_circuit::Circuit;
use mih_core::{Position, Prg, Seed};

use crate::decompose::{replay, DecomposeError};
use crate::params::{Parameters, CHALLENGES, PARTIES};
use crate::proof::{Proof, Round};
use crate::view::{PartyRandomness, View};

/// Why a transcript could not be simulated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SimulateError {
    /// The claimed output did not match the circuit's output width.
    OutputLength { expected: usize, got: usize },
    /// The number of challenges did not match the number of repetitions.
    ChallengeCount { expected: usize, got: usize },
    /// A challenge named no party.
    ChallengeOutOfRange { repetition: usize, challenge: u32 },
    /// The replay could not run.
    Replay(DecomposeError),
}

impl From<DecomposeError> for SimulateError {
    fn from(error: DecomposeError) -> Self {
        SimulateError::Replay(error)
    }
}

impl core::fmt::Display for SimulateError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SimulateError::OutputLength { expected, got } => {
                write!(f, "circuit produces {expected} output bits, got {got}")
            }
            SimulateError::ChallengeCount { expected, got } => {
                write!(f, "expected {expected} challenges, got {got}")
            }
            SimulateError::ChallengeOutOfRange {
                repetition,
                challenge,
            } => write!(
                f,
                "challenge {challenge} for repetition {repetition} names no party"
            ),
            SimulateError::Replay(error) => write!(f, "{error}"),
        }
    }
}

/// Produce a proof-shaped transcript without a witness.
///
/// Takes the statement and the challenges; takes no witness, and the signature
/// is the point. Everything it returns is drawn from `prg` or forced by what it
/// drew.
pub fn simulate(
    circuit: &Circuit,
    parameters: Parameters,
    output: &[bool],
    challenges: &[u32],
    prg: &mut Prg,
) -> Result<Proof, SimulateError> {
    if output.len() != circuit.outputs().len() {
        return Err(SimulateError::OutputLength {
            expected: circuit.outputs().len(),
            got: output.len(),
        });
    }
    if challenges.len() != parameters.repetitions() as usize {
        return Err(SimulateError::ChallengeCount {
            expected: parameters.repetitions() as usize,
            got: challenges.len(),
        });
    }

    let arity = circuit.arity() as usize;
    let and_gates = circuit.and_gates() as usize;
    let mut rounds = Vec::with_capacity(challenges.len());

    for (repetition, &challenge) in challenges.iter().enumerate() {
        if challenge >= CHALLENGES {
            return Err(SimulateError::ChallengeOutOfRange {
                repetition,
                challenge,
            });
        }
        let first_party = challenge as usize % PARTIES;
        let second_party = (first_party + 1) % PARTIES;
        let sealed_party = (second_party + 1) % PARTIES;

        let seeds: [Seed; 2] = [prg.next_seed(), prg.next_seed()];
        let randomness = [
            PartyRandomness::expand(&seeds[0], and_gates),
            PartyRandomness::expand(&seeds[1], and_gates),
        ];

        // Two of three shares are jointly uniform, so uniform is exactly right.
        let first_share = prg.next_bits(arity);
        let second_share = prg.next_bits(arity);
        // Each of these carries a tape bit of the sealed party, so from the
        // verifier's side they are uniform as well.
        let second_and_outputs = prg.next_bits(and_gates);

        // Everything about the first view is now determined.
        let replayed = replay(
            circuit,
            first_party,
            [&first_share, &second_share],
            [&randomness[0].tape, &randomness[1].tape],
            &second_and_outputs,
        )?;

        let first_view = View::new(seeds[0], first_share, replayed.and_outputs().to_vec());
        let second_view = View::new(seeds[1], second_share, second_and_outputs);

        // Never opened, so anything hiding will do.
        let sealed_view = View::new(
            prg.next_seed(),
            prg.next_bits(arity),
            prg.next_bits(and_gates),
        );

        let mut output_shares = [Vec::new(), Vec::new(), Vec::new()];
        output_shares[first_party] = replayed.output_share(0).to_vec();
        output_shares[second_party] = replayed.output_share(1).to_vec();
        // Forced by the statement.
        output_shares[sealed_party] = output
            .iter()
            .zip(&output_shares[first_party])
            .zip(&output_shares[second_party])
            .map(|((y, a), b)| y ^ a ^ b)
            .collect();

        let mut views = [None, None, None];
        views[first_party] = Some(&first_view);
        views[second_party] = Some(&second_view);
        views[sealed_party] = Some(&sealed_view);
        let commitments = [0usize, 1, 2].map(|party| {
            views[party].unwrap().commit(Position {
                repetition: repetition as u32,
                party: party as u32,
            })
        });

        rounds.push(Round::new(
            commitments,
            output_shares,
            challenge,
            [first_view, second_view],
        ));
    }

    Ok(Proof::new(output.to_vec(), rounds))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prove::Prover;
    use crate::verify::verify;
    use mih_circuit::CircuitBuilder;
    use mih_core::SEED_LEN;
    use mih_sym::sha256::{pad_message, sha256_block_circuit};

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(8);
        let mut acc = b.and(inputs[0], inputs[1]);
        for pair in inputs[2..].chunks(2) {
            let t = b.and(pair[0], pair[1]);
            acc = b.xor(acc, t);
            acc = b.and(acc, pair[0]);
        }
        let n = b.not(acc);
        b.output(acc);
        b.output(n);
        b.build()
    }

    fn params() -> Parameters {
        Parameters::with_repetitions(8, 14)
    }

    fn witness(byte: u8) -> Vec<bool> {
        (0..8).map(|i| (byte >> i) & 1 == 1).collect()
    }

    #[test]
    fn a_simulated_transcript_verifies() {
        // The strongest statement available as a test: the verifier cannot tell
        // the difference by checking, because a simulated transcript passes
        // every check a real one does.
        let circuit = circuit();
        let parameters = params();
        for byte in [0u8, 1, 0xa5, 0xff] {
            let output = circuit.evaluate(&witness(byte)).unwrap();
            for challenge in 0..CHALLENGES {
                let challenges = vec![challenge; 14];
                let simulated = simulate(
                    &circuit,
                    parameters,
                    &output,
                    &challenges,
                    &mut prg(byte.wrapping_add(1)),
                )
                .unwrap();
                verify(&circuit, parameters, &output, &simulated).unwrap();
            }
        }
    }

    #[test]
    fn a_simulated_sha256_transcript_verifies() {
        let circuit = sha256_block_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let digest = circuit
            .evaluate(&pad_message(b"no witness needed"))
            .unwrap();
        let simulated =
            simulate(&circuit, parameters, &digest, &vec![1; 14], &mut prg(60)).unwrap();
        verify(&circuit, parameters, &digest, &simulated).unwrap();
    }

    #[test]
    fn simulated_and_real_transcripts_have_the_same_shape() {
        let circuit = circuit();
        let parameters = params();
        let w = witness(0x5a);
        let output = circuit.evaluate(&w).unwrap();
        let challenges = vec![2u32; 14];

        let real = Prover::new(&circuit, parameters)
            .commit(&w, &mut prg(61))
            .unwrap()
            .respond(&challenges)
            .unwrap();
        let simulated = simulate(&circuit, parameters, &output, &challenges, &mut prg(62)).unwrap();

        assert_eq!(real.encoded_len(), simulated.encoded_len());
        assert_eq!(real.repetitions(), simulated.repetitions());
        for (a, b) in real.rounds().iter().zip(simulated.rounds()) {
            assert_eq!(a.challenge(), b.challenge());
            assert_eq!(a.opened_parties(), b.opened_parties());
            assert_eq!(a.opened()[0].shape(), b.opened()[0].shape());
        }
    }

    #[test]
    fn simulated_and_real_opened_views_are_statistically_alike() {
        // Not a proof of indistinguishability, which is not a thing a test can
        // do. It checks the one property a broken simulator would most likely
        // violate: that the bits it emits are balanced the way real ones are.
        // A simulator that forgot to randomise the successor's AND outputs, for
        // instance, would show up here immediately.
        let circuit = circuit();
        let parameters = params();
        let challenges = vec![0u32; 14];

        let mut real_ones = 0usize;
        let mut simulated_ones = 0usize;
        let mut total = 0usize;

        for seed in 0..24u8 {
            let w = witness(seed.wrapping_mul(7));
            let output = circuit.evaluate(&w).unwrap();
            let real = Prover::new(&circuit, parameters)
                .commit(&w, &mut prg(seed))
                .unwrap()
                .respond(&challenges)
                .unwrap();
            let simulated = simulate(
                &circuit,
                parameters,
                &output,
                &challenges,
                &mut prg(seed.wrapping_add(100)),
            )
            .unwrap();

            for (a, b) in real.rounds().iter().zip(simulated.rounds()) {
                for slot in 0..2 {
                    let x = &a.opened()[slot];
                    let y = &b.opened()[slot];
                    real_ones += x.input_share().iter().filter(|b| **b).count();
                    real_ones += x.and_outputs().iter().filter(|b| **b).count();
                    simulated_ones += y.input_share().iter().filter(|b| **b).count();
                    simulated_ones += y.and_outputs().iter().filter(|b| **b).count();
                    total += x.input_share().len() + x.and_outputs().len();
                }
            }
        }

        let real_rate = real_ones as f64 / total as f64;
        let simulated_rate = simulated_ones as f64 / total as f64;
        assert!(
            (real_rate - 0.5).abs() < 0.05,
            "real bit rate was {real_rate}"
        );
        assert!(
            (simulated_rate - 0.5).abs() < 0.05,
            "simulated bit rate was {simulated_rate}"
        );
        assert!(
            (real_rate - simulated_rate).abs() < 0.05,
            "rates diverged: {real_rate} vs {simulated_rate}"
        );
    }

    #[test]
    fn simulation_is_deterministic_in_the_seed() {
        let circuit = circuit();
        let parameters = params();
        let output = circuit.evaluate(&witness(3)).unwrap();
        let challenges = vec![1u32; 14];
        let a = simulate(&circuit, parameters, &output, &challenges, &mut prg(70)).unwrap();
        let b = simulate(&circuit, parameters, &output, &challenges, &mut prg(70)).unwrap();
        assert_eq!(a, b);
    }

    #[test]
    fn different_seeds_give_different_transcripts_of_the_same_statement() {
        let circuit = circuit();
        let parameters = params();
        let output = circuit.evaluate(&witness(3)).unwrap();
        let challenges = vec![1u32; 14];
        let a = simulate(&circuit, parameters, &output, &challenges, &mut prg(71)).unwrap();
        let b = simulate(&circuit, parameters, &output, &challenges, &mut prg(72)).unwrap();
        assert_ne!(a, b);
        assert_eq!(a.output(), b.output());
    }

    #[test]
    fn the_simulator_also_works_for_a_false_statement() {
        // Uncomfortable and important. The simulator does not check that its
        // statement is true, and it cannot: it has no witness to check against.
        // Given the challenge in advance, a transcript can always be built.
        //
        // What stops this from breaking soundness is the move order. A real
        // prover commits before the challenge exists, and no single set of
        // commitments can be answered for all three challenges. The simulator
        // gets the challenge first, which is precisely the advantage the
        // protocol denies a prover.
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let n = b.not(x);
        let out = b.and(x, n);
        b.output(out);
        let circuit = b.build();
        let parameters = params();

        let false_claim = vec![true];
        let simulated = simulate(
            &circuit,
            parameters,
            &false_claim,
            &vec![0; 14],
            &mut prg(73),
        )
        .unwrap();
        verify(&circuit, parameters, &false_claim, &simulated).unwrap();

        // And the statement really is false.
        for value in [false, true] {
            assert_eq!(circuit.evaluate(&[value]).unwrap(), vec![false]);
        }
    }

    #[test]
    fn a_simulated_transcript_is_tied_to_its_challenges() {
        // The flip side of the previous test. Re-labelling the challenges of a
        // simulated transcript does not produce a valid one, because the views
        // it holds were built for the pair it was given.
        let circuit = circuit();
        let parameters = params();
        let output = circuit.evaluate(&witness(9)).unwrap();
        let simulated =
            simulate(&circuit, parameters, &output, &vec![0; 14], &mut prg(74)).unwrap();

        let mut rounds = simulated.rounds().to_vec();
        rounds[0] = Round::new(
            *rounds[0].commitments(),
            rounds[0].output_shares().clone(),
            1,
            rounds[0].opened().clone(),
        );
        let relabelled = Proof::new(simulated.output().to_vec(), rounds);
        assert!(verify(&circuit, parameters, &output, &relabelled).is_err());
    }

    #[test]
    fn argument_errors_are_reported() {
        let circuit = circuit();
        let parameters = params();
        let output = circuit.evaluate(&witness(1)).unwrap();

        assert_eq!(
            simulate(&circuit, parameters, &[true], &vec![0; 14], &mut prg(75)).unwrap_err(),
            SimulateError::OutputLength {
                expected: 2,
                got: 1
            }
        );
        assert_eq!(
            simulate(&circuit, parameters, &output, &[0, 1], &mut prg(76)).unwrap_err(),
            SimulateError::ChallengeCount {
                expected: 14,
                got: 2
            }
        );
        let mut bad = vec![0u32; 14];
        bad[7] = 9;
        assert_eq!(
            simulate(&circuit, parameters, &output, &bad, &mut prg(77)).unwrap_err(),
            SimulateError::ChallengeOutOfRange {
                repetition: 7,
                challenge: 9
            }
        );
    }
}
