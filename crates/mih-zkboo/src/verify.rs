//! The verifier.
//!
//! Four checks per repetition, and each one closes a way of cheating that the
//! others leave open.
//!
//! 1. **Both opened views open their commitments.** Without this the prover
//!    could substitute views after seeing the challenge, and the commitment
//!    phase would mean nothing.
//! 2. **The first party's AND outputs replay correctly.** This is the
//!    consistency check the whole construction is built around: the two opened
//!    views jointly determine what the first party must have computed at every
//!    AND gate.
//! 3. **The opened views produce the output shares attributed to them.** The
//!    output shares arrive with the commitments, so without this a prover could
//!    state three shares that reconstruct to the desired output while its views
//!    computed something else.
//! 4. **The three output shares reconstruct to the claimed output.** This is
//!    what ties the whole repetition to the statement being proved.
//!
//! The third view is never opened and is never checked. That is not a gap: a
//! prover with no witness cannot make all three adjacent pairs consistent at
//! once, so at least one challenge out of three catches it. Repetition drives
//! that probability down, which is what the parameters module is for.
//!
//! What this module does not do is decide what the challenges should be. In
//! Phase 1 they come from the verifier as fresh randomness, and
//! [`draw_challenges`] is provided for that. Phase 2 replaces it with
//! Fiat-Shamir over the commitments.

use mih_circuit::Circuit;
use mih_core::Transcript;

use crate::decompose::{replay, DecomposeError};
use crate::params::{Parameters, CHALLENGES, OPENED_VIEWS, PARTIES};
use crate::proof::{Proof, ProofError, ProofShape, Round};
use crate::share::reconstruct;
use crate::view::PartyRandomness;

/// Why a proof was rejected.
///
/// Structural problems and failed checks are separate variants throughout,
/// because they mean entirely different things. A malformed proof is a bug or a
/// truncated transmission; a failed check is a false statement or an attack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The proof did not have the shape the circuit and parameters demand.
    Shape(ProofError),
    /// An opened view did not open the commitment it was matched with.
    CommitmentMismatch { repetition: usize, slot: usize },
    /// The replayed AND outputs disagreed with the view.
    ///
    /// `gate` is the index of the first AND gate that differed, which is worth
    /// having: in a debugging session it says whether the divergence starts at
    /// the beginning of the circuit or somewhere in the middle.
    InconsistentViews { repetition: usize, gate: usize },
    /// An opened view did not produce the output share attributed to it.
    OutputShareMismatch { repetition: usize, slot: usize },
    /// The three output shares did not reconstruct to the claimed output.
    OutputMismatch { repetition: usize },
    /// The proof claims an output other than the one being asked about.
    WrongStatement,
    /// The decomposition could not be replayed at all.
    Replay(DecomposeError),
}

impl From<ProofError> for VerifyError {
    fn from(error: ProofError) -> Self {
        VerifyError::Shape(error)
    }
}

impl From<DecomposeError> for VerifyError {
    fn from(error: DecomposeError) -> Self {
        VerifyError::Replay(error)
    }
}

impl core::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            VerifyError::Shape(error) => write!(f, "{error}"),
            VerifyError::CommitmentMismatch { repetition, slot } => write!(
                f,
                "repetition {repetition}: opened view {slot} does not match its commitment"
            ),
            VerifyError::InconsistentViews { repetition, gate } => write!(
                f,
                "repetition {repetition}: views disagree from AND gate {gate} onwards"
            ),
            VerifyError::OutputShareMismatch { repetition, slot } => write!(
                f,
                "repetition {repetition}: opened view {slot} does not produce its output share"
            ),
            VerifyError::OutputMismatch { repetition } => write!(
                f,
                "repetition {repetition}: output shares do not reconstruct to the claimed output"
            ),
            VerifyError::WrongStatement => {
                write!(f, "the proof is about a different output")
            }
            VerifyError::Replay(error) => write!(f, "{error}"),
        }
    }
}

/// Draw one challenge per repetition.
///
/// The verifier's second move. Drawn from a transcript so they are reproducible
/// in tests and so the call site already looks like the Fiat-Shamir version that
/// replaces it in Phase 2. What changes then is what goes into the transcript,
/// not how the indices come out.
pub fn draw_challenges(transcript: &mut Transcript, repetitions: u32) -> Vec<u32> {
    transcript.challenge_indices("zkboo/challenge", CHALLENGES, repetitions as usize)
}

/// Verify a proof that `circuit` maps some witness to `claimed_output`.
pub fn verify(
    circuit: &Circuit,
    parameters: Parameters,
    claimed_output: &[bool],
    proof: &Proof,
) -> Result<(), VerifyError> {
    let shape = ProofShape::new(circuit, parameters);
    proof.check_shape(shape)?;

    if proof.output() != claimed_output {
        return Err(VerifyError::WrongStatement);
    }

    for (repetition, round) in proof.rounds().iter().enumerate() {
        verify_round(circuit, repetition, round, proof.output())?;
    }
    Ok(())
}

fn verify_round(
    circuit: &Circuit,
    repetition: usize,
    round: &Round,
    claimed_output: &[bool],
) -> Result<(), VerifyError> {
    let parties = round.opened_parties();
    let and_gates = circuit.and_gates() as usize;

    // 1. The openings are genuine.
    for slot in 0..OPENED_VIEWS {
        let view = &round.opened()[slot];
        let position = mih_core::Position {
            repetition: repetition as u32,
            party: parties[slot] as u32,
        };
        if !view.verify_commitment(round.commitment_for(slot), position) {
            return Err(VerifyError::CommitmentMismatch { repetition, slot });
        }
    }

    // 2. The first party's computation replays.
    let first = &round.opened()[0];
    let second = &round.opened()[1];
    let first_randomness = PartyRandomness::expand(first.seed(), and_gates);
    let second_randomness = PartyRandomness::expand(second.seed(), and_gates);

    let replayed = replay(
        circuit,
        parties[0],
        [first.input_share(), second.input_share()],
        [&first_randomness.tape, &second_randomness.tape],
        second.and_outputs(),
    )?;

    if replayed.and_outputs() != first.and_outputs() {
        let gate = replayed
            .and_outputs()
            .iter()
            .zip(first.and_outputs())
            .position(|(a, b)| a != b)
            .unwrap_or(0);
        return Err(VerifyError::InconsistentViews { repetition, gate });
    }

    // 3. The opened views produce the output shares they are credited with.
    for slot in 0..OPENED_VIEWS {
        if replayed.output_share(slot) != round.output_share(parties[slot]) {
            return Err(VerifyError::OutputShareMismatch { repetition, slot });
        }
    }

    // 4. The three shares reconstruct to the statement.
    let shares = round.output_shares();
    if reconstruct(&shares[0], &shares[1], &shares[2]) != claimed_output {
        return Err(VerifyError::OutputMismatch { repetition });
    }

    debug_assert_eq!(PARTIES, 3, "the reconstruction above assumes three parties");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::Round;
    use crate::prove::Prover;
    use crate::view::View;
    use mih_circuit::CircuitBuilder;
    use mih_core::{Position, Prg, Seed, SEED_LEN};
    use mih_sym::lowmc::{LowMcInstance, LowMcParams};
    use mih_sym::sha256::{pad_message, sha256_block_circuit};

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn small_circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.input();
        let xy = b.and(x, y);
        let n = b.not(z);
        let out = b.and(xy, n);
        let c = b.constant(true);
        let out2 = b.xor(out, c);
        b.output(out);
        b.output(out2);
        b.build()
    }

    fn prove(
        circuit: &Circuit,
        parameters: Parameters,
        witness: &[bool],
        seed: u8,
        challenges: &[u32],
    ) -> Proof {
        Prover::new(circuit, parameters)
            .commit(witness, &mut prg(seed))
            .unwrap()
            .respond(challenges)
            .unwrap()
    }

    #[test]
    fn an_honest_proof_verifies_at_every_challenge() {
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        for bits in 0..8u32 {
            let witness = vec![bits & 1 == 1, bits >> 1 & 1 == 1, bits >> 2 & 1 == 1];
            let output = circuit.evaluate(&witness).unwrap();
            for challenge in 0..CHALLENGES {
                let proof = prove(
                    &circuit,
                    parameters,
                    &witness,
                    (bits as u8).wrapping_add(1),
                    &vec![challenge; 14],
                );
                verify(&circuit, parameters, &output, &proof).unwrap();
            }
        }
    }

    #[test]
    fn challenges_drawn_from_a_transcript_verify() {
        let circuit = small_circuit();
        let parameters = Parameters::default();
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();

        let mut transcript = mih_core::Transcript::new("mih/zkboo/test");
        let challenges = draw_challenges(&mut transcript, parameters.repetitions());
        assert_eq!(challenges.len(), 219);
        assert!(challenges.iter().all(|&c| c < CHALLENGES));

        let proof = prove(&circuit, parameters, &witness, 20, &challenges);
        verify(&circuit, parameters, &output, &proof).unwrap();
    }

    #[test]
    fn a_sha256_preimage_proof_verifies() {
        let circuit = sha256_block_circuit();
        // A reduced level keeps the test quick; soundness is the parameters
        // module's business and is tested there.
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = pad_message(b"the witness");
        let digest = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 21, &vec![2; 14]);
        verify(&circuit, parameters, &digest, &proof).unwrap();
    }

    #[test]
    fn a_lowmc_preimage_proof_verifies() {
        let params = LowMcParams {
            n: 24,
            k: 24,
            m: 4,
            r: 5,
        };
        let instance = LowMcInstance::generate(params, [3; 32]);
        let plaintext = vec![false; params.n];
        let circuit = instance.owf_circuit(&plaintext);
        let parameters = Parameters::default();
        let key: Vec<bool> = (0..params.k).map(|i| i % 3 == 0).collect();
        let ciphertext = circuit.evaluate(&key).unwrap();
        let proof = prove(&circuit, parameters, &key, 22, &vec![0; 219]);
        verify(&circuit, parameters, &ciphertext, &proof).unwrap();
    }

    #[test]
    fn a_proof_of_a_different_statement_is_rejected() {
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let proof = prove(&circuit, parameters, &witness, 23, &vec![1; 14]);
        let wrong = vec![false, false];
        assert_eq!(
            verify(&circuit, parameters, &wrong, &proof),
            Err(VerifyError::WrongStatement)
        );
    }

    #[test]
    fn a_tampered_commitment_is_caught() {
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 24, &vec![0; 14]);

        let mut rounds = proof.rounds().to_vec();
        let mut commitments = *rounds[3].commitments();
        commitments[0] = mih_core::Commitment([0xaa; mih_core::COMMITMENT_LEN]);
        rounds[3] = Round::new(
            commitments,
            rounds[3].output_shares().clone(),
            rounds[3].challenge(),
            rounds[3].opened().clone(),
        );
        let tampered = Proof::new(proof.output().to_vec(), rounds);
        assert_eq!(
            verify(&circuit, parameters, &output, &tampered),
            Err(VerifyError::CommitmentMismatch {
                repetition: 3,
                slot: 0
            })
        );
    }

    #[test]
    fn tampering_with_the_second_view_breaks_the_replay() {
        // The second view's AND outputs are taken on trust, but they feed the
        // first party's recomputation, so changing them shows up there.
        let circuit = sha256_block_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = pad_message(b"tamper");
        let digest = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 25, &vec![1; 14]);

        let mut rounds = proof.rounds().to_vec();
        let round = &rounds[0];
        let second = round.opened()[1].clone();
        let mut outputs = second.and_outputs().to_vec();
        outputs[100] = !outputs[100];
        let broken = View::new(*second.seed(), second.input_share().to_vec(), outputs);
        rounds[0] = Round::new(
            *round.commitments(),
            round.output_shares().clone(),
            round.challenge(),
            [round.opened()[0].clone(), broken],
        );
        let tampered = Proof::new(proof.output().to_vec(), rounds);

        // The commitment check fires first, which is itself informative: a
        // modified view cannot even be presented, let alone replayed.
        assert_eq!(
            verify(&circuit, parameters, &digest, &tampered),
            Err(VerifyError::CommitmentMismatch {
                repetition: 0,
                slot: 1
            })
        );
    }

    #[test]
    fn inconsistent_views_are_caught_when_the_commitments_are_rebuilt() {
        // A prover who tampers properly also recommits, so the commitment check
        // passes and the replay is what has to catch it. The first view's AND
        // outputs are compared against the recomputation elementwise, so any
        // flip there is caught at that exact gate.
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 26, &vec![0; 14]);

        let round = &proof.rounds()[2];
        let parties = round.opened_parties();
        let first = round.opened()[0].clone();
        let mut outputs = first.and_outputs().to_vec();
        outputs[0] = !outputs[0];
        let broken = View::new(*first.seed(), first.input_share().to_vec(), outputs);

        let mut commitments = *round.commitments();
        commitments[parties[0]] = broken.commit(Position {
            repetition: 2,
            party: parties[0] as u32,
        });
        let mut rounds = proof.rounds().to_vec();
        rounds[2] = Round::new(
            commitments,
            round.output_shares().clone(),
            round.challenge(),
            [broken, round.opened()[1].clone()],
        );
        let tampered = Proof::new(proof.output().to_vec(), rounds);

        assert_eq!(
            verify(&circuit, parameters, &output, &tampered),
            Err(VerifyError::InconsistentViews {
                repetition: 2,
                gate: 0
            })
        );
    }

    #[test]
    fn tampering_the_second_view_is_not_always_visible_within_one_round() {
        // Worth pinning, because it is the honest shape of the guarantee. The
        // second view's AND outputs are taken on trust and only matter where
        // they feed a later AND gate of the first party. A flip whose effect is
        // masked by the other operand changes nothing the verifier can see in
        // this round.
        //
        // That is not a hole. Soundness does not come from one round catching
        // every deviation; it comes from a cheater being unable to satisfy all
        // three adjacent pairs at once, across many repetitions.
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();

        let mut masked = 0;
        for seed in 40u8..60 {
            let proof = prove(&circuit, parameters, &witness, seed, &vec![0; 14]);
            let round = &proof.rounds()[0];
            let parties = round.opened_parties();
            let second = round.opened()[1].clone();
            let mut outputs = second.and_outputs().to_vec();
            outputs[0] = !outputs[0];
            let broken = View::new(*second.seed(), second.input_share().to_vec(), outputs);

            let mut commitments = *round.commitments();
            commitments[parties[1]] = broken.commit(Position {
                repetition: 0,
                party: parties[1] as u32,
            });
            let mut rounds = proof.rounds().to_vec();
            rounds[0] = Round::new(
                commitments,
                round.output_shares().clone(),
                round.challenge(),
                [round.opened()[0].clone(), broken],
            );
            let tampered = Proof::new(proof.output().to_vec(), rounds);
            if verify(&circuit, parameters, &output, &tampered).is_ok() {
                masked += 1;
            }
        }
        assert!(
            masked > 0,
            "the masking effect should occur at least sometimes"
        );
        assert!(masked < 20, "and it should not occur always");
    }

    #[test]
    fn a_forged_output_share_is_caught() {
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 27, &vec![2; 14]);

        let round = &proof.rounds()[1];
        let parties = round.opened_parties();
        let mut shares = round.output_shares().clone();
        shares[parties[0]][0] = !shares[parties[0]][0];
        let mut rounds = proof.rounds().to_vec();
        rounds[1] = Round::new(
            *round.commitments(),
            shares,
            round.challenge(),
            round.opened().clone(),
        );
        let tampered = Proof::new(proof.output().to_vec(), rounds);

        assert_eq!(
            verify(&circuit, parameters, &output, &tampered),
            Err(VerifyError::OutputShareMismatch {
                repetition: 1,
                slot: 0
            })
        );
    }

    #[test]
    fn a_forged_sealed_output_share_breaks_the_reconstruction() {
        // Changing the share of the party whose view stays sealed cannot be
        // caught by the replay, so check 4 has to catch it.
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 28, &vec![0; 14]);

        let round = &proof.rounds()[0];
        let sealed = (round.opened_parties()[1] + 1) % PARTIES;
        let mut shares = round.output_shares().clone();
        shares[sealed][0] = !shares[sealed][0];
        let mut rounds = proof.rounds().to_vec();
        rounds[0] = Round::new(
            *round.commitments(),
            shares,
            round.challenge(),
            round.opened().clone(),
        );
        let tampered = Proof::new(proof.output().to_vec(), rounds);

        assert_eq!(
            verify(&circuit, parameters, &output, &tampered),
            Err(VerifyError::OutputMismatch { repetition: 0 })
        );
    }

    #[test]
    fn a_proof_for_the_wrong_circuit_is_rejected() {
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 29, &vec![1; 14]);

        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.input();
        let w = b.and(x, y);
        let v = b.and(w, z);
        b.output(v);
        b.output(w);
        let other = b.build();
        assert!(verify(&other, parameters, &output, &proof).is_err());
    }

    #[test]
    fn the_repetition_count_must_match_the_parameters() {
        let circuit = small_circuit();
        let parameters = Parameters::with_repetitions(8, 14);
        let witness = vec![true, true, false];
        let output = circuit.evaluate(&witness).unwrap();
        let proof = prove(&circuit, parameters, &witness, 30, &vec![1; 14]);
        let stricter = Parameters::default();
        assert!(matches!(
            verify(&circuit, stricter, &output, &proof),
            Err(VerifyError::Shape(_))
        ));
    }

    /// A prover with no witness, betting on one challenge.
    ///
    /// This is the soundness claim made concrete, and the experiment has to be
    /// set up carefully or it proves nothing. The cheater commits **once**, to
    /// one fixed set of three views, and only then is the challenge drawn. It
    /// prepares the pair it hopes to be asked for so that the two views are
    /// consistent with each other by construction, fabricates the third output
    /// share so the reconstruction lands on the false statement, and fills the
    /// third view with garbage.
    ///
    /// Letting the cheater rebuild its views per challenge would let it win
    /// every time, which says nothing about the protocol and everything about
    /// the experiment. Commit first, challenge second.
    #[test]
    fn a_cheating_prover_wins_at_exactly_one_challenge_in_three() {
        // A statement with no witness at all: the first gate is x AND NOT x,
        // which is never true, and the rest of the chain can only keep it false.
        //
        // The chain is there for a reason. With a single AND gate the cheater's
        // garbage view agrees with the recomputation by chance half the time,
        // and the experiment measures coincidence rather than soundness. With
        // sixteen gates that drops to 2^-16.
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(16);
        let n = b.not(inputs[0]);
        let mut acc = b.and(inputs[0], n);
        for input in inputs.iter().skip(1) {
            acc = b.and(acc, *input);
        }
        b.output(acc);
        let circuit = b.build();
        assert_eq!(circuit.and_gates(), 16);
        for pattern in [0u32, 0xffff, 0xaaaa, 0x1234] {
            let witness: Vec<bool> = (0..16).map(|i| (pattern >> i) & 1 == 1).collect();
            assert_eq!(circuit.evaluate(&witness).unwrap(), vec![false]);
        }

        let claimed = vec![true];
        let parameters = Parameters::with_repetitions(1, 2);
        let and_gates = circuit.and_gates() as usize;
        let target = 1usize; // the pair the cheater prepares for

        // --- Move one: commit, before any challenge exists. ---
        let seeds: [Seed; 2] = [[0x31; SEED_LEN], [0x32; SEED_LEN]];
        let input_shares = [
            (0..16).map(|i| i % 2 == 0).collect::<Vec<bool>>(),
            (0..16).map(|i| i % 3 == 0).collect::<Vec<bool>>(),
        ];
        let second_and_outputs = vec![true; and_gates];
        let randomness = [
            PartyRandomness::expand(&seeds[0], and_gates),
            PartyRandomness::expand(&seeds[1], and_gates),
        ];
        let replayed = replay(
            &circuit,
            target,
            [&input_shares[0], &input_shares[1]],
            [&randomness[0].tape, &randomness[1].tape],
            &second_and_outputs,
        )
        .unwrap();

        let prepared_first = View::new(
            seeds[0],
            input_shares[0].clone(),
            replayed.and_outputs().to_vec(),
        );
        let prepared_second = View::new(seeds[1], input_shares[1].clone(), second_and_outputs);
        let garbage = View::new([0xff; SEED_LEN], vec![false; 16], vec![false; and_gates]);

        let sealed = (target + 2) % PARTIES;
        let mut views = [garbage.clone(), garbage.clone(), garbage];
        views[target] = prepared_first;
        views[(target + 1) % PARTIES] = prepared_second;

        let mut output_shares = [vec![false], vec![false], vec![false]];
        output_shares[target] = replayed.output_share(0).to_vec();
        output_shares[(target + 1) % PARTIES] = replayed.output_share(1).to_vec();
        output_shares[sealed] =
            vec![claimed[0] ^ output_shares[target][0] ^ output_shares[(target + 1) % PARTIES][0]];

        // --- Move two: the challenge arrives, against those fixed views. ---
        let mut accepted = Vec::new();
        for challenge in 0..CHALLENGES {
            let first = challenge as usize % PARTIES;
            let second = (first + 1) % PARTIES;
            let rounds: Vec<Round> = (0..parameters.repetitions())
                .map(|repetition| {
                    let commitments = [0usize, 1, 2].map(|party| {
                        views[party].commit(Position {
                            repetition,
                            party: party as u32,
                        })
                    });
                    Round::new(
                        commitments,
                        output_shares.clone(),
                        challenge,
                        [views[first].clone(), views[second].clone()],
                    )
                })
                .collect();
            let proof = Proof::new(claimed.clone(), rounds);
            if verify(&circuit, parameters, &claimed, &proof).is_ok() {
                accepted.push(challenge);
            }
        }

        assert_eq!(
            accepted,
            vec![target as u32],
            "the cheat must work for the prepared pair and for no other"
        );
    }
}
