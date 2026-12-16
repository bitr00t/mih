//! The (2,3)-decomposition: gate rules and party-local evaluation.
//!
//! This is the heart of ZKBoo. A circuit over bits is rewritten as a three-party
//! protocol in which each party holds a share of every wire. Linear gates are
//! computed locally and cost nothing. The AND gate is where the parties have to
//! interact, and the rule that makes it work is:
//!
//! ```text
//! z_i = (x_i AND y_i) XOR (x_{i+1} AND y_i) XOR (x_i AND y_{i+1}) XOR R_i XOR R_{i+1}
//! ```
//!
//! with indices modulo three. Summing over the three parties, the nine cross
//! terms reassemble `(x_0 XOR x_1 XOR x_2) AND (y_0 XOR y_1 XOR y_2)`, and each
//! random bit appears exactly twice and cancels. So the shares of `z` do
//! reconstruct to the product, and the randomness makes each individual `z_i`
//! uniform.
//!
//! Two properties of that rule drive the entire rest of the protocol.
//!
//! Party `i` reads the tape of party `i + 1`. So a verifier holding the views of
//! parties `i` and `i + 1` has everything needed to recompute party `i`'s
//! outputs and check them, and a verifier holding any other combination does
//! not. This is why the challenge is a single index rather than a free choice of
//! two views, and why only adjacent pairs are ever opened.
//!
//! Party `i` also reads the wire values of party `i + 1`, but never those of
//! party `i + 2`. So no party ever sees more than two shares of any wire, which
//! is exactly the condition under which the sharing hides the witness.
//!
//! # Non-linear gates other than AND
//!
//! `NOT` and `Const` are affine, not linear: they add a constant. With three
//! parties it happens not to matter how that constant is distributed, because
//! adding it in all three parties adds it an odd number of times and an odd
//! number of additions over GF(2) is one addition. Both conventions are correct
//! here.
//!
//! The convention taken is that one designated party applies it, because that
//! is the one that survives. Phase 3 runs the same kind of decomposition with
//! 16, 64 or 128 parties, and at an even party count the constant cancels
//! itself and the circuit silently computes the wrong function. Choosing the
//! general convention now costs nothing and means the rule does not have to be
//! rediscovered later.
//!
//! The asymmetry is harmless because it is public and deterministic, but it does
//! mean the replay in the verifier has to know which party index it is
//! replaying.

use mih_circuit::{Circuit, Gate};

use crate::params::{OPENED_VIEWS, PARTIES};
use crate::share::{reconstruct, Sharing};

/// The AND rule, from the point of view of one party.
///
/// The arguments are the party's own value first and its successor's second,
/// which is precisely the information available when the views of an adjacent
/// pair are open. The verifier calls this with data read out of a proof; the
/// prover calls it with data it computed. There is one implementation so the
/// two can never drift apart.
#[inline]
pub fn and_rule(x: [bool; 2], y: [bool; 2], tape: [bool; 2]) -> bool {
    (x[0] & y[0]) ^ (x[1] & y[0]) ^ (x[0] & y[1]) ^ tape[0] ^ tape[1]
}

/// Which party applies the affine part of `NOT` and `Const`.
///
/// Public and fixed. Recorded as a constant rather than a literal `0` scattered
/// across the prover and the verifier, because if the two ever disagree the
/// symptom is a proof that fails to verify for no visible reason.
///
/// At three parties this is a convention and not a necessity, since an odd
/// number of parties can each add the constant and still add it an odd number
/// of times overall. It becomes a necessity at any even party count, which is
/// where Phase 3 will be.
pub const AFFINE_PARTY: usize = 0;

/// Randomness tapes, one bit per AND gate per party.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tapes {
    tapes: [Vec<bool>; PARTIES],
}

impl Tapes {
    /// Build tapes from three bit strings of equal length.
    pub fn from_bits(tapes: [Vec<bool>; PARTIES]) -> Self {
        let len = tapes[0].len();
        assert!(
            tapes.iter().all(|t| t.len() == len),
            "tapes must all have the same length"
        );
        Tapes { tapes }
    }

    // Deliberately no `from_seeds` here. Where tapes come from is a property of
    // the view, not of the gate rules: the seed travels inside the view and
    // unlocks both the tape and the commitment opening, so the expansion layout
    // is defined once in `crate::view::PartyRandomness`. This module takes the
    // bits it is given.

    /// The tape bit party `party` consumes at AND gate `index`.
    pub fn bit(&self, party: usize, index: usize) -> bool {
        self.tapes[party % PARTIES][index]
    }

    pub fn tape(&self, party: usize) -> &[bool] {
        &self.tapes[party % PARTIES]
    }

    /// Number of AND gates the tapes can serve.
    pub fn len(&self) -> usize {
        self.tapes[0].len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The result of running the decomposition once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Execution {
    and_outputs: [Vec<bool>; PARTIES],
    outputs: [Vec<bool>; PARTIES],
}

impl Execution {
    /// The output bit of every AND gate for one party, in gate order.
    ///
    /// This is what a view has to carry. Linear gates are recomputable from the
    /// input share and the earlier AND outputs, so storing them would be
    /// redundant; the ordering is the one `Circuit::evaluate_with_and_trace`
    /// already fixed in Phase 0, and nothing here invents a second one.
    pub fn and_outputs(&self, party: usize) -> &[bool] {
        &self.and_outputs[party % PARTIES]
    }

    /// One party's share of the circuit output.
    pub fn output_share(&self, party: usize) -> &[bool] {
        &self.outputs[party % PARTIES]
    }

    /// The circuit output, reassembled from the three shares.
    pub fn output(&self) -> Vec<bool> {
        reconstruct(&self.outputs[0], &self.outputs[1], &self.outputs[2])
    }
}

/// Why a decomposition could not be run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecomposeError {
    /// The sharing does not match the circuit's arity.
    ArityMismatch { expected: u32, got: usize },
    /// The tapes are too short for the circuit's AND gates.
    TapeTooShort { needed: u32, got: usize },
}

impl core::fmt::Display for DecomposeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DecomposeError::ArityMismatch { expected, got } => {
                write!(
                    f,
                    "circuit expects {expected} input bits, sharing has {got}"
                )
            }
            DecomposeError::TapeTooShort { needed, got } => {
                write!(f, "circuit has {needed} AND gates, tapes hold {got} bits")
            }
        }
    }
}

/// Run the decomposition: all three parties, in lockstep, over the whole
/// circuit.
///
/// Lockstep is not an optimisation, it is forced. The AND rule reads the
/// successor's wire values at the same gate, so no party can be run to
/// completion on its own. That the prover simulates all three at once is the
/// "in the head" part of the paradigm.
pub fn execute(
    circuit: &Circuit,
    sharing: &Sharing,
    tapes: &Tapes,
) -> Result<Execution, DecomposeError> {
    if sharing.len() != circuit.arity() as usize {
        return Err(DecomposeError::ArityMismatch {
            expected: circuit.arity(),
            got: sharing.len(),
        });
    }
    if tapes.len() < circuit.and_gates() as usize {
        return Err(DecomposeError::TapeTooShort {
            needed: circuit.and_gates(),
            got: tapes.len(),
        });
    }

    let gates = circuit.gates();
    // wires[party][wire]
    let mut wires: [Vec<bool>; PARTIES] = [
        vec![false; gates.len()],
        vec![false; gates.len()],
        vec![false; gates.len()],
    ];
    let mut and_outputs: [Vec<bool>; PARTIES] = [
        Vec::with_capacity(circuit.and_gates() as usize),
        Vec::with_capacity(circuit.and_gates() as usize),
        Vec::with_capacity(circuit.and_gates() as usize),
    ];
    let mut and_index = 0usize;

    for (position, gate) in gates.iter().enumerate() {
        match *gate {
            Gate::Input(index) => {
                for party in 0..PARTIES {
                    wires[party][position] = sharing.share(party)[index as usize];
                }
            }
            Gate::Const(value) => {
                // Only the affine party contributes; the sum is then `value`.
                for party in 0..PARTIES {
                    wires[party][position] = value && party == AFFINE_PARTY;
                }
            }
            Gate::Xor(a, b) => {
                for party in 0..PARTIES {
                    wires[party][position] = wires[party][a as usize] ^ wires[party][b as usize];
                }
            }
            Gate::Not(a) => {
                // Negating in every party would negate the sum three times.
                for party in 0..PARTIES {
                    let value = wires[party][a as usize];
                    wires[party][position] = if party == AFFINE_PARTY { !value } else { value };
                }
            }
            Gate::And(a, b) => {
                for party in 0..PARTIES {
                    let next = (party + 1) % PARTIES;
                    let value = and_rule(
                        [wires[party][a as usize], wires[next][a as usize]],
                        [wires[party][b as usize], wires[next][b as usize]],
                        [tapes.bit(party, and_index), tapes.bit(next, and_index)],
                    );
                    wires[party][position] = value;
                    and_outputs[party].push(value);
                }
                and_index += 1;
            }
        }
    }

    let outputs = [
        circuit
            .outputs()
            .iter()
            .map(|&w| wires[0][w as usize])
            .collect(),
        circuit
            .outputs()
            .iter()
            .map(|&w| wires[1][w as usize])
            .collect(),
        circuit
            .outputs()
            .iter()
            .map(|&w| wires[2][w as usize])
            .collect(),
    ];

    Ok(Execution {
        and_outputs,
        outputs,
    })
}

/// What a verifier reconstructs from an opened pair of views.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replay {
    and_outputs: Vec<bool>,
    output_shares: [Vec<bool>; OPENED_VIEWS],
}

impl Replay {
    /// The AND outputs the verifier recomputed for the first party of the pair.
    ///
    /// These are the numbers the check turns on: they must equal what that
    /// party's view claims. The second party's AND outputs cannot be recomputed
    /// from this pair at all, because doing so would need the third view, so
    /// they are taken from its view on trust. That asymmetry is not a weakness.
    /// A cheating prover has to be consistent for all three adjacent pairs, and
    /// the verifier picks which one to look at after the commitments are fixed.
    pub fn and_outputs(&self) -> &[bool] {
        &self.and_outputs
    }

    /// The output shares of the two opened parties, in pair order.
    pub fn output_share(&self, slot: usize) -> &[bool] {
        &self.output_shares[slot]
    }
}

/// Replay the computation of one party, using its view and its successor's.
///
/// The dual of [`execute`], and the reason both live here: they have to agree
/// about the gate ordering, about which party applies affine gates, and about
/// how tape bits are indexed. If those two descriptions ever drifted apart, the
/// symptom would be proofs that fail to verify with nothing obviously wrong in
/// either half.
///
/// `party` is the index of the first view of the pair, which is what the
/// challenge names. `next_and_outputs` are the AND outputs claimed by the
/// successor's view.
pub fn replay(
    circuit: &Circuit,
    party: usize,
    input_shares: [&[bool]; OPENED_VIEWS],
    tapes: [&[bool]; OPENED_VIEWS],
    next_and_outputs: &[bool],
) -> Result<Replay, DecomposeError> {
    let and_gates = circuit.and_gates() as usize;
    for share in input_shares {
        if share.len() != circuit.arity() as usize {
            return Err(DecomposeError::ArityMismatch {
                expected: circuit.arity(),
                got: share.len(),
            });
        }
    }
    for tape in tapes {
        if tape.len() < and_gates {
            return Err(DecomposeError::TapeTooShort {
                needed: circuit.and_gates(),
                got: tape.len(),
            });
        }
    }
    if next_and_outputs.len() != and_gates {
        return Err(DecomposeError::TapeTooShort {
            needed: circuit.and_gates(),
            got: next_and_outputs.len(),
        });
    }

    let parties = [party % PARTIES, (party + 1) % PARTIES];
    let gates = circuit.gates();
    let mut wires = [vec![false; gates.len()], vec![false; gates.len()]];
    let mut recomputed = Vec::with_capacity(and_gates);
    let mut and_index = 0usize;

    for (position, gate) in gates.iter().enumerate() {
        match *gate {
            Gate::Input(index) => {
                for slot in 0..OPENED_VIEWS {
                    wires[slot][position] = input_shares[slot][index as usize];
                }
            }
            Gate::Const(value) => {
                for slot in 0..OPENED_VIEWS {
                    wires[slot][position] = value && parties[slot] == AFFINE_PARTY;
                }
            }
            Gate::Xor(a, b) => {
                for slot in 0..OPENED_VIEWS {
                    wires[slot][position] = wires[slot][a as usize] ^ wires[slot][b as usize];
                }
            }
            Gate::Not(a) => {
                for slot in 0..OPENED_VIEWS {
                    let value = wires[slot][a as usize];
                    wires[slot][position] = if parties[slot] == AFFINE_PARTY {
                        !value
                    } else {
                        value
                    };
                }
            }
            Gate::And(a, b) => {
                let value = and_rule(
                    [wires[0][a as usize], wires[1][a as usize]],
                    [wires[0][b as usize], wires[1][b as usize]],
                    [tapes[0][and_index], tapes[1][and_index]],
                );
                wires[0][position] = value;
                recomputed.push(value);
                // The successor's AND output needs the third view, which is
                // sealed. Taken from its view instead.
                wires[1][position] = next_and_outputs[and_index];
                and_index += 1;
            }
        }
    }

    let output_shares = [
        circuit
            .outputs()
            .iter()
            .map(|&w| wires[0][w as usize])
            .collect(),
        circuit
            .outputs()
            .iter()
            .map(|&w| wires[1][w as usize])
            .collect(),
    ];

    Ok(Replay {
        and_outputs: recomputed,
        output_shares,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_circuit::CircuitBuilder;
    use mih_core::{Prg, SEED_LEN};
    use mih_sym::lowmc::{LowMcInstance, LowMcParams};
    use mih_sym::sha256::{pad_message, sha256_block_circuit};
    use rand_chacha::rand_core::{RngCore, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    fn tapes_for(circuit: &Circuit, seed: u8) -> Tapes {
        let mut p = prg(seed);
        Tapes::from_bits([
            p.tape(circuit.and_gates() as usize),
            p.tape(circuit.and_gates() as usize),
            p.tape(circuit.and_gates() as usize),
        ])
    }

    /// The property the whole decomposition exists to have.
    fn assert_reconstructs(circuit: &Circuit, input: &[bool], seed: u8) {
        let sharing = Sharing::split(input, &mut prg(seed));
        let tapes = tapes_for(circuit, seed.wrapping_add(100));
        let execution = execute(circuit, &sharing, &tapes).unwrap();
        assert_eq!(
            execution.output(),
            circuit.evaluate(input).unwrap(),
            "decomposition did not reconstruct the plain evaluation"
        );
    }

    #[test]
    fn the_and_rule_reconstructs_the_product() {
        // Exhaustively: for every sharing of x and y and every tape, the three
        // party outputs must XOR to x AND y.
        for bits in 0..(1u32 << 9) {
            let x = [bits & 1 == 1, bits >> 1 & 1 == 1, bits >> 2 & 1 == 1];
            let y = [bits >> 3 & 1 == 1, bits >> 4 & 1 == 1, bits >> 5 & 1 == 1];
            let r = [bits >> 6 & 1 == 1, bits >> 7 & 1 == 1, bits >> 8 & 1 == 1];
            let z: Vec<bool> = (0..3)
                .map(|i| {
                    let j = (i + 1) % 3;
                    and_rule([x[i], x[j]], [y[i], y[j]], [r[i], r[j]])
                })
                .collect();
            let expected = (x[0] ^ x[1] ^ x[2]) & (y[0] ^ y[1] ^ y[2]);
            assert_eq!(z[0] ^ z[1] ^ z[2], expected, "failed at {bits:09b}");
        }
    }

    #[test]
    fn the_and_rule_only_needs_an_adjacent_pair() {
        // Restating the structural claim as a test: the rule is a function of
        // party i and party i+1 alone. If it ever needed i+2, this signature
        // could not compile, so what is checked here is that the prover's
        // lockstep evaluation agrees with the two-argument rule applied on its
        // own, which is what the verifier will do in module 7.
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.and(x, y);
        b.output(z);
        let circuit = b.build();

        let input = vec![true, true];
        let sharing = Sharing::split(&input, &mut prg(1));
        let tapes = tapes_for(&circuit, 2);
        let execution = execute(&circuit, &sharing, &tapes).unwrap();

        for party in 0..PARTIES {
            let next = (party + 1) % PARTIES;
            let replayed = and_rule(
                [sharing.share(party)[0], sharing.share(next)[0]],
                [sharing.share(party)[1], sharing.share(next)[1]],
                [tapes.bit(party, 0), tapes.bit(next, 0)],
            );
            assert_eq!(replayed, execution.and_outputs(party)[0]);
        }
    }

    #[test]
    fn linear_gates_reconstruct() {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.input();
        let xy = b.xor(x, y);
        let n = b.not(xy);
        let c = b.constant(true);
        let out = b.xor(n, c);
        b.output(out);
        b.output(z);
        let circuit = b.build();
        assert_eq!(circuit.and_gates(), 0);

        for bits in 0..8u32 {
            let input = vec![bits & 1 == 1, bits >> 1 & 1 == 1, bits >> 2 & 1 == 1];
            assert_reconstructs(&circuit, &input, (bits as u8).wrapping_add(1));
        }
    }

    #[test]
    fn affine_gates_are_applied_by_exactly_one_party() {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let n = b.not(x);
        b.output(n);
        let circuit = b.build();

        for value in [false, true] {
            let sharing = Sharing::split(&[value], &mut prg(7));
            let tapes = Tapes::from_bits([vec![], vec![], vec![]]);
            let execution = execute(&circuit, &sharing, &tapes).unwrap();
            assert_eq!(execution.output(), vec![!value]);

            // Only the designated party's share differs from the input share.
            for party in 0..PARTIES {
                let expected = if party == AFFINE_PARTY {
                    !sharing.share(party)[0]
                } else {
                    sharing.share(party)[0]
                };
                assert_eq!(execution.output_share(party), &[expected]);
            }
        }
    }

    #[test]
    fn applying_an_affine_gate_everywhere_is_correct_only_at_odd_party_counts() {
        // Why AFFINE_PARTY exists. At three parties, adding the constant in
        // every party adds it three times, and three additions over GF(2) are
        // one, so both conventions agree. At an even party count the constant
        // cancels itself and the circuit computes the wrong function without
        // any error surfacing. The single-party convention is correct at both,
        // and Phase 3 runs at 16, 64 and 128 parties.
        for parties in [2usize, 3, 4, 16, 64] {
            let shares: Vec<bool> = (0..parties).map(|i| i % 3 == 0).collect();
            let secret = shares.iter().fold(false, |acc, b| acc ^ b);

            let everywhere = shares.iter().fold(false, |acc, b| acc ^ !b);
            let designated = shares
                .iter()
                .enumerate()
                .fold(false, |acc, (i, b)| acc ^ if i == 0 { !b } else { *b });

            assert_eq!(
                designated, !secret,
                "the chosen convention must always hold"
            );
            if parties % 2 == 1 {
                assert_eq!(everywhere, !secret, "odd party counts happen to agree");
            } else {
                assert_eq!(
                    everywhere, secret,
                    "even party counts silently lose the constant"
                );
            }
        }
    }

    #[test]
    fn constants_are_contributed_once() {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let one = b.constant(true);
        let out = b.and(x, one);
        b.output(out);
        let circuit = b.build();
        // Folding removes the AND, leaving the identity on x.
        assert_eq!(circuit.and_gates(), 0);
        for value in [false, true] {
            assert_reconstructs(&circuit, &[value], 11);
        }
    }

    #[test]
    fn a_single_and_gate_reconstructs_on_every_input() {
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.and(x, y);
        b.output(z);
        let circuit = b.build();
        for bits in 0..4u32 {
            let input = vec![bits & 1 == 1, bits >> 1 & 1 == 1];
            for seed in 0..8u8 {
                assert_reconstructs(&circuit, &input, seed);
            }
        }
    }

    #[test]
    fn a_deep_random_circuit_reconstructs() {
        let mut rng = ChaCha20Rng::from_seed([31; 32]);
        for round in 0..20u8 {
            let mut b = CircuitBuilder::new();
            let mut wires: Vec<_> = (0..8).map(|_| b.input()).collect();
            for _ in 0..120 {
                let mut pick = [0u8; 3];
                rng.fill_bytes(&mut pick);
                let a = wires[pick[0] as usize % wires.len()];
                let c = wires[pick[1] as usize % wires.len()];
                let new = match pick[2] % 4 {
                    0 => b.and(a, c),
                    1 => b.xor(a, c),
                    2 => b.not(a),
                    _ => b.or(a, c),
                };
                wires.push(new);
            }
            for w in wires.iter().rev().take(4) {
                b.output(*w);
            }
            let circuit = b.build();

            let mut input_bytes = [0u8; 1];
            rng.fill_bytes(&mut input_bytes);
            let input: Vec<bool> = (0..8).map(|i| (input_bytes[0] >> i) & 1 == 1).collect();
            assert_reconstructs(&circuit, &input, round);
        }
    }

    #[test]
    fn sha256_reconstructs() {
        let circuit = sha256_block_circuit();
        let input = pad_message(b"mpc in the head");
        assert_reconstructs(&circuit, &input, 42);
    }

    #[test]
    fn lowmc_reconstructs() {
        let params = LowMcParams {
            n: 24,
            k: 24,
            m: 4,
            r: 5,
        };
        let instance = LowMcInstance::generate(params, [3; 32]);
        let circuit = instance.circuit();
        let input: Vec<bool> = (0..48).map(|i| i % 5 < 2).collect();
        assert_reconstructs(&circuit, &input, 43);
    }

    #[test]
    fn and_outputs_have_one_bit_per_and_gate() {
        let circuit = sha256_block_circuit();
        let sharing = Sharing::split(&pad_message(b"abc"), &mut prg(50));
        let tapes = tapes_for(&circuit, 51);
        let execution = execute(&circuit, &sharing, &tapes).unwrap();
        for party in 0..PARTIES {
            assert_eq!(
                execution.and_outputs(party).len(),
                circuit.and_gates() as usize
            );
        }
    }

    #[test]
    fn changing_one_tape_changes_two_views_but_not_the_result() {
        // Party i reads tape i and tape i+1, so flipping tape 2 must disturb
        // party 1 and party 2 and leave party 0 alone. The reconstruction is
        // unaffected either way, because the randomness cancels.
        let mut b = CircuitBuilder::new();
        let x = b.input();
        let y = b.input();
        let z = b.and(x, y);
        b.output(z);
        let circuit = b.build();

        let input = vec![true, false];
        let sharing = Sharing::split(&input, &mut prg(60));
        let base = tapes_for(&circuit, 61);
        let mut flipped = base.clone();
        let mut tapes = [
            flipped.tape(0).to_vec(),
            flipped.tape(1).to_vec(),
            flipped.tape(2).to_vec(),
        ];
        tapes[2][0] = !tapes[2][0];
        flipped = Tapes::from_bits(tapes);

        let a = execute(&circuit, &sharing, &base).unwrap();
        let c = execute(&circuit, &sharing, &flipped).unwrap();

        assert_eq!(a.and_outputs(0), c.and_outputs(0));
        assert_ne!(a.and_outputs(1), c.and_outputs(1));
        assert_ne!(a.and_outputs(2), c.and_outputs(2));
        assert_eq!(a.output(), c.output());
        assert_eq!(a.output(), circuit.evaluate(&input).unwrap());
    }

    #[test]
    fn arity_and_tape_length_are_checked() {
        let circuit = sha256_block_circuit();
        let short_sharing = Sharing::split(&[true, false], &mut prg(70));
        assert_eq!(
            execute(&circuit, &short_sharing, &tapes_for(&circuit, 71)),
            Err(DecomposeError::ArityMismatch {
                expected: 512,
                got: 2
            })
        );

        let sharing = Sharing::split(&pad_message(b"x"), &mut prg(72));
        let short_tapes = Tapes::from_bits([vec![false; 10], vec![false; 10], vec![false; 10]]);
        assert_eq!(
            execute(&circuit, &sharing, &short_tapes),
            Err(DecomposeError::TapeTooShort {
                needed: circuit.and_gates(),
                got: 10
            })
        );
    }
}
