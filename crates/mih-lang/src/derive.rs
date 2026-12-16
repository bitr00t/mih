//! Deriving the decomposition from the circuit.
//!
//! This is the module the roadmap's "expressing a function once, from which the
//! decomposition is derived" actually names. [`crate::wire`] is the function;
//! [`crate::rules`] is the gate rule; this walks the one applying the other,
//! and the result is the three parties' views.
//!
//! Phase 1 wrote this walk by hand, in `mih_zkboo::decompose::execute`. The
//! difference is not the output — [`execute`] here is asserted to agree with it
//! bit for bit, which is the point — but that every AND gate in this walk goes
//! through a rule whose leakage was checked at compile time, and the affine
//! gates go through a convention that is named rather than inlined.
//!
//! # What "derived" buys, concretely
//!
//! Nothing at runtime. The derived walk and the hand-written one produce
//! identical bits, so a reader asking what the type system bought is owed a
//! straight answer: it bought the guarantee that the rule the walk applies is
//! one no party may leak through, checked by the compiler rather than by
//! reading Phase 1's doc comment and believing it.
//!
//! That is a real but narrow guarantee and [`crate::limits`] is where its
//! boundary is stated. In particular this module does not check that the walk
//! *order* is right, that the tapes are long enough, or that the sharing is
//! uniform. Those are the hand-written checks, kept.
//!
//! # A dependency that points the wrong way, on purpose
//!
//! This module imports `AFFINE_PARTY` from `mih-zkboo`, which makes the
//! frontend depend on a prover. The layering ought to run the other way: the
//! provers consume what the frontend produces, and the roadmap's own wording is
//! "retarget the Phase 3 prover to consume DSL output".
//!
//! The alternative was declaring the convention again here. A second
//! declaration of a constant that must agree with the first is the worse
//! outcome, because the symptom of the two drifting apart is a proof that fails
//! to verify for no visible reason — which is exactly what Phase 1's comment on
//! that constant says about it. One inverted dependency edge is cheaper than
//! that, and it is one constant.
//!
//! The right fix is for the convention to live below both, in `mih-circuit` or
//! `mih-core`. That is a change to a crate four phases old for the sake of one
//! `usize`, and it is deferred rather than smuggled in here.
//!
//! Note that only `derive` reaches for it. The DSL in [`crate::wire`] produces
//! circuits and depends on nothing but the IR, so the part a prover would
//! consume keeps the layering the roadmap describes.
//!
//! # The affine convention
//!
//! `NOT` and `Const` add a constant, and at three parties it does not matter
//! how the constant is distributed — an odd number of GF(2) additions is one
//! addition. Phase 1 chose single-party application anyway, because that is the
//! convention that survives an even party count, which Phase 3 then needed at
//! 16, 64 and 128 parties. The same constant is used here rather than a second
//! opinion: [`mih_zkboo::decompose::AFFINE_PARTY`] is imported, not redeclared.

use mih_circuit::{Circuit, Gate};

use crate::rules::{and_gate_at, Pair};

/// Which party applies the affine part, taken from Phase 1 rather than chosen
/// again.
///
/// A second declaration of this would be a second thing to keep in step, and
/// the symptom of them drifting apart is a proof that fails to verify for no
/// visible reason.
pub use mih_zkboo::decompose::AFFINE_PARTY;

/// Parties in the decomposition.
pub const PARTIES: usize = 3;

/// What one derived run produces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derived {
    and_outputs: [Vec<bool>; PARTIES],
    outputs: [Vec<bool>; PARTIES],
}

impl Derived {
    /// The output bit of every AND gate for one party, in gate order.
    pub fn and_outputs(&self, party: usize) -> &[bool] {
        &self.and_outputs[party]
    }

    /// The circuit's output bits, as party `party` holds them.
    pub fn outputs(&self, party: usize) -> &[bool] {
        &self.outputs[party]
    }

    /// The reconstructed output, which is the XOR across the three parties.
    pub fn reconstructed(&self) -> Vec<bool> {
        let width = self.outputs[0].len();
        (0..width)
            .map(|i| self.outputs[0][i] ^ self.outputs[1][i] ^ self.outputs[2][i])
            .collect()
    }
}

/// What can go wrong deriving a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeriveError {
    /// The sharing is not as wide as the circuit's input.
    ArityMismatch { expected: usize, got: usize },
    /// The tapes do not cover every AND gate.
    TapeTooShort { needed: usize, got: usize },
}

impl core::fmt::Display for DeriveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DeriveError::ArityMismatch { expected, got } => {
                write!(f, "circuit takes {expected} input bits, sharing has {got}")
            }
            DeriveError::TapeTooShort { needed, got } => {
                write!(f, "circuit has {needed} AND gates, tapes cover {got}")
            }
        }
    }
}

impl std::error::Error for DeriveError {}

/// Run the derived decomposition.
///
/// `shares[p][i]` is party `p`'s share of input bit `i`; `tapes[p][g]` is party
/// `p`'s tape bit for the `g`-th AND gate, in the gate order
/// `Circuit::evaluate_with_and_trace` fixed in Phase 0.
pub fn execute(
    circuit: &Circuit,
    shares: &[Vec<bool>; PARTIES],
    tapes: &[Vec<bool>; PARTIES],
) -> Result<Derived, DeriveError> {
    let arity = circuit.arity() as usize;
    for share in shares {
        if share.len() != arity {
            return Err(DeriveError::ArityMismatch {
                expected: arity,
                got: share.len(),
            });
        }
    }
    let and_gates = circuit.and_gates() as usize;
    for tape in tapes {
        if tape.len() < and_gates {
            return Err(DeriveError::TapeTooShort {
                needed: and_gates,
                got: tape.len(),
            });
        }
    }

    let gates = circuit.gates();
    // One value per wire per party. Allocated once rather than per party,
    // because the AND rule needs two parties' values for the same wire at the
    // same moment and a per-party pass would have to keep all three anyway.
    let mut wires: [Vec<bool>; PARTIES] = [
        vec![false; gates.len()],
        vec![false; gates.len()],
        vec![false; gates.len()],
    ];
    let mut and_outputs: [Vec<bool>; PARTIES] = [
        Vec::with_capacity(and_gates),
        Vec::with_capacity(and_gates),
        Vec::with_capacity(and_gates),
    ];

    let mut and_index = 0usize;

    for (position, gate) in gates.iter().enumerate() {
        match *gate {
            Gate::Input(index) => {
                // The index travels on the gate, so the walk does not count
                // inputs itself. Counting would assume the inputs appear in
                // order, which they do today and which nothing guarantees.
                for party in 0..PARTIES {
                    wires[party][position] = shares[party][index as usize];
                }
            }
            Gate::Const(value) => {
                // Affine: one designated party carries it, the others hold zero.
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
                // Affine again: the designated party flips, the others pass the
                // share through unchanged.
                for party in 0..PARTIES {
                    let value = wires[party][a as usize];
                    wires[party][position] = if party == AFFINE_PARTY { !value } else { value };
                }
            }
            Gate::And(a, b) => {
                for party in 0..PARTIES {
                    let next = (party + 1) % PARTIES;
                    let bit = and_gate_at(
                        party,
                        Pair {
                            own: wires[party][a as usize],
                            next: wires[next][a as usize],
                        },
                        Pair {
                            own: wires[party][b as usize],
                            next: wires[next][b as usize],
                        },
                        Pair {
                            own: tapes[party][and_index],
                            next: tapes[next][and_index],
                        },
                    );
                    wires[party][position] = bit;
                    and_outputs[party].push(bit);
                }
                and_index += 1;
            }
        }
    }

    let output_positions = circuit.outputs();
    let outputs: [Vec<bool>; PARTIES] = core::array::from_fn(|party| {
        output_positions
            .iter()
            .map(|&position| wires[party][position as usize])
            .collect()
    });

    Ok(Derived {
        and_outputs,
        outputs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::program;
    use mih_circuit::CircuitBuilder;
    use mih_core::{Prg, SEED_LEN};
    use mih_zkboo::decompose::Tapes;
    use mih_zkboo::share::Sharing;

    fn shares_and_tapes(
        circuit: &Circuit,
        witness: &[bool],
        seed: u8,
    ) -> ([Vec<bool>; PARTIES], [Vec<bool>; PARTIES], Sharing, Tapes) {
        let mut prg = Prg::from_seed([seed; SEED_LEN]);
        let sharing = Sharing::split(witness, &mut prg);
        let and_gates = circuit.and_gates() as usize;
        let tape_bits: [Vec<bool>; PARTIES] =
            core::array::from_fn(|_| prg.next_bits(and_gates.max(1)));
        let tapes = Tapes::from_bits(tape_bits.clone());
        let share_bits: [Vec<bool>; PARTIES] =
            core::array::from_fn(|party| sharing.share(party).to_vec());
        (share_bits, tape_bits, sharing, tapes)
    }

    fn sample_circuit() -> Circuit {
        // Deliberately mixed: every gate kind, constants in awkward places, and
        // enough AND gates that a wrong rotation would not cancel by accident.
        program(|p| {
            let a = p.input();
            let b = p.input();
            let c = p.input();
            let d = p.input();
            let t = p.constant(true);
            let ab = p.and(a, b);
            let cd = p.and(c, d);
            let n = p.not(ab);
            let x = p.xor(n, cd);
            let y = p.and(x, t);
            let z = p.or(y, a);
            let w = p.and(z, c);
            p.output(w);
            p.output(x);
        })
    }

    #[test]
    fn the_derived_walk_agrees_with_phase_ones_by_the_bit() {
        // The test this module exists to pass. Not "produces a valid proof" —
        // identical bits, for every party, for every AND gate, for every
        // witness in a sweep.
        let circuit = sample_circuit();
        let arity = circuit.arity() as usize;

        for pattern in 0..(1u32 << arity) {
            let witness: Vec<bool> = (0..arity).map(|i| pattern >> i & 1 == 1).collect();
            for seed in 0..4u8 {
                let (share_bits, tape_bits, sharing, tapes) =
                    shares_and_tapes(&circuit, &witness, seed);

                let mine = execute(&circuit, &share_bits, &tape_bits).expect("shapes agree");
                let theirs = mih_zkboo::decompose::execute(&circuit, &sharing, &tapes)
                    .expect("shapes agree");

                for party in 0..PARTIES {
                    assert_eq!(
                        mine.and_outputs(party),
                        theirs.and_outputs(party),
                        "AND outputs for party {party}, witness {witness:?}, seed {seed}"
                    );
                    assert_eq!(
                        mine.outputs(party),
                        theirs.output_share(party),
                        "output shares for party {party}, witness {witness:?}, seed {seed}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_derived_run_reconstructs_what_the_circuit_computes() {
        // Agreeing with Phase 1 would be worth little if Phase 1 and this were
        // both wrong, so this checks against the plain evaluator instead.
        let circuit = sample_circuit();
        let arity = circuit.arity() as usize;

        for pattern in 0..(1u32 << arity) {
            let witness: Vec<bool> = (0..arity).map(|i| pattern >> i & 1 == 1).collect();
            let (share_bits, tape_bits, _, _) = shares_and_tapes(&circuit, &witness, 9);
            let derived = execute(&circuit, &share_bits, &tape_bits).expect("shapes agree");
            assert_eq!(
                derived.reconstructed(),
                circuit.evaluate(&witness).expect("the witness fits"),
                "witness {witness:?}"
            );
        }
    }

    #[test]
    fn the_affine_convention_is_phase_ones_and_not_a_second_one() {
        // Not a re-derivation: the constant is imported. This asserts that the
        // import is the thing being used, which is the failure mode worth
        // guarding — a local `const AFFINE_PARTY: usize = 0` would compile,
        // agree today, and drift the first time Phase 1's changed.
        assert_eq!(AFFINE_PARTY, mih_zkboo::decompose::AFFINE_PARTY);

        // And the convention is observable: a circuit that is nothing but a
        // constant puts the whole value in one party's share.
        let circuit = program(|p| {
            let t = p.constant(true);
            p.output(t);
        });
        let shares: [Vec<bool>; PARTIES] = core::array::from_fn(|_| Vec::new());
        let tapes: [Vec<bool>; PARTIES] = core::array::from_fn(|_| Vec::new());
        let derived = execute(&circuit, &shares, &tapes).expect("no inputs, no AND gates");

        for party in 0..PARTIES {
            assert_eq!(
                derived.outputs(party),
                &[party == AFFINE_PARTY],
                "party {party} should hold {} of the constant",
                if party == AFFINE_PARTY { "all" } else { "none" }
            );
        }
        assert_eq!(derived.reconstructed(), vec![true]);
    }

    #[test]
    fn a_wrong_rotation_would_be_caught() {
        // The test above compares against Phase 1, so it would pass if both
        // rotated the same wrong way. This one does not: it checks that party
        // `i` reads party `i + 1` and not `i - 1`, by giving the three parties
        // distinguishable shares and asserting the broadcast bits differ in the
        // way the rotation predicts.
        let circuit = program(|p| {
            let a = p.input();
            let b = p.input();
            let c = p.and(a, b);
            p.output(c);
        });

        // Party 0 holds (1, 1), party 1 holds (1, 0), party 2 holds (0, 0).
        let shares = [vec![true, true], vec![true, false], vec![false, false]];
        let tapes: [Vec<bool>; PARTIES] = core::array::from_fn(|_| vec![false]);
        let derived = execute(&circuit, &shares, &tapes).expect("shapes agree");

        // Party 0's rule reads x_0 = 1, x_1 = 1, y_0 = 1, y_1 = 0:
        //   (1&1) ^ (1&1) ^ (1&0) = 0
        assert_eq!(derived.and_outputs(0), &[false]);
        // Party 1 reads x_1 = 1, x_2 = 0, y_1 = 0, y_2 = 0:
        //   (1&0) ^ (0&0) ^ (1&0) = 0
        assert_eq!(derived.and_outputs(1), &[false]);
        // Party 2 reads x_2 = 0, x_0 = 1, y_2 = 0, y_0 = 1:
        //   (0&0) ^ (1&0) ^ (0&1) = 0
        assert_eq!(derived.and_outputs(2), &[false]);

        // Reconstructed: x = 1^1^0 = 0, y = 1^0^0 = 1, so x&y = 0.
        assert_eq!(derived.reconstructed(), vec![false]);

        // Now a case where the rotation direction shows. Party 0 holds (1, 0),
        // party 1 (0, 1), party 2 (0, 0): x = 1, y = 1, product 1.
        let shares = [vec![true, false], vec![false, true], vec![false, false]];
        let derived = execute(&circuit, &shares, &tapes).expect("shapes agree");
        assert_eq!(derived.reconstructed(), vec![true]);
        // Party 0: x_0=1, x_1=0, y_0=0, y_1=1 -> (1&0)^(0&0)^(1&1) = 1.
        // Reading backwards instead would give x_2=0 in place of x_1 and
        // y_2=0 in place of y_1, so (1&0)^(0&0)^(1&0) = 0.
        assert_eq!(
            derived.and_outputs(0),
            &[true],
            "party 0 must read party 1's shares, not party 2's"
        );
    }

    #[test]
    fn shapes_that_do_not_fit_are_rejected() {
        let circuit = sample_circuit();
        let (mut share_bits, tape_bits, _, _) =
            shares_and_tapes(&circuit, &vec![true; circuit.arity() as usize], 1);

        share_bits[1].pop();
        assert_eq!(
            execute(&circuit, &share_bits, &tape_bits),
            Err(DeriveError::ArityMismatch {
                expected: circuit.arity() as usize,
                got: circuit.arity() as usize - 1,
            })
        );

        let (share_bits, mut tape_bits, _, _) =
            shares_and_tapes(&circuit, &vec![true; circuit.arity() as usize], 1);
        tape_bits[2].clear();
        assert!(matches!(
            execute(&circuit, &share_bits, &tape_bits),
            Err(DeriveError::TapeTooShort { .. })
        ));
    }

    #[test]
    fn the_derived_walk_handles_a_circuit_built_without_the_frontend() {
        // The frontend is a way to write circuits, not a requirement for being
        // decomposed. Phase 6 will have circuits from elsewhere and this walk
        // has to take them.
        let untyped = {
            let mut builder = CircuitBuilder::new();
            let a = builder.input();
            let b = builder.input();
            let m = builder.majority(a, b, a);
            builder.output(m);
            builder.build()
        };
        let (share_bits, tape_bits, sharing, tapes) = shares_and_tapes(&untyped, &[true, false], 3);
        let mine = execute(&untyped, &share_bits, &tape_bits).expect("shapes agree");
        let theirs = mih_zkboo::decompose::execute(&untyped, &sharing, &tapes).expect("shapes");
        assert_eq!(mine.and_outputs(0), theirs.and_outputs(0));
        assert_eq!(
            mine.reconstructed(),
            untyped.evaluate(&[true, false]).unwrap()
        );
    }
}
