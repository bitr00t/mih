//! Typed wires: the layer where a function is expressed once.
//!
//! This is the DSL, and it is deliberately the boring half of the crate. A
//! circuit is public — the verifier has it, the prover has it, it is in the
//! statement — so there is no leakage to track here. What there is to get wrong
//! is shape, and shape is what these types carry.
//!
//! Two things are enforced.
//!
//! **A wire belongs to the program that made it.** `Wire<'p>` is branded with
//! an invariant lifetime taken from its [`Program`], so a wire from one program
//! cannot be used in another. Without that, mixing two programs' wires would
//! produce a circuit whose gates reference indices from a different circuit —
//! which builds fine, evaluates fine, and computes something nobody asked for.
//! It is the kind of bug that would be found by a failing proof three phases
//! later.
//!
//! **A bundle knows how wide it is.** [`Bits`] carries its width as a const
//! generic, so XOR-ing a 32-bit word with a 64-bit one is a type error rather
//! than a silent truncation. SHA-256 is built almost entirely out of 32-bit
//! words and LowMC out of 128- and 256-bit blocks, and in both the width is a
//! real invariant that the hand-written versions carried only in the author's
//! head and in `assert_eq!`s.
//!
//! # Byte-identity, by construction
//!
//! The phase has to produce a prover whose output is byte-identical to the
//! hand-written one. A proof binds the circuit's shape and the gate order, so
//! the circuit has to come out gate for gate the same — not merely equivalent.
//!
//! That is a property of how this layer is built rather than something to be
//! tested for and hoped: every combinator here makes exactly one call to the
//! underlying `CircuitBuilder`, with the same arguments the hand-written code
//! would have made, in the same order. There is no reassociation, no common
//! subexpression elimination, no gate reordering, and there will not be. The
//! test in `identity` is a check on that discipline, not the reason to believe
//! it.
//!
//! Which means this DSL is not an optimising frontend and does not want to be.
//! An optimisation that changed the gate order would change every proof the
//! project has ever produced, and the vectors in `mih-sig` would catch it.

use core::marker::PhantomData;

use mih_circuit::{Circuit, CircuitBuilder, WireId};

/// Invariant in `'p`, so two programs' brands never unify.
type Brand<'p> = PhantomData<fn(&'p ()) -> &'p ()>;

/// A wire in program `'p`.
///
/// Copy, because a wire is an index and using one twice is ordinary: fan-out is
/// how circuits work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire<'p> {
    id: WireId,
    brand: Brand<'p>,
}

impl<'p> Wire<'p> {
    const fn new(id: WireId) -> Self {
        Wire {
            id,
            brand: PhantomData,
        }
    }

    /// The underlying index.
    ///
    /// Exposed for `lower` and for tests. A caller holding a raw `WireId` has
    /// stepped outside the brand, which is why there is no way back in.
    pub const fn id(self) -> WireId {
        self.id
    }
}

/// A fixed-width bundle of wires in program `'p`.
///
/// `N` is the width. Most of what a circuit does is word-at-a-time, and a
/// bundle is the unit the combinators work on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bits<'p, const N: usize> {
    wires: [Wire<'p>; N],
}

impl<'p, const N: usize> Bits<'p, N> {
    /// Assemble from wires of the same program.
    pub const fn from_wires(wires: [Wire<'p>; N]) -> Self {
        Bits { wires }
    }

    pub const fn wires(&self) -> &[Wire<'p>; N] {
        &self.wires
    }

    pub const fn width(&self) -> usize {
        N
    }

    /// Bit `index`, counted from the least significant end.
    pub const fn bit(&self, index: usize) -> Wire<'p> {
        self.wires[index]
    }

    /// Reinterpret as a slice, for the loops that have to index dynamically.
    pub fn as_slice(&self) -> &[Wire<'p>] {
        &self.wires
    }

    /// Rotate right by `k`, which costs no gates at all.
    ///
    /// SHA-256 is full of these and in the hand-written version they are index
    /// arithmetic on a `[WireId; 32]`. Here they are the same index arithmetic,
    /// but the width travels with the result.
    pub fn rotate_right(&self, k: usize) -> Self {
        let mut out = self.wires;
        let mut i = 0;
        while i < N {
            out[i] = self.wires[(i + k) % N];
            i += 1;
        }
        Bits { wires: out }
    }

    /// Shift right by `k`, filling with `zero`.
    ///
    /// Takes the zero wire rather than making one, so that a program's constant
    /// folding stays in one place and the gate count does not drift.
    pub fn shift_right(&self, k: usize, zero: Wire<'p>) -> Self {
        let mut out = [zero; N];
        let mut i = 0;
        while i + k < N {
            out[i] = self.wires[i + k];
            i += 1;
        }
        Bits { wires: out }
    }
}

/// A circuit under construction, and the brand its wires carry.
///
/// Built through [`program`], which is what ties `'p` to a single call.
pub struct Program<'p> {
    builder: CircuitBuilder,
    brand: Brand<'p>,
}

impl<'p> Program<'p> {
    /// A fresh input wire.
    pub fn input(&mut self) -> Wire<'p> {
        Wire::new(self.builder.input())
    }

    /// `N` fresh input wires as a bundle.
    pub fn input_bits<const N: usize>(&mut self) -> Bits<'p, N> {
        let mut wires = [Wire::new(self.builder.input()); N];
        for wire in wires.iter_mut().skip(1) {
            *wire = Wire::new(self.builder.input());
        }
        Bits { wires }
    }

    /// A constant.
    pub fn constant(&mut self, value: bool) -> Wire<'p> {
        Wire::new(self.builder.constant(value))
    }

    /// A constant bundle, least significant bit first.
    pub fn constant_bits<const N: usize>(&mut self, value: &[bool; N]) -> Bits<'p, N> {
        let mut wires = [Wire::new(self.builder.constant(value[0])); N];
        for (slot, &bit) in wires.iter_mut().zip(value.iter()).skip(1) {
            *slot = Wire::new(self.builder.constant(bit));
        }
        Bits { wires }
    }

    pub fn xor(&mut self, a: Wire<'p>, b: Wire<'p>) -> Wire<'p> {
        Wire::new(self.builder.xor(a.id, b.id))
    }

    pub fn and(&mut self, a: Wire<'p>, b: Wire<'p>) -> Wire<'p> {
        Wire::new(self.builder.and(a.id, b.id))
    }

    pub fn not(&mut self, a: Wire<'p>) -> Wire<'p> {
        Wire::new(self.builder.not(a.id))
    }

    pub fn or(&mut self, a: Wire<'p>, b: Wire<'p>) -> Wire<'p> {
        Wire::new(self.builder.or(a.id, b.id))
    }

    /// Bundle-wide XOR. The widths have to match, and the type says so.
    pub fn xor_bits<const N: usize>(&mut self, a: Bits<'p, N>, b: Bits<'p, N>) -> Bits<'p, N> {
        let mut out = a.wires;
        for i in 0..N {
            out[i] = self.xor(a.wires[i], b.wires[i]);
        }
        Bits { wires: out }
    }

    pub fn and_bits<const N: usize>(&mut self, a: Bits<'p, N>, b: Bits<'p, N>) -> Bits<'p, N> {
        let mut out = a.wires;
        for i in 0..N {
            out[i] = self.and(a.wires[i], b.wires[i]);
        }
        Bits { wires: out }
    }

    pub fn not_bits<const N: usize>(&mut self, a: Bits<'p, N>) -> Bits<'p, N> {
        let mut out = a.wires;
        for i in 0..N {
            out[i] = self.not(a.wires[i]);
        }
        Bits { wires: out }
    }

    /// Mark a wire as an output.
    pub fn output(&mut self, wire: Wire<'p>) {
        self.builder.output(wire.id);
    }

    /// Mark a bundle as outputs, least significant bit first.
    pub fn output_bits<const N: usize>(&mut self, bits: Bits<'p, N>) {
        for wire in bits.wires {
            self.builder.output(wire.id);
        }
    }

    /// AND gates emitted so far, which is the cost that matters.
    pub fn and_gates_so_far(&self) -> u32 {
        self.builder.and_gates_so_far()
    }

    /// Escape hatch to the untyped builder.
    ///
    /// Here because the typed layer is new and the hand-written circuits are
    /// not going to be ported in one step, and because a frontend with no way
    /// out is a frontend people work around by not using it. Anything reached
    /// through here is outside the brand and outside the width checking, which
    /// is the whole cost of using it.
    pub fn raw(&mut self) -> &mut CircuitBuilder {
        &mut self.builder
    }
}

/// Build a circuit in a typed program.
///
/// The closure's `'p` is fresh and cannot escape, which is what keeps one
/// program's wires out of another's gates.
///
/// ```
/// # use mih_lang::wire::program;
/// let circuit = program(|p| {
///     let a = p.input();
///     let b = p.input();
///     let c = p.and(a, b);
///     p.output(c);
/// });
/// assert_eq!(circuit.and_gates(), 1);
/// ```
pub fn program<F>(build: F) -> Circuit
where
    F: for<'p> FnOnce(&mut Program<'p>),
{
    let mut program = Program {
        builder: CircuitBuilder::new(),
        brand: PhantomData,
    };
    build(&mut program);
    program.builder.build()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_emits_the_gates_it_was_asked_for_and_no_others() {
        // The property byte-identity rests on. One combinator call, one gate,
        // in order.
        let circuit = program(|p| {
            let a = p.input();
            let b = p.input();
            let x = p.xor(a, b);
            let y = p.and(a, b);
            let z = p.xor(x, y);
            p.output(z);
        });
        assert_eq!(circuit.and_gates(), 1);
        assert_eq!(circuit.arity(), 2);
        assert_eq!(circuit.outputs().len(), 1);

        // a^b ^ (a&b) is a|b, which is a check on the semantics rather than the
        // count.
        for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
            assert_eq!(circuit.evaluate(&[a, b]).expect("two inputs"), vec![a || b]);
        }
    }

    #[test]
    fn a_typed_program_produces_the_same_circuit_as_the_untyped_builder() {
        // The claim in the module documentation, at the smallest scale that can
        // carry it. `identity` makes the same comparison for SHA-256 and LowMC.
        let typed = program(|p| {
            let a = p.input();
            let b = p.input();
            let c = p.input();
            let ab = p.and(a, b);
            let bc = p.and(b, c);
            let out = p.xor(ab, bc);
            p.output(out);
        });

        let untyped = {
            let mut builder = CircuitBuilder::new();
            let a = builder.input();
            let b = builder.input();
            let c = builder.input();
            let ab = builder.and(a, b);
            let bc = builder.and(b, c);
            let out = builder.xor(ab, bc);
            builder.output(out);
            builder.build()
        };

        assert_eq!(typed.gates(), untyped.gates());
        assert_eq!(typed.outputs(), untyped.outputs());
        assert_eq!(typed.arity(), untyped.arity());
    }

    #[test]
    fn bundles_carry_their_width_through_the_combinators() {
        let circuit = program(|p| {
            let a: Bits<8> = p.input_bits();
            let b: Bits<8> = p.input_bits();
            let x = p.xor_bits(a, b);
            let y = p.and_bits(a, b);
            let z = p.xor_bits(x, y);
            assert_eq!(z.width(), 8);
            p.output_bits(z);
        });
        assert_eq!(circuit.arity(), 16);
        assert_eq!(circuit.and_gates(), 8);
        assert_eq!(circuit.outputs().len(), 8);
    }

    #[test]
    fn input_bits_allocates_in_order() {
        // The bundle's bit i has to be the i-th input, or every circuit ported
        // to this frontend would have its inputs permuted — which type-checks,
        // evaluates, and quietly computes a different function of the witness.
        let circuit = program(|p| {
            let a: Bits<4> = p.input_bits();
            for i in 0..4 {
                assert_eq!(a.bit(i).id(), i as u32);
            }
            p.output_bits(a);
        });
        assert_eq!(circuit.arity(), 4);

        // And the identity circuit really is the identity, bit for bit.
        let input = vec![true, false, true, true];
        assert_eq!(circuit.evaluate(&input).expect("four inputs"), input);
    }

    #[test]
    fn rotation_and_shift_cost_nothing() {
        // Both are index arithmetic. If either ever emitted a gate, SHA-256's
        // gate count would move and every proof with it.
        let circuit = program(|p| {
            let zero = p.constant(false);
            let a: Bits<8> = p.input_bits();
            let r = a.rotate_right(3);
            let s = a.shift_right(3, zero);
            p.output_bits(r);
            p.output_bits(s);
        });
        assert_eq!(circuit.and_gates(), 0);
        assert_eq!(circuit.outputs().len(), 16);

        let input = vec![true, false, false, false, false, false, false, true];
        let out = circuit.evaluate(&input).expect("eight inputs");
        // Rotation: bit i of the result is bit (i+3) mod 8 of the input.
        for i in 0..8 {
            assert_eq!(out[i], input[(i + 3) % 8], "rotate bit {i}");
        }
        // Shift: the top three bits are the fill.
        for i in 0..5 {
            assert_eq!(out[8 + i], input[i + 3], "shift bit {i}");
        }
        for i in 5..8 {
            assert!(!out[8 + i], "shift fill bit {i}");
        }
    }

    #[test]
    fn this_layer_inherits_the_builders_folding_set_and_adds_nothing() {
        // Byte-identity rests on knowing exactly what the IR folds, and Phase 0
        // fixed that set deliberately: constant operands, `x XOR x`, `x AND x`,
        // and double negation, with no common subexpression elimination and no
        // rewriting. Its stated reason was that "Phase 5 needs an IR whose
        // output is predictable", which is this phase collecting on that.
        //
        // This test is the set, written out. The first draft of it assumed
        // `and(a, a)` cost a gate and failed, which is how the set got read
        // properly rather than assumed.
        let folded = program(|p| {
            let a = p.input();
            let b = p.input();

            // x AND x is x, x XOR x is zero: no gates for either.
            let aa = p.and(a, a);
            let axa = p.xor(a, a);
            // Double negation is the original wire.
            let n = p.not(a);
            let nn = p.not(n);
            assert_eq!(aa, a);
            assert_eq!(nn, a);

            // The one real gate in the program.
            let real = p.and(a, b);
            p.output(real);
            p.output(axa);
        });
        assert_eq!(folded.and_gates(), 1, "only the genuine AND should remain");

        // What is *not* folded: two structurally identical subexpressions are
        // two gates, because common subexpression elimination is synthesis and
        // Phase 0 declined it.
        let duplicated = program(|p| {
            let a = p.input();
            let b = p.input();
            let first = p.and(a, b);
            let second = p.and(a, b);
            let out = p.xor(first, second);
            p.output(out);
        });
        assert_eq!(
            duplicated.and_gates(),
            2,
            "identical subexpressions are not shared"
        );
        // And the XOR of the two folds to zero only because the wires differ,
        // so this is a constant-false output computed with two AND gates: the
        // deliberately unoptimised behaviour, spelled out.
        assert_eq!(
            duplicated.evaluate(&[true, true]).expect("two"),
            vec![false]
        );
    }

    #[test]
    fn the_brand_keeps_one_programs_wires_inside_it() {
        // The positive half of the brand, and the only half this crate tests.
        //
        // The violation — a wire escaping its closure and entering another
        // program's gate — is a borrow-check error, because the brand is an
        // invariant lifetime. Its text belongs to rustc, which renders it
        // differently between toolchains, so it is not in the compile-fail
        // suite; `tests/compile_fail.rs` says why at length.
        //
        // What can be stated here is that within one program the brand costs
        // nothing: every wire a program hands out is usable in that program's
        // gates, and the closure is where the brand begins and ends.
        let circuit = program(|p| {
            let a = p.input();
            let b = p.input();
            let first = p.and(a, b);
            // A wire from a bundle and a loose wire are the same brand.
            let bits: Bits<2> = p.input_bits();
            let second = p.and(first, bits.bit(0));
            let third = p.xor(second, bits.bit(1));
            p.output(third);
        });
        assert_eq!(circuit.arity(), 4);
        assert_eq!(circuit.and_gates(), 2);

        // And two programs built one after another are independent: the second
        // starts its wire numbering from zero, which is what makes a stray wire
        // from the first one dangerous rather than merely wrong.
        let other = program(|p| {
            let a = p.input();
            p.output(a);
        });
        assert_eq!(other.arity(), 1);
        assert_eq!(other.gates().len(), 1);
    }

    #[test]
    fn fan_out_is_free_and_a_wire_is_copy() {
        // Using a wire twice is how circuits work and must cost nothing. The
        // test is here so that making `Wire` move-only, or adding a linearity
        // check, has to be a deliberate decision rather than an accident.
        let circuit = program(|p| {
            let a = p.input();
            let b = p.input();
            let ab = p.and(a, b);
            let out = p.and(a, ab);
            p.output(out);
        });
        assert_eq!(circuit.arity(), 2);
        assert_eq!(circuit.and_gates(), 2);
        assert_eq!(
            circuit.evaluate(&[true, true]).expect("two inputs"),
            vec![true]
        );
        assert_eq!(
            circuit.evaluate(&[true, false]).expect("two inputs"),
            vec![false]
        );
    }

    #[test]
    fn constants_are_folded_by_the_builder_and_not_by_this_layer() {
        // Phase 0 decided that constant folding happens in the builder, eagerly
        // and no further. This layer must not add a second opinion: if it
        // folded too, the two would disagree somewhere and the gate counts
        // would stop matching the hand-written circuits.
        let typed = program(|p| {
            let t = p.constant(true);
            let a = p.input();
            let out = p.and(t, a);
            p.output(out);
        });
        let untyped = {
            let mut builder = CircuitBuilder::new();
            let t = builder.constant(true);
            let a = builder.input();
            let out = builder.and(t, a);
            builder.output(out);
            builder.build()
        };
        assert_eq!(typed.gates(), untyped.gates());
        assert_eq!(typed.and_gates(), untyped.and_gates());
    }

    #[test]
    fn the_escape_hatch_reaches_the_same_builder() {
        // It has to, or a partially ported circuit would be two circuits.
        let circuit = program(|p| {
            let a = p.input();
            let raw_b = p.raw().input();
            let b = Wire::new(raw_b);
            let out = p.and(a, b);
            p.output(out);
        });
        assert_eq!(circuit.arity(), 2);
        assert_eq!(circuit.and_gates(), 1);
        assert_eq!(
            circuit.evaluate(&[true, true]).expect("two inputs"),
            vec![true]
        );
    }
}
