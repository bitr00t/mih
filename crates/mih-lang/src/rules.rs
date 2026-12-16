//! The gate rules, carrying their leakage obligations.
//!
//! Where [`crate::leak`] defines the rule and this module obeys it. Everything
//! here is party-local code: what one party computes, from what, and what it is
//! allowed to put into the view it commits to.
//!
//! # Computing is free, emitting is not
//!
//! A prover knows everything. It holds all three shares and all three tapes,
//! and nothing stops it computing any function of them — in Phase 1 it does
//! exactly that, because `execute` runs all three parties in one pass. So the
//! obligation cannot be "party `i` may not compute from share `i + 2`"; that
//! would be false about the implementation and would forbid writing the prover
//! at all.
//!
//! The obligation is on what enters a *view*. A view is what gets committed and
//! possibly opened, so it is the only place leakage can happen. Accordingly
//! [`Local`] values are constructible from any share — reading
//! [`share_of`] for a forbidden party is allowed and types fine — and the bound
//! appears on [`emit`], which is the one way a value becomes part of a view.
//!
//! That split is the design decision of this module and it took one false start
//! to find. Putting the bound on construction made the hand-written prover
//! untypable while letting a leak through anywhere a value was built in two
//! steps; putting it on emission makes the prover typable and the leak
//! impossible, because there is no other door.
//!
//! # The AND rule, and why it is exactly at the limit
//!
//! ```text
//! z_i = (x_i & y_i) ^ (x_{i+1} & y_i) ^ (x_i & y_{i+1}) ^ R_i ^ R_{i+1}
//! ```
//!
//! Party `i` reads shares `i` and `i + 1` and tapes `i` and `i + 1`. That is
//! [`OwnAndNext`] in both components, which is the largest set
//! [`HoldableBy`] accepts. The rule does not have slack: adding any term from
//! party `i + 2` takes it over the line, which is what the compile-fail suite
//! demonstrates and what the protocol's security rests on.
//!
//! [`OwnAndNext`]: crate::leak::OwnAndNext
//! [`HoldableBy`]: crate::leak::HoldableBy

use core::marker::PhantomData;

use crate::leak::{
    hold, HoldableBy, Leakage, OwnShare, Party, Public, Union, UnionWith, P0, P1, P2,
};

/// The dependency set containing only party `Q`'s share.
///
/// The same type as [`OwnShare`], under the name that reads correctly when a
/// rule for party `P` refers to some other party's share. Two names because a
/// rule says both "my own share" and "party `Q`'s share" and they mean
/// different things to a reader even though the position is computed the same
/// way.
pub type ShareOf<Q> = OwnShare<Q>;

/// The dependency set containing only party `Q`'s tape.
pub type TapeOf<Q> = OwnShare<Q>;

/// A bit computed by party `P`, tagged with what it was computed from.
///
/// The bit is real: this is not a phantom calculation. The type travels beside
/// the value so that the leakage of a result is the union of its operands'
/// without the author of a rule having to track it.
#[derive(Clone, Copy, Debug)]
pub struct Local<P, L> {
    bit: bool,
    marker: PhantomData<(P, L)>,
}

impl<P: Party, L> Local<P, L> {
    const fn tag(bit: bool) -> Self {
        Local {
            bit,
            marker: PhantomData,
        }
    }

    /// The bit, without checking anything.
    ///
    /// For the prover's internal arithmetic, which is allowed to look at
    /// whatever it computed. [`emit`] is the checked exit.
    pub const fn peek(self) -> bool {
        self.bit
    }
}

/// Public data, which anyone may hold.
pub const fn public<P: Party>(bit: bool) -> Local<P, Leakage<Public, Public>> {
    Local::tag(bit)
}

/// Party `Q`'s share of a wire, as read by party `P`.
///
/// Constructible for any pair, including the forbidden one. The type records
/// which share it was, and [`emit`] is where that record is checked.
pub const fn share_of<P: Party, Q: Party>(bit: bool) -> Local<P, Leakage<ShareOf<Q>, Public>> {
    Local::tag(bit)
}

/// A bit of party `Q`'s tape, as read by party `P`.
pub const fn tape_of<P: Party, Q: Party>(bit: bool) -> Local<P, Leakage<Public, TapeOf<Q>>> {
    Local::tag(bit)
}

/// XOR, which is linear and costs nothing.
pub fn xor<P: Party, A, B>(a: Local<P, A>, b: Local<P, B>) -> Local<P, Union<A, B>>
where
    P: Party,
    A: UnionWith<B>,
{
    Local::tag(a.bit ^ b.bit)
}

/// AND of two party-local bits.
pub fn and<P: Party, A, B>(a: Local<P, A>, b: Local<P, B>) -> Local<P, Union<A, B>>
where
    P: Party,
    A: UnionWith<B>,
{
    Local::tag(a.bit & b.bit)
}

/// NOT, which changes nothing about what a value depends on.
pub fn not<P: Party, L>(a: Local<P, L>) -> Local<P, L> {
    Local::tag(!a.bit)
}

/// Put a value into party `P`'s view.
///
/// The one checked exit, and the only place in this crate where a leakage
/// obligation is discharged. A value whose dependencies party `P` may not read
/// does not pass, and the error names the property rather than the missing
/// impl.
pub fn emit<P: Party, L: HoldableBy<P>>(value: Local<P, L>) -> bool {
    hold::<P, L>();
    value.bit
}

/// One party's share of a wire, and its successor's.
#[derive(Clone, Copy, Debug)]
pub struct Pair {
    pub own: bool,
    pub next: bool,
}

/// The (2,3) AND rule, written once and instantiated for each party.
///
/// ```text
/// z_i = (x_i & y_i) ^ (x_{i+1} & y_i) ^ (x_i & y_{i+1}) ^ R_i ^ R_{i+1}
/// ```
///
/// Three concrete functions rather than one generic over `P`, which was the
/// first attempt. Generically, `ShareOf<P::Next>` is an opaque associated type
/// and every intermediate union needs its own `where` clause — a dozen bounds
/// restating what the rule already says, and the kind of signature nobody reads
/// closely enough to notice an error in.
///
/// Three instantiations are also the stronger statement. Each is type-checked
/// with concrete types against the leakage rule, so there is no generic bound
/// that could be satisfiable for one party and wrong for another. The rule
/// itself appears once, in this macro, which is what the roadmap asks for:
/// express it once, derive the parties.
macro_rules! and_rule_for {
    ($name:ident, $party:ty, $next:ty, $doc:expr) => {
        #[doc = $doc]
        ///
        /// Returns the bit this party broadcasts. The leakage obligation is
        /// discharged by the [`emit`] at the end: if this expression ever grew
        /// a term from the forbidden party, the function would stop compiling.
        pub fn $name(x: Pair, y: Pair, tape: Pair) -> bool {
            let x_own = share_of::<$party, $party>(x.own);
            let x_next = share_of::<$party, $next>(x.next);
            let y_own = share_of::<$party, $party>(y.own);
            let y_next = share_of::<$party, $next>(y.next);
            let r_own = tape_of::<$party, $party>(tape.own);
            let r_next = tape_of::<$party, $next>(tape.next);

            let own_own = and(x_own, y_own);
            let next_own = and(x_next, y_own);
            let own_next = and(x_own, y_next);
            let cross = xor(next_own, own_next);
            let product = xor(own_own, cross);
            let randomness = xor(r_own, r_next);
            emit(xor(product, randomness))
        }
    };
}

and_rule_for!(
    and_gate_p0,
    P0,
    P1,
    "The AND rule for party 0, which reads shares 0 and 1."
);
and_rule_for!(
    and_gate_p1,
    P1,
    P2,
    "The AND rule for party 1, which reads shares 1 and 2."
);
and_rule_for!(
    and_gate_p2,
    P2,
    P0,
    "The AND rule for party 2, which reads shares 2 and 0."
);

/// The AND rule for a party index known only at runtime.
///
/// A circuit walk has an index, not a type. The three arms are the three
/// type-checked instantiations, and there is no fourth, which is what sealing
/// [`Party`] guarantees.
pub fn and_gate_at(party: usize, x: Pair, y: Pair, tape: Pair) -> bool {
    match party % 3 {
        0 => and_gate_p0(x, y, tape),
        1 => and_gate_p1(x, y, tape),
        _ => and_gate_p2(x, y, tape),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::leak::{Deps, No, OwnAndNext, Yes};

    #[test]
    fn the_and_rule_produces_exactly_the_permitted_leakage() {
        // Not that it is permitted — that it is permitted and no smaller. A
        // rule typed more loosely than it needs would accept a leaky successor
        // silently; one typed more tightly would not be the real rule.
        assert_eq!(
            <Union<ShareOf<P0>, ShareOf<P1>>>::mask(),
            <OwnAndNext<P0>>::mask()
        );
        assert_eq!(
            <Union<ShareOf<P1>, ShareOf<P2>>>::mask(),
            <OwnAndNext<P1>>::mask()
        );
        assert_eq!(
            <Union<ShareOf<P2>, ShareOf<P0>>>::mask(),
            <OwnAndNext<P2>>::mask()
        );
    }

    #[test]
    fn the_rule_sits_exactly_at_the_limit() {
        // Adding the forbidden share to the rule's leakage gives a set that no
        // party may hold. This is the compile-fail suite's claim, checked here
        // at the level of the masks so that the suite is testing a property
        // that is true rather than a trait that happens to be unimplemented.
        assert_eq!(<Union<OwnAndNext<P0>, ShareOf<P2>>>::mask(), [true; 3]);
        assert_eq!(<Union<OwnAndNext<P1>, ShareOf<P0>>>::mask(), [true; 3]);
        assert_eq!(<Union<OwnAndNext<P2>, ShareOf<P1>>>::mask(), [true; 3]);

        // That all three set is holdable by nobody is the other half, and it is
        // not assertable from here: there is no way to write "this trait is not
        // implemented" as a runtime test. The first draft of this reached for
        // `core::any::type_name` and string-matched it, which checks nothing at
        // all — a trait impl is not a substring. The real statement lives in
        // `tests/compile-fail/`, and `leak`'s counting test approaches it from
        // the mask side: a set of all three reaches no view.
        assert_eq!(<Deps<Yes, Yes, Yes>>::mask(), [true; 3]);
    }

    #[test]
    fn the_typed_and_rule_computes_the_same_bits_as_phase_ones() {
        // The rule is not a phantom. It computes, and what it computes has to
        // be the decomposition Phase 1 wrote by hand and Phases 2 to 4 built
        // on. If these disagree the type system is describing a protocol
        // nobody is running.
        for bits in 0..64u8 {
            let x = Pair {
                own: bits & 1 != 0,
                next: bits & 2 != 0,
            };
            let y = Pair {
                own: bits & 4 != 0,
                next: bits & 8 != 0,
            };
            let tape = Pair {
                own: bits & 16 != 0,
                next: bits & 32 != 0,
            };

            let mine = and_gate_p0(x, y, tape);
            let theirs = mih_zkboo::decompose::and_rule(
                [x.own, x.next],
                [y.own, y.next],
                [tape.own, tape.next],
            );
            assert_eq!(mine, theirs, "inputs {bits:#08b}");
        }
    }

    #[test]
    fn the_three_shares_of_an_and_gate_reconstruct_the_product() {
        // The property the rule exists for, checked through the typed path. Each
        // party runs the rule on its own pair, the three broadcasts XOR to the
        // product of the reconstructed inputs, and the tapes cancel because each
        // appears exactly twice.
        for x in 0..8u8 {
            for y in 0..8u8 {
                for r in 0..8u8 {
                    let xs = [x & 1 != 0, x & 2 != 0, x & 4 != 0];
                    let ys = [y & 1 != 0, y & 2 != 0, y & 4 != 0];
                    let rs = [r & 1 != 0, r & 2 != 0, r & 4 != 0];

                    let mut reconstructed = false;
                    for i in 0..3 {
                        reconstructed ^= and_gate_at(
                            i,
                            Pair {
                                own: xs[i],
                                next: xs[(i + 1) % 3],
                            },
                            Pair {
                                own: ys[i],
                                next: ys[(i + 1) % 3],
                            },
                            Pair {
                                own: rs[i],
                                next: rs[(i + 1) % 3],
                            },
                        );
                    }

                    let x_value = xs[0] ^ xs[1] ^ xs[2];
                    let y_value = ys[0] ^ ys[1] ^ ys[2];
                    assert_eq!(
                        reconstructed,
                        x_value & y_value,
                        "x {xs:?} y {ys:?} r {rs:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_runtime_dispatch_covers_the_cycle_and_nothing_else() {
        // `and_gate_at` exists because a circuit walk has an index rather than a
        // type. Each arm must be the party it claims, or a walk would apply
        // party 1's rule under party 0's index and the shares would rotate the
        // wrong way — which still reconstructs for some inputs, so a weaker test
        // would pass.
        let x = Pair {
            own: true,
            next: false,
        };
        let y = Pair {
            own: true,
            next: true,
        };
        let tape = Pair {
            own: false,
            next: true,
        };
        assert_eq!(and_gate_at(0, x, y, tape), and_gate_p0(x, y, tape));
        assert_eq!(and_gate_at(1, x, y, tape), and_gate_p1(x, y, tape));
        assert_eq!(and_gate_at(2, x, y, tape), and_gate_p2(x, y, tape));
        assert_eq!(and_gate_at(3, x, y, tape), and_gate_p0(x, y, tape));
    }

    #[test]
    fn computing_from_a_forbidden_share_is_allowed_and_emitting_it_is_not() {
        // The design decision of this module, as a test of the half that can be
        // tested here. Party 0 may build a value out of party 2's share — the
        // prover does exactly this, because it runs all three parties — and the
        // type records it.
        let forbidden = share_of::<P0, P2>(true);
        let mine = share_of::<P0, P0>(true);
        let combined = xor(mine, forbidden);
        assert!(!combined.peek(), "true ^ true");

        // What cannot happen is `emit(combined)`, and that case lives in
        // `tests/compile-fail/` because a test that fails to compile fails the
        // build. What can be checked here is that the type really did record
        // the forbidden dependency, so that the suite is exercising a real tag
        // rather than a coincidence.
        assert_eq!(
            <Union<ShareOf<P0>, ShareOf<P2>>>::mask(),
            [true, false, true]
        );

        // And the legal combination emits.
        let legal = xor(share_of::<P0, P0>(true), share_of::<P0, P1>(false));
        assert!(emit(legal));

        // Public data emits from any party.
        assert!(emit(public::<P0>(true)));
        assert!(emit(public::<P1>(true)));
        assert!(emit(public::<P2>(true)));
    }

    #[test]
    fn not_preserves_the_leakage_of_its_operand() {
        // NOT is affine, so it changes the value and not what the value came
        // from. If it widened the type, every affine gate would push a rule
        // towards the limit for no reason.
        //
        // Note what `emit` returns: the bit, not a verdict. The obligation is
        // discharged at compile time, so there is nothing for it to report at
        // runtime, and `assert!(emit(x))` asserts that the emitted bit was
        // true. The first version of this test read it as "emitting succeeded"
        // and failed on a value that was correctly `false`.
        let a = share_of::<P1, P1>(true);
        let b = not(a);
        assert!(!b.peek());
        assert_eq!(emit(b), false, "not(true) is false, and it emits");

        // The type is unchanged, which this states by annotating it: the
        // annotation only compiles if `not` returned the same leakage it was
        // given.
        let c: Local<P1, Leakage<ShareOf<P1>, Public>> = not(share_of::<P1, P1>(false));
        assert!(emit(c));
    }

    #[test]
    fn the_leakage_of_a_long_chain_is_the_union_of_its_sources() {
        // Compositionality, which is what makes the system usable: an author
        // writes the rule and the tracking happens.
        let value = xor(
            xor(share_of::<P2, P2>(true), tape_of::<P2, P2>(true)),
            xor(share_of::<P2, P0>(false), tape_of::<P2, P0>(false)),
        );
        assert!(!value.peek());
        assert!(!emit(value));

        assert_eq!(
            <Union<ShareOf<P2>, ShareOf<P0>>>::mask(),
            [true, false, true]
        );
        assert_eq!(<OwnAndNext<P2>>::mask(), [true, false, true]);

        // Deps<No, No, No> is the unit, so folding in public data changes
        // nothing about what may hold the result.
        let with_public = xor(share_of::<P2, P2>(true), public::<P2>(true));
        assert!(emit(not(with_public)));
        let _: Deps<No, No, No> = Public::new();
    }
}
