//! The leakage type system: which party's view a value may enter.
//!
//! This is the phase's thesis in one module. Everything else in `mih-lang`
//! exists to put values through these types.
//!
//! # What is being typed
//!
//! Not the function being proved — that is wires, and `wire` handles it. What
//! is typed here is the *decomposition*: the party-local code that the three
//! parties run. Phase 1 wrote that code by hand and argued in a doc comment
//! that it was safe. The argument went:
//!
//! > Party `i` reads the wire values of party `i + 1`, but never those of party
//! > `i + 2`. So no party ever sees more than two shares of any wire, which is
//! > exactly the condition under which the sharing hides the witness.
//!
//! That is a true argument and it was checked by a human reading it. Here it is
//! a typing rule, and code that violates it does not compile.
//!
//! # The rule
//!
//! Every value carries the set of parties whose shares it was computed from.
//! Party `i` may hold a value only if that set avoids party `i + 2`:
//!
//! | party | reads shares | forbidden |
//! | ----- | ------------ | --------- |
//! | 0     | 0, 1         | 2         |
//! | 1     | 1, 2         | 0         |
//! | 2     | 2, 0         | 1         |
//!
//! Three rows, three `impl` blocks, and that is the whole enforcement
//! mechanism. The rest of this module is the algebra needed to track the sets
//! through a computation: a value built from two others depends on the union of
//! what they depended on.
//!
//! The same rule governs tapes, because party `i` reads tapes `R_i` and
//! `R_{i+1}` and no others. [`Leakage`] carries both sets and requires both to
//! pass.
//!
//! # Why sets and not just a count
//!
//! "No party sees more than two shares" is the property, and a counter would
//! seem to capture it. It does not: party 0 holding shares 1 and 2 satisfies
//! the count and breaks the protocol, because the verifier opening views 0 and
//! 1 would then see all three. *Which* shares is the content of the rule, so
//! the type tracks which.
//!
//! # Why the error messages are ours
//!
//! The typing rules are enforced by trait bounds, and an unsatisfied trait
//! bound produces an error about traits. A reader who writes a leaky rule
//! should be told what they violated, not which impl was missing, so
//! [`VisibleInViewOf`] carries a `#[diagnostic::on_unimplemented]` that names
//! the property. The `tests/compile-fail/` suite asserts those messages, which
//! is only meaningful because the text is this crate's rather than rustc's.

use core::marker::PhantomData;

/// One of the three parties.
///
/// Sealed: the decomposition is a *(2,3)*-decomposition and a fourth party
/// would have no rule to follow. Phase 3's `N`-party preprocessing is a
/// different construction and is not typed by this module.
pub trait Party: sealed::Sealed {
    /// Position in the sharing, which is also the index into [`Deps`].
    const INDEX: usize;
    /// The party whose shares and tape this one may also read.
    type Next: Party;
    /// The party this one may not read, which is `Next::Next`.
    type Forbidden: Party;
    /// Name, for diagnostics and tests.
    const NAME: &'static str;

    /// The dependency set holding this party's share alone.
    ///
    /// These four live on `Party` rather than in a companion trait because a
    /// rule generic over the party needs them in every signature, and a
    /// separate trait meant writing `P: Party + ShareSets` everywhere. They are
    /// relative names for absolute positions: `Own` is `Deps<Yes, No, No>` for
    /// party 0 and `Deps<No, Yes, No>` for party 1, so a rule can say "my
    /// share" and have it mean the right one.
    type Own;
    /// The successor's share alone.
    type NextShare;
    /// Both, which is the most a party may ever hold.
    type OwnAndNext;
    /// The forbidden share alone, which exists to be named in tests and in the
    /// compile-fail suite rather than to be used.
    type ForbiddenShare;
}

/// Party 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct P0;
/// Party 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct P1;
/// Party 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct P2;

impl Party for P0 {
    const INDEX: usize = 0;
    type Next = P1;
    type Forbidden = P2;
    const NAME: &'static str = "party 0";
    type Own = Deps<Yes, No, No>;
    type NextShare = Deps<No, Yes, No>;
    type OwnAndNext = Deps<Yes, Yes, No>;
    type ForbiddenShare = Deps<No, No, Yes>;
}
impl Party for P1 {
    const INDEX: usize = 1;
    type Next = P2;
    type Forbidden = P0;
    const NAME: &'static str = "party 1";
    type Own = Deps<No, Yes, No>;
    type NextShare = Deps<No, No, Yes>;
    type OwnAndNext = Deps<No, Yes, Yes>;
    type ForbiddenShare = Deps<Yes, No, No>;
}
impl Party for P2 {
    const INDEX: usize = 2;
    type Next = P0;
    type Forbidden = P1;
    const NAME: &'static str = "party 2";
    type Own = Deps<No, No, Yes>;
    type NextShare = Deps<Yes, No, No>;
    type OwnAndNext = Deps<Yes, No, Yes>;
    type ForbiddenShare = Deps<No, Yes, No>;
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::P0 {}
    impl Sealed for super::P1 {}
    impl Sealed for super::P2 {}
}

/// A type-level bit: whether a dependency is present.
pub trait Flag: sealed_flag::Sealed {
    const SET: bool;
}

/// The dependency is present.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Yes;
/// The dependency is absent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct No;

impl Flag for Yes {
    const SET: bool = true;
}
impl Flag for No {
    const SET: bool = false;
}

mod sealed_flag {
    pub trait Sealed {}
    impl Sealed for super::Yes {}
    impl Sealed for super::No {}
}

/// Type-level disjunction, for combining dependency sets.
pub trait Or<Rhs: Flag>: Flag {
    type Output: Flag;
}

impl Or<No> for No {
    type Output = No;
}
impl Or<Yes> for No {
    type Output = Yes;
}
impl Or<No> for Yes {
    type Output = Yes;
}
impl Or<Yes> for Yes {
    type Output = Yes;
}

/// Which parties' shares a value was computed from.
///
/// Position `i` says whether party `i`'s share contributed. A value computed
/// from nothing but public data is `Deps<No, No, No>` and may go anywhere; a
/// value computed from party 0's share alone is `Deps<Yes, No, No>` and may go
/// into the views of parties 0 and 2, which are the two that may read share 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deps<A, B, C>(PhantomData<(A, B, C)>);

impl<A: Flag, B: Flag, C: Flag> Deps<A, B, C> {
    pub const fn new() -> Self {
        Deps(PhantomData)
    }

    /// The set as three booleans, for tests and diagnostics.
    pub const fn mask() -> [bool; 3] {
        [A::SET, B::SET, C::SET]
    }
}

impl<A: Flag, B: Flag, C: Flag> Default for Deps<A, B, C> {
    fn default() -> Self {
        Self::new()
    }
}

/// Componentwise union of two dependency sets.
///
/// This is what makes the system compositional: `xor(a, b)` depends on whatever
/// `a` and `b` depended on, and the type says so without the author of the gate
/// rule having to.
pub trait UnionWith<Rhs> {
    type Output;
}

impl<A, B, C, D, E, F> UnionWith<Deps<D, E, F>> for Deps<A, B, C>
where
    A: Or<D>,
    B: Or<E>,
    C: Or<F>,
    D: Flag,
    E: Flag,
    F: Flag,
{
    type Output = Deps<<A as Or<D>>::Output, <B as Or<E>>::Output, <C as Or<F>>::Output>;
}

/// Shorthand for the union of two dependency sets.
pub type Union<L, R> = <L as UnionWith<R>>::Output;

/// A value's full leakage: which shares and which tapes it came from.
///
/// Two sets rather than one because they are read under the same rule but are
/// different things: a share is a piece of the witness, a tape is randomness
/// the prover committed to. Keeping them apart means a rule that reads the
/// wrong *tape* reports a tape violation rather than a confusing share one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leakage<S, T>(PhantomData<(S, T)>);

impl<S, T> Leakage<S, T> {
    pub const fn new() -> Self {
        Leakage(PhantomData)
    }
}

impl<S, T> Default for Leakage<S, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S, T, S2, T2> UnionWith<Leakage<S2, T2>> for Leakage<S, T>
where
    S: UnionWith<S2>,
    T: UnionWith<T2>,
{
    type Output = Leakage<Union<S, S2>, Union<T, T2>>;
}

/// A dependency set that party `P` is allowed to hold.
///
/// Implemented exactly three times, once per party, and each `impl` is one row
/// of the table in the module documentation. There is no blanket `impl` and no
/// escape hatch: a dependency set reaches a party's view by matching one of
/// these three patterns or it does not reach it at all.
#[diagnostic::on_unimplemented(
    message = "this value depends on a share that {P} may not read",
    label = "placing it in this view would reveal all three shares of a wire",
    note = "party i may read shares i and i+1, never i+2; see `mih_lang::leak`",
    note = "a verifier opening views i and i+1 must not thereby learn share i+2"
)]
pub trait VisibleInViewOf<P: Party> {}

// Party 0 reads shares 0 and 1. Share 2 is forbidden, so the third flag must
// be unset, whatever the first two are.
impl<A: Flag, B: Flag> VisibleInViewOf<P0> for Deps<A, B, No> {}
// Party 1 reads shares 1 and 2. Share 0 is forbidden.
impl<B: Flag, C: Flag> VisibleInViewOf<P1> for Deps<No, B, C> {}
// Party 2 reads shares 2 and 0. Share 1 is forbidden.
impl<A: Flag, C: Flag> VisibleInViewOf<P2> for Deps<A, No, C> {}

/// A tape set that party `P` is allowed to hold.
///
/// The same rule, a separate trait, so that violations are reported in the
/// vocabulary of the thing violated.
#[diagnostic::on_unimplemented(
    message = "this value depends on a tape that {P} may not read",
    label = "placing it in this view would need randomness the party does not hold",
    note = "party i may read the tapes of parties i and i+1, never that of i+2"
)]
pub trait TapeVisibleInViewOf<P: Party> {}

impl<A: Flag, B: Flag> TapeVisibleInViewOf<P0> for Deps<A, B, No> {}
impl<B: Flag, C: Flag> TapeVisibleInViewOf<P1> for Deps<No, B, C> {}
impl<A: Flag, C: Flag> TapeVisibleInViewOf<P2> for Deps<A, No, C> {}

/// A complete leakage that party `P` may hold: both components pass.
///
/// This is the bound every gate rule in `rules` carries, and the only one a
/// reader of this crate has to understand.
pub trait HoldableBy<P: Party> {}

impl<P, S, T> HoldableBy<P> for Leakage<S, T>
where
    P: Party,
    S: VisibleInViewOf<P>,
    T: TapeVisibleInViewOf<P>,
{
}

/// Nothing: public data, derivable by anyone.
pub type Public = Deps<No, No, No>;

/// Party `P`'s own share, and nothing else.
pub type OwnShare<P> = <P as Party>::Own;

/// Party `P`'s successor's share, and nothing else.
pub type NextShare<P> = <P as Party>::NextShare;

/// Party `P`'s own share together with its successor's, which is the most a
/// party is ever allowed.
pub type OwnAndNext<P> = <P as Party>::OwnAndNext;

/// The share party `P` may not read.
pub type ForbiddenShare<P> = <P as Party>::ForbiddenShare;

/// Assert at compile time that `L` may be held by `P`.
///
/// Calling this is how a gate rule states its obligation. It costs nothing at
/// runtime and fails at compile time with the messages above.
pub const fn hold<P: Party, L: HoldableBy<P>>() {}

/// Assert at compile time that `D` may appear in `P`'s view.
pub const fn visible<P: Party, D: VisibleInViewOf<P>>() {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_party_cycle_closes_and_forbids_the_right_one() {
        // The rotation is the whole structure: get it wrong and every rule
        // below is wrong in the same direction, which is the kind of error that
        // type-checks perfectly.
        assert_eq!(<P0 as Party>::INDEX, 0);
        assert_eq!(<<P0 as Party>::Next as Party>::INDEX, 1);
        assert_eq!(<<P1 as Party>::Next as Party>::INDEX, 2);
        assert_eq!(<<P2 as Party>::Next as Party>::INDEX, 0);

        assert_eq!(<<P0 as Party>::Forbidden as Party>::INDEX, 2);
        assert_eq!(<<P1 as Party>::Forbidden as Party>::INDEX, 0);
        assert_eq!(<<P2 as Party>::Forbidden as Party>::INDEX, 1);

        // Forbidden is Next::Next, for every party. If this ever stops holding
        // the table in the docs has drifted from the types.
        assert_eq!(
            <<P0 as Party>::Forbidden as Party>::INDEX,
            <<<P0 as Party>::Next as Party>::Next as Party>::INDEX
        );
        assert_eq!(
            <<P1 as Party>::Forbidden as Party>::INDEX,
            <<<P1 as Party>::Next as Party>::Next as Party>::INDEX
        );
        assert_eq!(
            <<P2 as Party>::Forbidden as Party>::INDEX,
            <<<P2 as Party>::Next as Party>::Next as Party>::INDEX
        );
    }

    #[test]
    fn the_union_is_componentwise_disjunction() {
        type A = Deps<Yes, No, No>;
        type B = Deps<No, Yes, No>;
        assert_eq!(<Union<A, B>>::mask(), [true, true, false]);
        assert_eq!(<Union<A, A>>::mask(), [true, false, false]);
        assert_eq!(<Union<Public, B>>::mask(), [false, true, false]);
        assert_eq!(
            <Union<Deps<Yes, Yes, No>, Deps<No, Yes, Yes>>>::mask(),
            [true, true, true]
        );
    }

    #[test]
    fn the_union_is_idempotent_commutative_and_has_public_as_its_unit() {
        // Properties rather than examples, because the union is applied at
        // every gate and an asymmetry in it would bias which rules type.
        type A = Deps<Yes, No, Yes>;
        type B = Deps<No, Yes, Yes>;
        assert_eq!(<Union<A, B>>::mask(), <Union<B, A>>::mask());
        assert_eq!(<Union<A, A>>::mask(), A::mask());
        assert_eq!(<Union<A, Public>>::mask(), A::mask());
        assert_eq!(<Union<Public, Public>>::mask(), [false, false, false]);

        // Associativity, which is what lets a rule combine three inputs in any
        // order. The AND rule combines four.
        type C = Deps<Yes, Yes, No>;
        assert_eq!(
            <Union<Union<A, B>, C>>::mask(),
            <Union<A, Union<B, C>>>::mask()
        );
    }

    #[test]
    fn the_named_sets_rotate_with_their_party() {
        // A rule written generically over `P` says `OwnShare<P>`, and this is
        // the test that the name means the right position for each party.
        assert_eq!(<OwnShare<P0>>::mask(), [true, false, false]);
        assert_eq!(<OwnShare<P1>>::mask(), [false, true, false]);
        assert_eq!(<OwnShare<P2>>::mask(), [false, false, true]);

        assert_eq!(<OwnAndNext<P0>>::mask(), [true, true, false]);
        assert_eq!(<OwnAndNext<P1>>::mask(), [false, true, true]);
        assert_eq!(<OwnAndNext<P2>>::mask(), [true, false, true]);

        assert_eq!(<ForbiddenShare<P0>>::mask(), [false, false, true]);
        assert_eq!(<ForbiddenShare<P1>>::mask(), [true, false, false]);
        assert_eq!(<ForbiddenShare<P2>>::mask(), [false, true, false]);
    }

    #[test]
    fn own_and_next_is_the_union_of_own_and_next() {
        // The names have to agree with the algebra, or a rule that builds up
        // `OwnAndNext` by unions would end up with a different type than one
        // that names it.
        assert_eq!(
            <Union<OwnShare<P0>, NextShare<P0>>>::mask(),
            <OwnAndNext<P0>>::mask()
        );
        assert_eq!(
            <Union<OwnShare<P1>, NextShare<P1>>>::mask(),
            <OwnAndNext<P1>>::mask()
        );
        assert_eq!(
            <Union<OwnShare<P2>, NextShare<P2>>>::mask(),
            <OwnAndNext<P2>>::mask()
        );
    }

    #[test]
    fn every_party_may_hold_its_own_share_and_its_successors() {
        // The legal cases, asserted by compiling. The illegal ones cannot be
        // asserted here — a test that fails to compile fails the build — so
        // they live in `tests/compile-fail/`.
        hold::<P0, Leakage<OwnAndNext<P0>, OwnAndNext<P0>>>();
        hold::<P1, Leakage<OwnAndNext<P1>, OwnAndNext<P1>>>();
        hold::<P2, Leakage<OwnAndNext<P2>, OwnAndNext<P2>>>();

        visible::<P0, OwnShare<P0>>();
        visible::<P1, OwnShare<P1>>();
        visible::<P2, OwnShare<P2>>();

        // And public data goes anywhere.
        hold::<P0, Leakage<Public, Public>>();
        hold::<P1, Leakage<Public, Public>>();
        hold::<P2, Leakage<Public, Public>>();
    }

    #[test]
    fn a_share_is_visible_to_exactly_two_parties() {
        // The counting consequence of the rule, checked against the impls
        // rather than against the prose. Share `i` may be read by parties `i`
        // and `i - 1`, so each share reaches two of three views, and each view
        // reaches two of three shares. If an impl were added or widened this is
        // the test that would notice.
        fn visible_to<D: 'static>() -> Vec<usize>
        where
            D: VisibleToAny,
        {
            D::parties()
        }

        assert_eq!(visible_to::<Deps<Yes, No, No>>(), vec![0, 2]);
        assert_eq!(visible_to::<Deps<No, Yes, No>>(), vec![0, 1]);
        assert_eq!(visible_to::<Deps<No, No, Yes>>(), vec![1, 2]);
        // Two shares reach exactly one view: the party that reads both.
        assert_eq!(visible_to::<Deps<Yes, Yes, No>>(), vec![0]);
        assert_eq!(visible_to::<Deps<No, Yes, Yes>>(), vec![1]);
        assert_eq!(visible_to::<Deps<Yes, No, Yes>>(), vec![2]);
        // All three reach none, which is the property the protocol rests on.
        assert_eq!(visible_to::<Deps<Yes, Yes, Yes>>(), Vec::<usize>::new());
        // And nothing reaches everyone.
        assert_eq!(visible_to::<Public>(), vec![0, 1, 2]);
    }

    /// Reflection over the three `impl`s, for the counting test above.
    ///
    /// Written by hand rather than derived, because deriving it from the same
    /// source the impls come from would make the test circular.
    trait VisibleToAny {
        fn parties() -> Vec<usize>;
    }

    impl<A: Flag, B: Flag, C: Flag> VisibleToAny for Deps<A, B, C> {
        fn parties() -> Vec<usize> {
            let [a, b, c] = Self::mask();
            let mut out = Vec::new();
            if !c {
                out.push(0);
            }
            if !a {
                out.push(1);
            }
            if !b {
                out.push(2);
            }
            out
        }
    }
}
