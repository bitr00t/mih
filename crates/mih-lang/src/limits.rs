//! What the type system proves, and what it does not.
//!
//! The roadmap asks for this and says why: "Being precise about the gap between
//! 'well-typed' and 'secure' is part of the deliverable." A type system that is
//! oversold is worse than none, because it moves attention away from the thing
//! that is actually load-bearing.
//!
//! So this module is prose with a few demonstrations attached. The
//! demonstrations matter: several of the gaps below are not arguments, they are
//! programs that type-check and should not be trusted, and a reader can run
//! them.
//!
//! # What it proves
//!
//! **1. A value that depends on the forbidden share does not reach a view
//! through `emit`.** Three `impl` blocks in [`crate::leak`], one per party, and
//! no blanket impl or escape hatch among them. This is Phase 1's prose argument
//! — "no party ever sees more than two shares of any wire" — made mechanical.
//!
//! **2. A declared parameter set reaches the security level it claims.**
//! [`crate::budget::require_soundness`] evaluates the KKW bound during type
//! checking. Phase 4 asserted this at runtime, which on a server means after
//! deployment.
//!
//! **3. A wire belongs to the program that made it, and a bundle knows its
//! width.** Mixing programs would produce a circuit referencing another
//! circuit's indices; mixing widths would truncate silently.
//!
//! The first two correspond to files in `tests/compile-fail/`, which is how
//! those claims are checked rather than asserted. The third does not, and that
//! is gap 7 below.
//!
//! # What it does not prove
//!
//! **1. That `emit` is the only exit.** [`crate::rules::Local::peek`] returns
//! the bit with no obligation at all, and it exists because the prover needs
//! it: a prover computes all three parties' values and has to read them back.
//! So the guarantee is "values that pass through `emit` are permissible", not
//! "nothing leaks". A decomposition that computed the forbidden share and
//! `peek`ed it into a view by hand would type-check perfectly.
//!
//! This is the largest gap and the honest summary of the whole module: the
//! type system constrains one door and the building has windows.
//!
//! **2. That randomness is random.** The type records which *party's* tape a
//! value came from. It says nothing about the distribution. A rule that
//! replaced the tape with a constant would type, and the resulting
//! decomposition would be correct arithmetically and reveal the witness
//! immediately. The uniformity of the sharing and the tapes is the hand-written
//! part and stays that way.
//!
//! **3. That the right things are emitted.** The rule constrains what a view
//! *may* contain. Nothing says a view must contain the AND outputs, or all of
//! them, or in order. A decomposition that emitted nothing would type-check and
//! produce proofs that fail to verify — a failure that is at least loud, which
//! is why this gap is less alarming than the first.
//!
//! **4. Simulation.** The typing rule is a necessary condition extracted from
//! the simulation argument, not the argument. "Party i reads only shares i and
//! i+1" is what makes the two-out-of-three views simulatable; it is not
//! sufficient for it, and the step from one to the other is the part Phase 1
//! tested with a simulator and did not prove. Well-typed does not mean
//! zero-knowledge.
//!
//! **5. Soundness.** Nothing here speaks to whether a cheating prover is
//! caught. The budget checks the published bound's arithmetic against Phase 3's
//! implementation of it; agreeing with another implementation is not the same
//! as the bound being right, and neither is reproducing the paper's parameter
//! sets.
//!
//! **6. Anything about the implementation.** Phase 4's constant-time review
//! stands unchanged: no secret is wiped, branch-freedom holds in the source and
//! not demonstrably in the binary. A well-typed decomposition compiled into a
//! binary that leaks through timing is well-typed and leaking.
//!
//! **7. That the brand's violation is caught with a message anyone can rely
//! on.** The brand is an invariant lifetime, so a violation is a borrow-check
//! error whose text is rustc's, and rustc words it differently between
//! toolchains. The check itself is sound — the wire does not cross — but the
//! claim cannot be snapshotted, so unlike the other two it has no case in
//! `tests/compile-fail/`. It is tested positively in [`crate::wire`] instead.
//!
//! This is a limit of the approach rather than of the brand: anything enforced
//! through the borrow checker is enforced in rustc's words, and only what goes
//! through a trait bound or a const panic can be phrased by this crate.
//!
//! **8. That the escape hatches are unused.** [`crate::wire::Program::raw`]
//! reaches the untyped builder and is outside both the brand and the width
//! checking. It is there because a frontend with no way out is a frontend
//! people avoid by not using it, and because the hand-written circuits were
//! never going to be ported in one step.
//!
//! # The honest summary
//!
//! The type system turns two reviewed arguments into mechanical checks and
//! removes two classes of mistake — a rule that reads one index too far, and a
//! parameter set that does not reach its level. Both are mistakes that happened
//! in this project: Phase 3's parameter search was wrong about `tau` for a
//! while, and the first draft of [`crate::programs`] read one share too far in
//! a way that only the compiler noticed.
//!
//! It does not make the construction secure, it does not replace the
//! hand-written checks, and it constrains one door out of several. What it is
//! worth is that the two arguments it mechanises no longer depend on someone
//! re-reading a doc comment and agreeing with it.

#[cfg(test)]
mod tests {
    use crate::leak::{Leakage, Public, P0, P1, P2};
    use crate::rules::{and, emit, share_of, tape_of, xor, ShareOf};
    use crate::wire::program;

    #[test]
    fn gap_one_peek_bypasses_the_obligation_entirely() {
        // The largest gap, as a program that runs. Party 0 builds a value out
        // of party 2's share — which `emit` would reject — and reads it back
        // with `peek`, which asks nothing.
        //
        // This is not a bug to be fixed by removing `peek`. The prover computes
        // all three parties and has to read its own results; `derive` calls
        // nothing else. The point is that the guarantee is about one door.
        let forbidden = share_of::<P0, P2>(true);
        let mine = share_of::<P0, P0>(true);
        let combined = xor(mine, forbidden);

        // No obligation, no error, and the bit is right there.
        assert!(!combined.peek());

        // The same value through `emit` does not compile, which is
        // `tests/compile-fail/emit_forbidden_share.rs`.
    }

    #[test]
    fn gap_two_a_constant_tape_types_perfectly() {
        // The type records which party's tape a value came from. It cannot
        // record that the tape was random, and a decomposition whose "tape" is
        // a fixed bit is arithmetically correct and reveals the witness: the
        // AND rule's randomness is the only thing masking the product terms.
        //
        // Both of these emit. The second one should not be trusted and the type
        // system has no opinion about it.
        let product = and(share_of::<P1, P1>(true), share_of::<P1, P2>(true));

        let masked = xor(product, tape_of::<P1, P1>(true));
        let unmasked = xor(product, tape_of::<P1, P1>(false));

        // Both emit, and the only difference between them is the value of a bit
        // the type system cannot see. With a real tape the emitted bit is
        // uniform; with a constant one it is the product itself, which is the
        // thing the protocol exists to hide.
        assert!(!emit(masked), "true ^ true");
        assert!(emit(unmasked), "true ^ false, and that is the product");

        // The leakage of the two is identical, so there is nothing for a rule
        // to distinguish them by. Annotating one with the other's type compiles.
        let _: crate::rules::Local<P1, Leakage<_, ShareOf<P1>>> = masked;
    }

    #[test]
    fn gap_three_emitting_nothing_type_checks() {
        // A decomposition is free to emit nothing at all. Nothing in the type
        // system says a view must carry the AND outputs, so this gap is real —
        // but it fails loudly, at the verifier, rather than silently.
        let value = share_of::<P2, P2>(true);
        let _ = value; // never emitted, and that is fine here
    }

    #[test]
    fn gap_eight_the_escape_hatch_leaves_the_typed_layer() {
        // `raw` hands back the untyped builder. Anything built through it has
        // no brand and no width, which is the cost of having a way out.
        let circuit = program(|p| {
            let a = p.input();
            let raw = p.raw();
            let b = raw.input();
            let c = raw.and(a.id(), b);
            raw.output(c);
        });
        assert_eq!(circuit.and_gates(), 1);
        assert_eq!(circuit.arity(), 2);
    }

    #[test]
    fn what_it_does_prove_still_holds() {
        // The gaps above are not a retraction. The three claims stand and each
        // has its compile-fail case; these are the positive halves.
        assert!(emit(xor(
            share_of::<P0, P0>(true),
            share_of::<P0, P1>(false)
        )));
        assert!(emit(crate::rules::public::<P1>(true)));

        // And the budget's obligation, at item position, in this very file.
        crate::require_soundness!(8, 187, 49, 128);

        let _: Leakage<Public, Public> = Leakage::new();
    }
}
