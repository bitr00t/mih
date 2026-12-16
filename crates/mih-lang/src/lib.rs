//! A typed frontend for decompositions.
//!
//! The phase that makes this project an argument rather than a
//! reimplementation. Phases 0 to 4 built a working signature scheme whose
//! safety rests on arguments written in doc comments and checked by a human
//! reading them. This crate turns two of those arguments into typing rules, so
//! that code violating them does not compile.
//!
//! The two:
//!
//! - **No party sees more than two shares of a wire**, and specifically not the
//!   third. Phase 1's decomposition module argues this in prose. `leak` makes
//!   it three `impl` blocks.
//! - **A parameter set reaches its security level.** Phase 3 computes this at
//!   runtime and Phase 4's `SignatureParams::new` asserts it. `budget` makes it
//!   a compile-time obligation, so an underparameterised configuration is a
//!   build error rather than a panic.
//!
//! # Two layers, and they are not the same
//!
//! The roadmap asks for a DSL "for expressing a function once, from which the
//! decomposition is derived". That is two things and they are typed
//! differently.
//!
//! The function is wires: `xor`, `and`, `not`, constants. It carries no
//! leakage, because a circuit is public. `wire` is that layer and its types are
//! about shape, not secrecy.
//!
//! The decomposition is party-local code over shares and tapes, derived from
//! the function. That is where leakage lives, and `rules` is where the derived
//! code has to satisfy `leak`'s obligations. So the compile-fail suite is
//! mostly about rules rather than about user programs: a user writing a
//! circuit cannot express a leak, which is the point of deriving the
//! decomposition rather than hand-writing it.
//!
//! # What this does not prove
//!
//! A well-typed decomposition is not a secure one, and the gap is not small.
//! `limits` states it precisely, and that statement is part of the deliverable
//! rather than a caveat attached to it.
//!
//! Phase 5 builds in modules, each one commit:
//!
//! 1. `leak` - party markers, dependency sets, the visibility rule.
//! 2. `budget` - the soundness budget, as a compile-time obligation.
//! 3. `wire` - typed wires over the circuit builder.
//! 4. `rules` - the gate rules, carrying their leakage obligations.
//! 5. `derive` - the circuit walk that applies the rules, producing views.
//!    Planned as `lower`, renamed once it was clear that `wire` already
//!    produces a `Circuit` and what was left to build was the decomposition.
//! 6. `programs` - SHA-256 and LowMC through the frontend.
//! 7. `identity` - byte-identity against the hand-written path.
//! 8. `tests/compile-fail/` - the suite of rules that must not compile.
//! 9. `limits` - what the type system proves and what it does not.

pub mod budget;
pub mod derive;
pub mod identity;
pub mod leak;
pub mod limits;
pub mod programs;
pub mod rules;
pub mod wire;

pub use budget::{require, Budget, Config, Proves};
pub use leak::{
    hold, visible, Deps, Flag, ForbiddenShare, HoldableBy, Leakage, NextShare, No, OwnAndNext,
    OwnShare, Party, Public, Union, UnionWith, VisibleInViewOf, Yes, P0, P1, P2,
};
pub use rules::{and_gate_at, and_gate_p0, and_gate_p1, and_gate_p2, emit, Local, Pair};
pub use wire::{program, Bits, Program, Wire};
