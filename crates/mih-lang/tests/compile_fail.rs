//! The suite of decompositions and configurations that must not compile.
//!
//! Seven files in `tests/compile-fail/`, each a deliberately leaky or
//! underparameterised program paired with a `.stderr` file holding the error
//! it must produce. The pairing is the point: it is not enough that these fail,
//! they have to fail *for the stated reason*, with a message that names the
//! violated property rather than a missing trait impl.
//!
//! That is why `mih_lang::leak`'s traits carry
//! `#[diagnostic::on_unimplemented]`. The text in the `.stderr` files is mostly
//! this crate's own, which is what makes these assertions about the type system
//! rather than about rustc's rendering of trait errors.
//!
//! # What is not in here, and why
//!
//! The program brand is the third thing this crate enforces — a wire belongs to
//! the program that made it — and it has no case in this suite. It is enforced
//! by an invariant lifetime, so a violation is a borrow-check error, `E0521`,
//! whose text belongs entirely to rustc. There is no `on_unimplemented` hook on
//! a lifetime.
//!
//! The case was here and was removed after it failed on a second machine
//! straight away. One toolchain renders the note as
//!
//! ```text
//! - `p` is a reference that is only valid in the closure body
//! ```
//!
//! and another as
//!
//! ```text
//! - `p` is only valid in the closure body
//! ```
//!
//! Same error, same line, same reason; different wording. Snapshotting that is
//! betting on rustc's prose, and a project that sits idle for months will lose
//! the bet without learning anything. The brand is still enforced and still
//! tested — positively, in `mih_lang::wire` — and `mih_lang::limits` says
//! plainly that its violation is not covered here.
//!
//! `mismatched_widths.rs` is kept despite also being a rustc error, because the
//! content of an `E0308` is the type names, and those are this crate's:
//! `expected Bits<'_, 32>, found Bits<'_, 64>`. The frame around it could still
//! drift.
//!
//! # When one of these fails after a toolchain upgrade
//!
//! Regenerate with
//!
//! ```sh
//! TRYBUILD=overwrite cargo test -p mih-lang --test compile_fail
//! ```
//!
//! and read the diff before committing it. A regenerated `.stderr` whose
//! *message* changed is a type system that changed, and that is not a
//! regeneration, it is a finding. A diff confined to rustc's framing is a
//! regeneration.

#[test]
fn leaky_and_underparameterised_programs_do_not_compile() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/compile-fail/*.rs");
}
