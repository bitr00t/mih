//! The suite of decompositions and configurations that must not compile.
//!
//! Each file in `tests/compile-fail/` is a deliberately leaky or
//! underparameterised program, paired with a `.stderr` file holding the error
//! it must produce. The pairing is the point: it is not enough that these fail,
//! they have to fail *for the stated reason*, with a message that names the
//! violated property rather than a missing trait impl.
//!
//! That is why `mih_lang::leak`'s traits carry
//! `#[diagnostic::on_unimplemented]`. The text in the `.stderr` files is mostly
//! this crate's own, which is what makes these assertions about the type system
//! rather than about rustc's rendering of trait errors.
//!
//! # When one of these fails after a toolchain upgrade
//!
//! Some of the surrounding text is still rustc's — the `help` lines, the span
//! rendering — and that does change between versions. If a case fails with the
//! right message in a different frame, regenerate with
//!
//! ```sh
//! TRYBUILD=overwrite cargo test -p mih-lang --test compile_fail
//! ```
//!
//! and read the diff before committing it. A regenerated `.stderr` whose
//! *message* changed is a type system that changed, and that is not a
//! regeneration, it is a finding.

#[test]
fn leaky_and_underparameterised_programs_do_not_compile() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/compile-fail/*.rs");
}
