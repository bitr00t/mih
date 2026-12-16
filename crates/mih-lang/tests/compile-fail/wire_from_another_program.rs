//! A wire from one program used in another's gate.
//!
//! Builds a circuit whose gates reference indices belonging to a different
//! circuit. Without the brand this compiles, builds, evaluates, and computes
//! something nobody asked for — the kind of bug that surfaces as a failing
//! proof three phases later.

use mih_lang::wire::program;

fn main() {
    let mut escaped = None;
    program(|p| {
        escaped = Some(p.input());
    });
    program(|p| {
        let a = p.input();
        let b = escaped.unwrap();
        let c = p.and(a, b);
        p.output(c);
    });
}
