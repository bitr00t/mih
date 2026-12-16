//! An AND rule written to read the share after next.
//!
//! The realistic version of the mistake: not an obviously wrong expression but
//! a rule that looks like the real one with one index off. The real rule reads
//! x_i and x_{i+1}; this reads x_{i+2} for one of its cross terms, which is
//! exactly the slip the type system is there to catch.

use mih_lang::rules::{and, emit, share_of, tape_of, xor};
use mih_lang::{P0, P1, P2};

fn main() {
    let x_own = share_of::<P0, P0>(true);
    let x_next = share_of::<P0, P1>(true);
    let y_own = share_of::<P0, P0>(true);
    // One index too far: P2 where P1 belongs.
    let y_next = share_of::<P0, P2>(true);
    let r_own = tape_of::<P0, P0>(true);
    let r_next = tape_of::<P0, P1>(true);

    let own_own = and(x_own, y_own);
    let next_own = and(x_next, y_own);
    let own_next = and(x_own, y_next);
    let cross = xor(next_own, own_next);
    let product = xor(own_own, cross);
    let randomness = xor(r_own, r_next);
    emit(xor(product, randomness));
}
