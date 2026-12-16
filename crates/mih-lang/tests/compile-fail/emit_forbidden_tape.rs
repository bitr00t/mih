//! Party 1 emitting a value that depends on party 0's tape.
//!
//! The same rule, in the other component. Party i reads the tapes of parties i
//! and i+1 only; a value needing R_0 is a value party 1 cannot have produced.

use mih_lang::rules::{emit, tape_of, xor};
use mih_lang::{P0, P1};

fn main() {
    let mine = tape_of::<P1, P1>(true);
    let forbidden = tape_of::<P1, P0>(true);
    emit(xor(mine, forbidden));
}
