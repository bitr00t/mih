//! A value depending on all three shares, emitted by party 2.
//!
//! No party may hold this, whichever one tries. It is the reconstructed wire
//! value, and the whole construction rests on nobody having it.

use mih_lang::rules::{emit, share_of, xor};
use mih_lang::{P0, P1, P2};

fn main() {
    let a = share_of::<P2, P0>(true);
    let b = share_of::<P2, P1>(true);
    let c = share_of::<P2, P2>(true);
    emit(xor(xor(a, b), c));
}
