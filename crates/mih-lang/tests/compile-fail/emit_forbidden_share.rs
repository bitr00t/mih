//! Party 0 emitting a value that depends on party 2's share.
//!
//! The violation this whole phase exists to forbid. A verifier opening views 0
//! and 1 would then hold all three shares of the wire, which reconstructs the
//! witness.

use mih_lang::rules::{emit, share_of, xor};
use mih_lang::P0;

fn main() {
    let mine = share_of::<P0, P0>(true);
    let forbidden = share_of::<P0, mih_lang::P2>(true);
    let combined = xor(mine, forbidden);
    emit(combined);
}
