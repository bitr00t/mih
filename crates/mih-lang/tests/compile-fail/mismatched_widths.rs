//! XOR of a 32-bit bundle with a 64-bit one.
//!
//! In the hand-written circuits the width of a bundle lived in the author's
//! head and in assertions. Here it is in the type, so a mismatch is a type
//! error rather than a panic or, worse, a silent truncation.

use mih_lang::wire::{program, Bits};

fn main() {
    program(|p| {
        let a: Bits<32> = p.input_bits();
        let b: Bits<64> = p.input_bits();
        let c = p.xor_bits(a, b);
        p.output_bits(c);
    });
}
