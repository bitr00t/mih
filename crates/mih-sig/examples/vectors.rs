//! Regenerate the known-answer vectors in `src/kat.rs`.
//!
//! Run this when a vector fails *and the change was deliberate*, then paste the
//! output over the `L1` constant and say in the commit message what moved. A
//! vector that is regenerated without that explanation has stopped being a
//! test.
//!
//!     cargo run --release -p mih-sig --example vectors
//!
//! Takes about five seconds: three signatures at the real L1 parameters, each
//! verified before it is printed.

use mih_sig::sign::Scheme;
use mih_sig::Level;
use sha2::{Digest, Sha256};

fn hex(bytes: &[u8]) -> String {
    use core::fmt::Write;
    bytes.iter().fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

fn main() {
    let scheme = Scheme::new(Level::L1);
    let k = scheme.params().kkw();
    println!(
        "/// Generated at `N = {}, M = {}, tau = {}`.",
        k.parties(),
        k.instances(),
        k.online()
    );
    for (seed, message, literal) in [
        (0x01u8, &b""[..], "b\"\""),
        (0x02, &b"mih phase 4"[..], "b\"mih phase 4\""),
        (0x03, &[0xffu8; 100][..], "&[0xff; 100]"),
    ] {
        let pair = scheme.keypair_from_seed([seed; 32]);
        let signature = scheme
            .sign_deterministically(&pair.secret, &pair.public, message)
            .expect("signing succeeds");
        scheme
            .verify(&pair.public, message, &signature)
            .expect("its own message");
        let bytes = signature.to_bytes();
        let b = signature.proof().size_breakdown();
        println!("    Vector {{");
        println!("        key_seed: {seed:#04x},");
        println!("        message: {literal},");
        println!("        public_key: \"{}\",", hex(&pair.public.to_bytes()));
        println!("        salt: \"{}\",", hex(signature.salt().as_bytes()));
        println!("        signature_len: {},", bytes.len());
        println!("        aux_bytes: {},", b.aux);
        println!("        cut_and_choose_bytes: {},", b.cut_and_choose_tree);
        println!(
            "        signature_sha256: \"{}\",",
            hex(&Sha256::digest(&bytes))
        );
        println!("    }},");
    }
}
