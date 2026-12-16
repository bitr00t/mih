//! SHA-256 and LowMC, written through the typed frontend.
//!
//! The roadmap's hardest requirement: these must produce a prover whose output
//! is byte-identical to the hand-written one. A proof binds the circuit's shape
//! and its gate order, so the circuits have to come out gate for gate the same
//! — not equivalent, identical. [`crate::identity`] is where that is asserted;
//! this is where the circuits are built.
//!
//! # A transliteration, not a rewrite
//!
//! Every function here is the corresponding one in `mih-sym`, with
//! `&mut CircuitBuilder` replaced by `&mut Program` and `WireId` by
//! [`Wire`]. The operations are issued in the same order, so the identity is
//! structural rather than coincidental. Where a helper could have been shortened
//! or an addition reassociated, it was not: this frontend is not an optimiser
//! and `wire` explains why at length.
//!
//! # The bug this port found before the test did
//!
//! [`Bits::rotate_right`] indexes least-significant-bit first. SHA-256's words
//! are most-significant-bit first — index 31 is the low bit, which is how the
//! hand-written `rotr` reads. Using the generic helper would have produced a
//! circuit that builds, evaluates, and computes a rotation in the wrong
//! direction.
//!
//! So the word helpers below are their own, with the indexing spelled out. The
//! generic ones stay as they are, because LSB-first is the right default for a
//! bundle and the fix is not to change it but to notice when a program does not
//! use that convention. Noticing is what a comment at the top of a word type is
//! for, and what the identity test is for when the comment is not read.
//!
//! [`Bits::rotate_right`]: crate::wire::Bits::rotate_right

use mih_circuit::Circuit;
use mih_sym::lowmc::LowMcInstance;
use mih_sym::sha256::{BLOCK_BITS, IV, K};

use crate::wire::{program, Program, Wire};

/// A 32-bit word, most significant bit first.
///
/// Index 0 is the high bit and index 31 the low one, matching the hand-written
/// `Word` in `mih-sym` and the way the standard is written. This is the
/// opposite of [`crate::wire::Bits`]'s convention, which is why these have
/// their own helpers.
pub type Word<'p> = [Wire<'p>; 32];

/// Rotate right by `n`. Index arithmetic; no gates.
fn rotr<'p>(a: &Word<'p>, n: usize) -> Word<'p> {
    let mut out = *a;
    for i in 0..32 {
        out[i] = a[(i + 32 - n) % 32];
    }
    out
}

/// Shift right by `n`, feeding in zero.
fn shr<'p>(p: &mut Program<'p>, a: &Word<'p>, n: usize) -> Word<'p> {
    let zero = p.constant(false);
    let mut out = [zero; 32];
    for i in n..32 {
        out[i] = a[i - n];
    }
    out
}

fn xor_word<'p>(p: &mut Program<'p>, a: &Word<'p>, b: &Word<'p>) -> Word<'p> {
    let mut out = *a;
    for i in 0..32 {
        out[i] = p.xor(a[i], b[i]);
    }
    out
}

/// A constant word, high bit first.
fn const_word<'p>(p: &mut Program<'p>, value: u32) -> Word<'p> {
    let zero = p.constant(false);
    let mut out = [zero; 32];
    for i in 0..32 {
        out[i] = p.constant(value >> (31 - i) & 1 == 1);
    }
    out
}

/// Ripple-carry addition modulo 2^32: 31 AND gates.
///
/// The carry out of the most significant bit is discarded, which is the modular
/// reduction. Index 31 is the least significant bit.
fn add_word<'p>(p: &mut Program<'p>, a: &Word<'p>, b: &Word<'p>) -> Word<'p> {
    let mut out = *a;
    out[31] = p.xor(a[31], b[31]);
    let mut carry = p.and(a[31], b[31]);
    for i in (0..31).rev() {
        let partial = p.xor(a[i], b[i]);
        out[i] = p.xor(partial, carry);
        if i > 0 {
            carry = majority(p, a[i], b[i], carry);
        }
    }
    out
}

fn add_words<'p>(p: &mut Program<'p>, terms: &[Word<'p>]) -> Word<'p> {
    let mut acc = terms[0];
    for term in &terms[1..] {
        acc = add_word(p, &acc, term);
    }
    acc
}

/// `maj(a, b, c) = ((a XOR c) AND (b XOR c)) XOR c`, one AND gate.
///
/// Reimplemented rather than called through [`Program::raw`], because the point
/// of this module is to go through the typed layer. The expression has to be
/// the builder's own, character for character, and the first draft of it was
/// not: it pivoted on `b` instead of `c`, which is the same function and a
/// different circuit.
///
/// That is the lesson of this module in one line. Byte-identity is not
/// preserved by algebraic equivalence. `((a^b) & (c^b)) ^ b` computes majority
/// correctly and produces different gates in different positions, and every
/// proof the project has ever produced depends on which one was used.
fn majority<'p>(p: &mut Program<'p>, a: Wire<'p>, b: Wire<'p>, c: Wire<'p>) -> Wire<'p> {
    let ac = p.xor(a, c);
    let bc = p.xor(b, c);
    let and = p.and(ac, bc);
    p.xor(and, c)
}

/// `ch(x, y, z) = ((y XOR z) AND x) XOR z`, one AND gate.
///
/// Note the AND's operand order: `and(yz, x)` and not `and(x, yz)`. The gate
/// records its operands in the order given, so the two are different gates. The
/// first draft had them the other way round and the identity test caught it
/// along with the majority pivot.
fn choose<'p>(p: &mut Program<'p>, x: Wire<'p>, y: Wire<'p>, z: Wire<'p>) -> Wire<'p> {
    let yz = p.xor(y, z);
    let and = p.and(yz, x);
    p.xor(and, z)
}

fn ch<'p>(p: &mut Program<'p>, x: &Word<'p>, y: &Word<'p>, z: &Word<'p>) -> Word<'p> {
    let mut out = *x;
    for i in 0..32 {
        out[i] = choose(p, x[i], y[i], z[i]);
    }
    out
}

fn maj<'p>(p: &mut Program<'p>, x: &Word<'p>, y: &Word<'p>, z: &Word<'p>) -> Word<'p> {
    let mut out = *x;
    for i in 0..32 {
        out[i] = majority(p, x[i], y[i], z[i]);
    }
    out
}

fn big_sigma0<'p>(p: &mut Program<'p>, x: &Word<'p>) -> Word<'p> {
    let a = rotr(x, 2);
    let b = rotr(x, 13);
    let c = rotr(x, 22);
    let ab = xor_word(p, &a, &b);
    xor_word(p, &ab, &c)
}

fn big_sigma1<'p>(p: &mut Program<'p>, x: &Word<'p>) -> Word<'p> {
    let a = rotr(x, 6);
    let b = rotr(x, 11);
    let c = rotr(x, 25);
    let ab = xor_word(p, &a, &b);
    xor_word(p, &ab, &c)
}

fn small_sigma0<'p>(p: &mut Program<'p>, x: &Word<'p>) -> Word<'p> {
    let a = rotr(x, 7);
    let b = rotr(x, 18);
    let c = shr(p, x, 3);
    let ab = xor_word(p, &a, &b);
    xor_word(p, &ab, &c)
}

fn small_sigma1<'p>(p: &mut Program<'p>, x: &Word<'p>) -> Word<'p> {
    let a = rotr(x, 17);
    let b = rotr(x, 19);
    let c = shr(p, x, 10);
    let ab = xor_word(p, &a, &b);
    xor_word(p, &ab, &c)
}

/// Compress one block against a starting state.
pub fn compress<'p>(
    p: &mut Program<'p>,
    state: &[Word<'p>; 8],
    block: &[Wire<'p>],
) -> [Word<'p>; 8] {
    assert_eq!(block.len(), BLOCK_BITS);

    let mut w: Vec<Word<'p>> = Vec::with_capacity(64);
    for t in 0..16 {
        let mut word = state[0];
        word.copy_from_slice(&block[t * 32..(t + 1) * 32]);
        w.push(word);
    }
    for t in 16..64 {
        let s1 = small_sigma1(p, &w[t - 2]);
        let s0 = small_sigma0(p, &w[t - 15]);
        let next = add_words(p, &[s1, w[t - 7], s0, w[t - 16]]);
        w.push(next);
    }

    let mut v = *state;
    for t in 0..64 {
        let k = const_word(p, K[t]);
        let s1 = big_sigma1(p, &v[4]);
        let choice = ch(p, &v[4], &v[5], &v[6]);
        let t1 = add_words(p, &[v[7], s1, choice, k, w[t]]);
        let s0 = big_sigma0(p, &v[0]);
        let majority_word = maj(p, &v[0], &v[1], &v[2]);
        let t2 = add_word(p, &s0, &majority_word);

        v[7] = v[6];
        v[6] = v[5];
        v[5] = v[4];
        v[4] = add_word(p, &v[3], &t1);
        v[3] = v[2];
        v[2] = v[1];
        v[1] = v[0];
        v[0] = add_word(p, &t1, &t2);
    }

    let mut out = v;
    for i in 0..8 {
        out[i] = add_word(p, &state[i], &v[i]);
    }
    out
}

/// The SHA-256 single-block circuit, built through the typed frontend.
pub fn sha256_block_circuit() -> Circuit {
    program(|p| {
        let block: Vec<Wire> = (0..BLOCK_BITS).map(|_| p.input()).collect();
        let first = const_word(p, IV[0]);
        let mut state = [first; 8];
        for (i, slot) in state.iter_mut().enumerate() {
            *slot = const_word(p, IV[i]);
        }
        let out = compress(p, &state, &block);
        for word in &out {
            for wire in word {
                p.output(*wire);
            }
        }
    })
}

/// The LowMC one-way function circuit, built through the typed frontend.
///
/// Key in, ciphertext out, for the instance's fixed public plaintext.
pub fn lowmc_owf_circuit(instance: &LowMcInstance, plaintext: &[bool]) -> Circuit {
    let params = instance.params();
    assert_eq!(plaintext.len(), params.n, "plaintext width mismatch");

    program(|p| {
        let key: Vec<Wire> = (0..params.k).map(|_| p.input()).collect();
        let pt: Vec<Wire> = plaintext.iter().map(|&bit| p.constant(bit)).collect();

        // Whitening key, then the plaintext.
        let mut state = apply_key_matrix(p, instance, 0, &key);
        for i in 0..params.n {
            state[i] = p.xor(pt[i], state[i]);
        }

        for round in 0..params.r {
            // Non-linear layer: three AND gates per S-box.
            for s in 0..params.m {
                let (a, b, c) = (state[3 * s], state[3 * s + 1], state[3 * s + 2]);
                let bc = p.and(b, c);
                let ac = p.and(a, c);
                let ab = p.and(a, b);
                let ab_xor = p.xor(a, b);
                let abc_xor = p.xor(ab_xor, c);
                state[3 * s] = p.xor(a, bc);
                state[3 * s + 1] = p.xor(ab_xor, ac);
                state[3 * s + 2] = p.xor(abc_xor, ab);
            }

            // Linear layer: an XOR tree per output bit, over the row support.
            let layer = instance.linear_layer(round);
            let mut next = Vec::with_capacity(params.n);
            for row in 0..params.n {
                let support: Vec<Wire> = layer
                    .row_support(row)
                    .into_iter()
                    .map(|col| state[col])
                    .collect();
                next.push(xor_many(p, &support));
            }
            state = next;

            // Round constant and round key, both linear, and in this order.
            //
            // The order matters and the first draft had it the other way: the
            // constant first, as a constant wire XOR-ed in. That is
            // algebraically the same circuit and a different gate list, because
            // the builder folds `xor(x, true)` into `not(x)` — so one order
            // emits `Not` then `Xor` and the other `Xor` then `Not`. The
            // identity test found it at gate 3,455 of 8,243.
            //
            // The hand-written version does not make a constant wire at all: a
            // set constant bit becomes a `not` directly, which is one gate
            // rather than two before folding.
            let constant = instance.round_constant(round);
            let round_key = apply_key_matrix(p, instance, round + 1, &key);
            for i in 0..params.n {
                let with_key = p.xor(state[i], round_key[i]);
                state[i] = if constant[i] {
                    p.not(with_key)
                } else {
                    with_key
                };
            }
        }

        for wire in &state {
            p.output(*wire);
        }
    })
}

fn apply_key_matrix<'p>(
    p: &mut Program<'p>,
    instance: &LowMcInstance,
    index: usize,
    key: &[Wire<'p>],
) -> Vec<Wire<'p>> {
    let matrix = instance.key_matrix(index);
    (0..instance.params().n)
        .map(|row| {
            let support: Vec<Wire<'p>> = matrix
                .row_support(row)
                .into_iter()
                .map(|col| key[col])
                .collect();
            xor_many(p, &support)
        })
        .collect()
}

/// XOR of an arbitrary number of wires; the empty fold is the zero constant.
///
/// The builder's own `xor_many` folds from a zero constant, and the fold order
/// is what decides the gate order, so this mirrors it exactly.
fn xor_many<'p>(p: &mut Program<'p>, wires: &[Wire<'p>]) -> Wire<'p> {
    let mut acc = p.constant(false);
    for &wire in wires {
        acc = p.xor(acc, wire);
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_sym::lowmc::{LowMcParams, PICNIC_L1};
    use sha2::{Digest, Sha256};

    /// A LowMC small enough to build quickly, for the tests that do not need
    /// the real one.
    const SMALL: LowMcParams = LowMcParams {
        n: 48,
        k: 48,
        m: 10,
        r: 3,
    };

    /// Compare two gate lists and report the first position they differ at.
    ///
    /// `assert_eq!` on the lists themselves prints both in full, which for
    /// LowMC is twelve megabytes of `Xor(n, m)` and tells a reader nothing. The
    /// position is the whole diagnostic: a difference at gate 3,455 of 8,243
    /// says the structure is right and one step inside a round is not.
    fn assert_same_gates(typed: &Circuit, hand: &Circuit, what: &str) {
        assert_eq!(
            typed.gates().len(),
            hand.gates().len(),
            "{what}: gate counts differ"
        );
        for (i, (a, b)) in typed.gates().iter().zip(hand.gates()).enumerate() {
            assert_eq!(
                a,
                b,
                "{what}: first difference at gate {i} of {}",
                hand.gates().len()
            );
        }
        assert_eq!(typed.outputs(), hand.outputs(), "{what}: outputs differ");
        assert_eq!(typed.arity(), hand.arity(), "{what}: arity differs");
        assert_eq!(
            typed.and_gates(),
            hand.and_gates(),
            "{what}: AND counts differ"
        );
    }

    #[test]
    fn the_typed_sha256_circuit_is_the_hand_written_one_gate_for_gate() {
        // The roadmap's requirement, at the level it is stated: not equivalent,
        // identical. A proof binds the gate order, so anything weaker than this
        // would change every proof the project has produced.
        let typed = sha256_block_circuit();
        let hand = mih_sym::sha256::sha256_block_circuit();

        assert_same_gates(&typed, &hand, "SHA-256");
    }

    #[test]
    fn the_typed_sha256_circuit_computes_sha256() {
        // Identity to the hand-written circuit would be worth nothing if both
        // were wrong, so this checks against the reference oracle the way Phase
        // 0 does.
        let circuit = sha256_block_circuit();
        for message in [&b""[..], &b"abc"[..], &b"the quick brown fox"[..]] {
            let block = mih_sym::sha256::pad_message(message);
            let through = circuit.evaluate(&block).expect("a padded block");
            let digest = mih_sym::sha256::bits_to_bytes(&through);
            let expected = Sha256::digest(message);
            assert_eq!(digest, expected.to_vec(), "message {message:?}");
        }
    }

    #[test]
    fn the_typed_lowmc_circuit_is_the_hand_written_one_gate_for_gate() {
        let instance = LowMcInstance::generate(SMALL, [0x31; 32]);
        let plaintext: Vec<bool> = (0..SMALL.n).map(|i| i % 3 == 0).collect();

        let typed = lowmc_owf_circuit(&instance, &plaintext);
        let hand = instance.owf_circuit(&plaintext);

        assert_same_gates(&typed, &hand, "LowMC 48/48/10/3");
    }

    #[test]
    fn the_typed_lowmc_circuit_is_the_hand_written_one_at_the_real_parameters() {
        // The small instance exercises the structure; this exercises the one the
        // signature scheme actually signs with, where a discrepancy would move
        // every known-answer vector in `mih-sig`.
        let instance = LowMcInstance::generate(PICNIC_L1, [0x11; 32]);
        let plaintext: Vec<bool> = (0..PICNIC_L1.n)
            .map(|i| i % 7 == 0 || i % 11 == 3)
            .collect();

        let typed = lowmc_owf_circuit(&instance, &plaintext);
        let hand = instance.owf_circuit(&plaintext);

        assert_same_gates(&typed, &hand, "LowMC at PICNIC_L1");
    }

    #[test]
    fn the_typed_lowmc_circuit_computes_the_cipher() {
        let instance = LowMcInstance::generate(SMALL, [0x42; 32]);
        let plaintext: Vec<bool> = (0..SMALL.n).map(|i| i % 5 == 1).collect();
        let circuit = lowmc_owf_circuit(&instance, &plaintext);

        for seed in 0..4u8 {
            let key: Vec<bool> = (0..SMALL.k).map(|i| (i + seed as usize) % 3 == 0).collect();
            assert_eq!(
                circuit.evaluate(&key).expect("the key fits"),
                instance.encrypt(&plaintext, &key),
                "seed {seed}"
            );
        }
    }

    #[test]
    fn the_generic_bundle_rotation_is_not_the_one_sha256_wants() {
        // The bug this port found. `Bits::rotate_right` indexes
        // least-significant-bit first; SHA-256's words are the other way round.
        // Using the generic helper here would have built a circuit that
        // compiles, evaluates, and rotates the wrong way.
        //
        // The test is here rather than in `wire` because it is a statement
        // about the two conventions disagreeing, not about either being wrong.
        let circuit = program(|p| {
            let word: Word = core::array::from_fn(|_| p.input());
            let rotated = rotr(&word, 1);
            for wire in &rotated {
                p.output(*wire);
            }

            let bundle = crate::wire::Bits::<32>::from_wires(word);
            let other = bundle.rotate_right(1);
            for wire in other.wires() {
                p.output(*wire);
            }
        });

        // One input set to the high bit alone, which the two conventions move in
        // opposite directions.
        let mut input = vec![false; 32];
        input[0] = true;
        let out = circuit.evaluate(&input).expect("32 inputs");

        // MSB-first rotr by 1: the high bit lands at index 1.
        assert!(out[1], "word rotation should move index 0 to index 1");
        // LSB-first rotate by 1: the bit at index 0 came from index 1, so the
        // set bit lands at index 31.
        assert!(out[32 + 31], "bundle rotation moves it the other way");
        assert!(!out[32 + 1], "and not where the word convention puts it");
    }
}
