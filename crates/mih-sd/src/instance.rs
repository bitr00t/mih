//! The syndrome decoding instance: what is being proved knowledge of.
//!
//! Given a parity-check matrix `H` over GF(256) and a syndrome `y`, know a
//! vector `x` with `H·x = y` and `wt(x) <= w`. The secret is `x`; the public
//! key is `(H, y)`.
//!
//! # The standard form, and why it removes half the problem
//!
//! `H` is taken in standard form `[H' | I]`, which costs nothing, since any
//! full-rank parity-check matrix can be brought there by Gaussian elimination,
//! and the resulting code is the same up to a permutation that is public
//! anyway. Writing `x = (x_A, x_B)` with `x_A` of length `k` and `x_B` of
//! length `m - k`, the constraint `H·x = y` becomes
//!
//! ```text
//! H'·x_A + x_B = y,   so   x_B = y - H'·x_A
//! ```
//!
//! which means `x_B` is *determined* by `x_A`. The prover never has to prove
//! the linear constraint: it holds by construction for any `x_A` whatsoever.
//! What is left to prove is only that the resulting `x` has low weight, and
//! that is the part `encode` turns into a polynomial identity.
//!
//! This is the structural move that makes syndrome decoding a good MPCitH
//! statement. In a circuit the linear part would be thousands of gates that
//! cost nothing to the proof but have to be carried anyway; here it is not
//! carried at all.
//!
//! The standard form also shrinks the public key: only `H'` has to be stored,
//! and it is generated from a seed, so the public key is that seed plus `y`.
//!
//! # The d-split variant
//!
//! The specification's higher security levels constrain the weight to be
//! distributed regularly: `x` splits into `d` blocks each of weight exactly
//! `w/d`. It is a stronger constraint on the witness and therefore a weaker
//! assumption to break, which is why the hardness analysis treats it
//! separately. The Category 1 set uses `d = 1`, which is ordinary syndrome
//! decoding, so the split is carried here as a parameter and exercised in
//! tests rather than being load-bearing at the level this crate targets.
//!
//! # The hardness is inherited and not analysed
//!
//! Whether these parameters are hard is a question about information set
//! decoding, and estimating ISD cost is a research topic rather than something
//! to implement in passing. This crate takes the parameters as given, the way
//! Phase 4 took LowMC's one-wayness as given.
//!
//! It is worth recording what happened to them. The specification picked the
//! Category 1 set targeting 143 bits. A later analysis reported the actual ISD
//! complexity at about 134.6 bits, attributing the gap to multiple solutions
//! existing in the instance and to a loose reduction from standard to d-split
//! decoding, and the parameters were subsequently revised. The set below is
//! the original one, because it is the one the published construction was
//! written against, and the discrepancy is the kind of thing this project
//! records rather than quietly updates past.

use mih_core::Prg;

use crate::field::Gf256;

/// Syndrome decoding parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SdParams {
    /// Code length: the number of entries in the witness.
    pub m: usize,
    /// Dimension: the length of the free part `x_A`.
    pub k: usize,
    /// Weight bound.
    pub w: usize,
    /// Splits the weight is distributed over.
    pub d: usize,
}

impl SdParams {
    /// Length of the syndrome, which is also the length of `x_B`.
    pub const fn syndrome_len(&self) -> usize {
        self.m - self.k
    }

    /// Weight per block in the d-split variant.
    pub const fn weight_per_split(&self) -> usize {
        self.w / self.d
    }

    /// Entries per block.
    pub const fn split_len(&self) -> usize {
        self.m / self.d
    }

    /// Check the parameters are self-consistent.
    ///
    /// Panics rather than returning, because these are compile-time constants
    /// in every real caller and a malformed set is a programming error rather
    /// than an input.
    pub fn validate(&self) {
        assert!(self.k < self.m, "the dimension must be below the length");
        assert!(self.w <= self.m, "the weight cannot exceed the length");
        assert!(self.d >= 1, "there is at least one split");
        assert_eq!(self.m % self.d, 0, "the splits must be equal");
        assert_eq!(self.w % self.d, 0, "the weight must divide evenly");
    }
}

/// The specification's Category 1 set over GF(256).
///
/// `m = 230, k = 126, w = 79, d = 1`, targeting 143 bits. See the module
/// documentation for what a later analysis made of that number.
pub const SDITH_L1_GF256: SdParams = SdParams {
    m: 230,
    k: 126,
    w: 79,
    d: 1,
};

/// A small set for tests, with `d = 2` so the split logic is exercised.
///
/// Not secure and not meant to be. The split parameter is the one piece of the
/// instance that the Category 1 set leaves at its trivial value, so the test
/// set turns it on; otherwise the code paths that handle `d > 1` would never
/// run in this crate.
pub const TEST_SPLIT: SdParams = SdParams {
    m: 24,
    k: 12,
    w: 8,
    d: 2,
};

/// A small set with no split, matching the shape of Category 1.
pub const TEST_PLAIN: SdParams = SdParams {
    m: 20,
    k: 10,
    w: 6,
    d: 1,
};

/// The public half: the matrix seed and the syndrome.
///
/// `H'` is not stored. It is generated from `seed`, deterministically, so the
/// public key is 32 bytes plus `m - k` field elements rather than a matrix of
/// `k * (m - k)` of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    params: SdParams,
    seed: [u8; 32],
    syndrome: Vec<Gf256>,
}

impl PublicKey {
    pub fn params(&self) -> SdParams {
        self.params
    }

    pub fn seed(&self) -> &[u8; 32] {
        &self.seed
    }

    pub fn syndrome(&self) -> &[Gf256] {
        &self.syndrome
    }

    /// Regenerate `H'`, the `(m-k) x k` block of the parity-check matrix.
    ///
    /// Row-major. Not cheap, and not cached: a caller doing this per operation
    /// should hold the result, which is what [`Instance`] is for.
    pub fn matrix(&self) -> Vec<Gf256> {
        expand_matrix(self.params, &self.seed)
    }
}

/// The secret half.
///
/// Only `x_A` is stored. `x_B` is `y - H'·x_A` and recomputing it is cheaper
/// than keeping a second copy of something derived, and leaves one fewer place
/// for the witness to sit unwiped. Phase 4's finding 1 applies here unchanged
/// and nothing in this crate improves on it.
#[derive(Clone)]
pub struct SecretKey {
    params: SdParams,
    free: Vec<Gf256>,
}

impl SecretKey {
    pub fn params(&self) -> SdParams {
        self.params
    }

    /// The free part `x_A`.
    pub fn free(&self) -> &[Gf256] {
        &self.free
    }

    /// Rebuild a secret key from a stored free part.
    ///
    /// Nothing here checks the weight bound: the free part of a key always
    /// satisfies the syndrome by construction, so the only thing that can be
    /// wrong with it is being too heavy, and that is [`crate::encode`]'s
    /// refusal to make.
    pub fn from_free(params: SdParams, free: Vec<Gf256>) -> Self {
        params.validate();
        assert_eq!(free.len(), params.k, "the free part has k entries");
        SecretKey { params, free }
    }
}

impl core::fmt::Debug for SecretKey {
    /// Prints the shape and not the witness, as `mih_sig::SecretKey` does.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecretKey")
            .field("m", &self.params.m)
            .field("k", &self.params.k)
            .finish_non_exhaustive()
    }
}

/// A key pair together with the regenerated matrix.
///
/// Built once and reused, because expanding `H'` is `k * (m - k)` field
/// elements out of the PRG and neither signing nor verifying should pay for it
/// twice.
#[derive(Clone, Debug)]
pub struct Instance {
    public: PublicKey,
    matrix: Vec<Gf256>,
}

impl Instance {
    pub fn new(public: PublicKey) -> Self {
        let matrix = public.matrix();
        Instance { public, matrix }
    }

    pub fn public(&self) -> &PublicKey {
        &self.public
    }

    pub fn params(&self) -> SdParams {
        self.public.params
    }

    /// `H'`, row-major, `(m-k)` rows of `k` entries.
    pub fn matrix(&self) -> &[Gf256] {
        &self.matrix
    }

    /// Complete a free part into the full witness `(x_A, x_B)`.
    ///
    /// Works for *any* `x_A`, which is the point: the linear constraint is
    /// satisfied by construction and the only thing that distinguishes the real
    /// witness is its weight.
    pub fn complete(&self, free: &[Gf256]) -> Vec<Gf256> {
        let p = self.params();
        assert_eq!(free.len(), p.k, "the free part has length k");

        let mut full = Vec::with_capacity(p.m);
        full.extend_from_slice(free);
        for row in 0..p.syndrome_len() {
            let mut accumulator = self.public.syndrome[row];
            for (column, &value) in free.iter().enumerate() {
                accumulator -= self.matrix[row * p.k + column] * value;
            }
            full.push(accumulator);
        }
        full
    }

    /// Check `H·x = y` for a full witness.
    ///
    /// Only used by tests and by the instance generator checking itself:
    /// nothing in the protocol needs it, because `complete` cannot produce a
    /// vector that fails it.
    pub fn satisfies_syndrome(&self, full: &[Gf256]) -> bool {
        let p = self.params();
        if full.len() != p.m {
            return false;
        }
        for row in 0..p.syndrome_len() {
            let mut accumulator = full[p.k + row];
            for column in 0..p.k {
                accumulator += self.matrix[row * p.k + column] * full[column];
            }
            if accumulator != self.public.syndrome[row] {
                return false;
            }
        }
        true
    }
}

/// Generate a key pair.
///
/// Draws a witness of exactly the right weight, regularly split, then a matrix,
/// then sets the syndrome to whatever makes the witness valid. Going in that
/// direction rather than drawing a syndrome and solving for a witness is the
/// only way to get an instance with a known solution, and it is what the
/// specification does.
pub fn generate(params: SdParams, prg: &mut Prg) -> (SecretKey, PublicKey) {
    params.validate();

    let witness = sample_witness(params, prg);
    let mut seed = [0u8; 32];
    prg.fill_bytes(&mut seed);
    let matrix = expand_matrix(params, &seed);

    // y = H·x, with H = [H' | I].
    let mut syndrome = Vec::with_capacity(params.syndrome_len());
    for row in 0..params.syndrome_len() {
        let mut accumulator = witness[params.k + row];
        for column in 0..params.k {
            accumulator += matrix[row * params.k + column] * witness[column];
        }
        syndrome.push(accumulator);
    }

    let secret = SecretKey {
        params,
        free: witness[..params.k].to_vec(),
    };
    let public = PublicKey {
        params,
        seed,
        syndrome,
    };
    (secret, public)
}

/// Draw a witness of weight exactly `w`, regular across the `d` splits.
///
/// Non-zero positions are chosen by partial Fisher–Yates within each split, and
/// their values are drawn from the non-zero elements. Rejection sampling on the
/// whole vector would be astronomically unlikely to land on the right weight;
/// choosing the support first is how it is actually done.
fn sample_witness(params: SdParams, prg: &mut Prg) -> Vec<Gf256> {
    let mut witness = vec![Gf256::ZERO; params.m];
    let per_split = params.weight_per_split();
    let split_len = params.split_len();

    for split in 0..params.d {
        let base = split * split_len;
        // Partial shuffle: pick `per_split` distinct positions out of
        // `split_len` without building the whole permutation.
        let mut positions: Vec<usize> = (0..split_len).collect();
        for i in 0..per_split {
            let j = i + uniform_below(prg, split_len - i);
            positions.swap(i, j);
            witness[base + positions[i]] = nonzero(prg);
        }
    }
    witness
}

/// A uniform value below `bound`, by rejection.
///
/// Taking a byte modulo `bound` would bias the low positions, which for a
/// witness means the support is not uniform and the instance is not the one the
/// hardness analysis is about. Rejection is a few more bytes from the PRG and
/// no bias.
fn uniform_below(prg: &mut Prg, bound: usize) -> usize {
    assert!(bound > 0 && bound <= 1 << 24, "bound out of range");
    let limit = (1usize << 24) - (1 << 24) % bound;
    loop {
        let mut bytes = [0u8; 3];
        prg.fill_bytes(&mut bytes);
        let value =
            usize::from(bytes[0]) | usize::from(bytes[1]) << 8 | usize::from(bytes[2]) << 16;
        if value < limit {
            return value % bound;
        }
    }
}

/// A uniform non-zero field element.
fn nonzero(prg: &mut Prg) -> Gf256 {
    loop {
        let mut byte = [0u8; 1];
        prg.fill_bytes(&mut byte);
        if byte[0] != 0 {
            return Gf256(byte[0]);
        }
    }
}

/// Expand `H'` from a seed, row-major.
pub fn expand_matrix(params: SdParams, seed: &[u8; 32]) -> Vec<Gf256> {
    let mut prg = Prg::from_seed(*seed);
    let count = params.syndrome_len() * params.k;
    let mut bytes = vec![0u8; count];
    prg.fill_bytes(&mut bytes);
    bytes.into_iter().map(Gf256).collect()
}

/// Hamming weight.
pub fn weight(x: &[Gf256]) -> usize {
    x.iter().filter(|v| !v.is_zero()).count()
}

/// Weight of each split.
pub fn split_weights(params: SdParams, x: &[Gf256]) -> Vec<usize> {
    let split_len = params.split_len();
    (0..params.d)
        .map(|s| weight(&x[s * split_len..(s + 1) * split_len]))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_core::SEED_LEN;

    fn prg(seed: u8) -> Prg {
        Prg::from_seed([seed; SEED_LEN])
    }

    #[test]
    fn a_generated_instance_has_a_witness_that_satisfies_it() {
        for params in [TEST_PLAIN, TEST_SPLIT, SDITH_L1_GF256] {
            let (secret, public) = generate(params, &mut prg(0x11));
            let instance = Instance::new(public);

            let full = instance.complete(secret.free());
            assert_eq!(full.len(), params.m);
            assert!(
                instance.satisfies_syndrome(&full),
                "H*x = y should hold for {params:?}"
            );
            assert_eq!(
                weight(&full),
                params.w,
                "the witness should have exactly the target weight"
            );
        }
    }

    #[test]
    fn the_weight_is_regular_across_the_splits() {
        let (secret, public) = generate(TEST_SPLIT, &mut prg(0x22));
        let instance = Instance::new(public);
        let full = instance.complete(secret.free());

        let weights = split_weights(TEST_SPLIT, &full);
        assert_eq!(weights.len(), 2);
        for &w in &weights {
            assert_eq!(w, TEST_SPLIT.weight_per_split(), "{weights:?}");
        }
    }

    #[test]
    fn the_linear_constraint_holds_for_any_free_part_at_all() {
        // The structural claim this module makes, as a test. `complete` applied
        // to nonsense still satisfies `H*x = y`, which is why the prover never
        // proves the linear half, and why the only thing left to prove is the
        // weight.
        let (_, public) = generate(TEST_PLAIN, &mut prg(0x33));
        let instance = Instance::new(public);

        for pattern in [0u8, 1, 0x5a, 0xff] {
            let nonsense: Vec<Gf256> = (0..TEST_PLAIN.k)
                .map(|i| Gf256(pattern ^ (i as u8)))
                .collect();
            let full = instance.complete(&nonsense);
            assert!(
                instance.satisfies_syndrome(&full),
                "pattern {pattern:#04x} should still satisfy the syndrome"
            );
        }

        // And such a vector is almost certainly heavy, which is exactly the gap
        // the proof has to close.
        let dense: Vec<Gf256> = (0..TEST_PLAIN.k).map(|i| Gf256(i as u8 | 1)).collect();
        let full = instance.complete(&dense);
        assert!(
            weight(&full) > TEST_PLAIN.w,
            "an arbitrary free part should not land under the weight bound"
        );
    }

    #[test]
    fn the_free_part_determines_the_rest() {
        let (secret, public) = generate(TEST_PLAIN, &mut prg(0x44));
        let instance = Instance::new(public);

        let once = instance.complete(secret.free());
        let twice = instance.complete(secret.free());
        assert_eq!(once, twice);
        assert_eq!(&once[..TEST_PLAIN.k], secret.free());

        // One changed entry in the free part moves the completion.
        let mut altered = secret.free().to_vec();
        altered[0] += Gf256::ONE;
        let other = instance.complete(&altered);
        assert_ne!(once, other);
        assert!(instance.satisfies_syndrome(&other));
    }

    #[test]
    fn generation_is_reproducible_and_varies_with_the_seed() {
        let (a_secret, a_public) = generate(TEST_PLAIN, &mut prg(0x55));
        let (b_secret, b_public) = generate(TEST_PLAIN, &mut prg(0x55));
        let (c_secret, c_public) = generate(TEST_PLAIN, &mut prg(0x56));

        assert_eq!(a_secret.free(), b_secret.free());
        assert_eq!(a_public, b_public);
        assert_ne!(a_secret.free(), c_secret.free());
        assert_ne!(a_public, c_public);
    }

    #[test]
    fn the_matrix_comes_back_the_same_from_the_seed() {
        // The public key is a seed, not a matrix, so the verifier regenerating
        // it has to get the one the signer used. A different expansion would
        // give a different code and every proof would fail for no visible
        // reason.
        let (_, public) = generate(TEST_PLAIN, &mut prg(0x66));
        assert_eq!(public.matrix(), public.matrix());
        assert_eq!(
            public.matrix(),
            expand_matrix(public.params(), public.seed())
        );
        assert_eq!(
            public.matrix().len(),
            TEST_PLAIN.k * TEST_PLAIN.syndrome_len()
        );
    }

    #[test]
    fn the_support_is_spread_rather_than_clustered() {
        // The witness sampler picks positions by partial Fisher-Yates, and the
        // index draw rejects rather than taking a byte modulo the bound. A
        // modulo would bias the low positions; over many instances that shows
        // up as the support crowding the start of each split, which is a
        // different instance distribution from the one the hardness analysis is
        // about.
        //
        // This counts how often each position is used across many draws and
        // asserts the spread is not lopsided. It is a weak test of a real
        // property, and it is here because the strong version is a statistical
        // one this project has no framework for.
        let mut counts = vec![0usize; TEST_PLAIN.m];
        let runs = 400;
        for seed in 0..runs {
            let (secret, public) = generate(TEST_PLAIN, &mut prg(seed as u8));
            let instance = Instance::new(public);
            let full = instance.complete(secret.free());
            for (i, v) in full.iter().enumerate() {
                if !v.is_zero() {
                    counts[i] += 1;
                }
            }
        }

        let first_half: usize = counts[..TEST_PLAIN.m / 2].iter().sum();
        let second_half: usize = counts[TEST_PLAIN.m / 2..].iter().sum();
        let ratio = first_half as f64 / second_half as f64;
        assert!(
            (0.6..1.7).contains(&ratio),
            "support is lopsided: {first_half} against {second_half} over {runs} draws"
        );
    }

    #[test]
    fn the_debug_output_of_a_secret_key_does_not_contain_the_witness() {
        let (secret, _) = generate(TEST_PLAIN, &mut prg(0x77));
        let printed = format!("{secret:?}");
        assert!(printed.contains("SecretKey"));
        assert!(printed.contains("20"), "the shape is fine to print");
        for value in secret.free() {
            if value.0 > 9 {
                assert!(
                    !printed.contains(&format!("{:#04x}", value.0)),
                    "the witness is not: {printed}"
                );
            }
        }
    }

    #[test]
    fn malformed_parameter_sets_are_refused() {
        let cases = [
            SdParams {
                m: 10,
                k: 10,
                w: 4,
                d: 1,
            },
            SdParams {
                m: 10,
                k: 5,
                w: 11,
                d: 1,
            },
            SdParams {
                m: 10,
                k: 5,
                w: 4,
                d: 3,
            },
            SdParams {
                m: 12,
                k: 6,
                w: 5,
                d: 2,
            },
        ];
        for params in cases {
            assert!(
                std::panic::catch_unwind(|| params.validate()).is_err(),
                "{params:?} should not validate"
            );
        }
        SDITH_L1_GF256.validate();
        TEST_SPLIT.validate();
        TEST_PLAIN.validate();
    }

    #[test]
    fn the_category_one_parameters_are_the_published_ones() {
        // Frozen, because the construction above is written against them and a
        // silent change would move every size this crate reports. The
        // discrepancy between the claimed 143 bits and the later analysis is in
        // the module documentation, not fixed here.
        assert_eq!(SDITH_L1_GF256.m, 230);
        assert_eq!(SDITH_L1_GF256.k, 126);
        assert_eq!(SDITH_L1_GF256.w, 79);
        assert_eq!(SDITH_L1_GF256.d, 1);
        assert_eq!(SDITH_L1_GF256.syndrome_len(), 104);
    }
}
