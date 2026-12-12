//! The preprocessing phase: masks, and the one correction that cannot be
//! derived.
//!
//! KKW splits the work in two. Everything that does not depend on the witness
//! is prepared in advance, as correlated randomness; the online phase then runs
//! on masked values and is nearly free. The preprocessing is what the
//! cut-and-choose checks, which is why it has to be reproducible from seeds.
//!
//! # Masked wires
//!
//! Every wire carries a mask `lambda`, and the online phase works with
//! `z_hat = z XOR lambda` where `z` is the true value. The masks are not all
//! independent:
//!
//! - **Input wires and AND outputs** get a fresh uniform mask, shared among the
//!   `N` parties so that `lambda` is the XOR of their shares. Nobody holds it.
//! - **XOR gates** set `lambda_c = lambda_a XOR lambda_b`, which each party can
//!   do to its own share without talking to anyone.
//! - **NOT gates** keep the mask: negating `z` flips `z_hat` and leaves
//!   `lambda` alone. The negation is public, so it happens on the masked value.
//! - **Constants** have mask zero, so the masked value is the constant.
//!
//! # The product mask, and why `aux` exists
//!
//! An AND gate needs one more thing: the parties must hold shares of
//! `lambda_ab = lambda_a * lambda_b`. That is a specific value rather than a
//! free one, so it cannot simply be everyone's seed output XORed together.
//!
//! Parties `0` through `N - 2` take their share from their seed. The last
//! party's share is then *forced*: whatever makes the total come out right.
//! Those forced bits are `aux`, one per AND gate, and they are the only part of
//! a preprocessing instance that is not a function of the seeds alone.
//!
//! That asymmetry is the whole reason the last party is special in the proof
//! size. Opening any other party costs a seed; opening the last one costs a
//! seed and `aux`, one bit per AND gate.
//!
//! # Seed layout
//!
//! A party seed expands in a fixed order: fresh mask shares, then product mask
//! shares, then the preprocessing commitment's opening, then the online
//! commitment's. Written down once, here, for the same reason Phase 2 wrote its
//! layout down once — a shifted offset produces proofs that fail to verify with
//! nothing visibly wrong on either side.
//!
//! # What this module does not materialise
//!
//! Per-party mask shares for *every* wire. Computing `aux` needs the
//! reconstructed masks, which is one bit per wire, plus the parties' product
//! shares, which is one bit per party per AND gate. It does not need a
//! per-party value at every wire, and that distinction is what keeps the
//! cut-and-choose affordable: with `M` near a thousand, the prover and the
//! verifier each run this a thousand times, and the difference between
//! `O(N * wires)` and `O(N * and_gates + wires)` is the difference between
//! minutes and seconds. The online phase does need the full per-party picture,
//! and pays for it `tau` times rather than `M`.

use mih_circuit::{Circuit, Gate};
use mih_core::{Prg, Seed, OPENING_LEN};

/// The sizes a preprocessing instance depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub input_bits: usize,
    pub and_gates: usize,
}

impl Layout {
    pub fn of(circuit: &Circuit) -> Self {
        Layout {
            input_bits: circuit.arity() as usize,
            and_gates: circuit.and_gates() as usize,
        }
    }

    /// Wires that get a fresh mask: the inputs, then one per AND gate.
    pub fn fresh_masks(&self) -> usize {
        self.input_bits + self.and_gates
    }
}

/// What one party's seed expands to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartyShares {
    /// Share of each fresh mask: inputs first, then AND outputs in gate order.
    pub masks: Vec<bool>,
    /// Share of `lambda_a * lambda_b` for each AND gate, in gate order.
    ///
    /// For the last party this is the seed's own output, which the generated
    /// instance then overrides with `aux`. Keeping the uncorrected value here
    /// rather than discarding it is what lets a verifier recompute `aux` and
    /// compare.
    pub products: Vec<bool>,
    /// Hiding randomness for this party's preprocessing commitment.
    pub opening: [u8; OPENING_LEN],
    /// Hiding randomness for this party's online commitment.
    ///
    /// A second, separate value rather than the first one reused under a
    /// different tag. Reuse would be sound here — both commitments are opened
    /// at the same moment, when the party is opened — but a salt that serves
    /// two messages is a thing to justify every time it is read, and a second
    /// draw from a stream that is already there costs nothing.
    pub online_opening: [u8; OPENING_LEN],
}

impl PartyShares {
    /// Expand a seed: masks, products, then the two commitment openings.
    pub fn expand(seed: &Seed, layout: Layout) -> Self {
        let mut prg = Prg::from_seed(*seed);
        let masks = prg.next_bits(layout.fresh_masks());
        let products = prg.next_bits(layout.and_gates);
        let opening = prg.next_bytes::<OPENING_LEN>();
        let online_opening = prg.next_bytes::<OPENING_LEN>();
        PartyShares {
            masks,
            products,
            opening,
            online_opening,
        }
    }
}

/// The reconstructed masks, one per wire.
///
/// Only the prover can assemble these: they are the XOR over all `N` parties,
/// and the verifier is missing one party by construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Masks {
    per_wire: Vec<bool>,
    /// `lambda_a * lambda_b` for each AND gate, in gate order.
    products: Vec<bool>,
}

impl Masks {
    pub fn wire(&self, wire: usize) -> bool {
        self.per_wire[wire]
    }

    /// The product mask of AND gate `index`, counted in gate order.
    pub fn product(&self, index: usize) -> bool {
        self.products[index]
    }

    pub fn products(&self) -> &[bool] {
        &self.products
    }
}

/// Propagate a set of fresh mask values through the circuit.
///
/// Shared by the reconstructed case and the per-party case, because the
/// propagation rules are identical and the two must not drift. The caller
/// supplies the fresh values; this walks the gates.
fn propagate(circuit: &Circuit, fresh: &[bool], input_bits: usize) -> Vec<bool> {
    let gates = circuit.gates();
    let mut per_wire = vec![false; gates.len()];
    let mut and_index = 0usize;
    for (position, gate) in gates.iter().enumerate() {
        per_wire[position] = match *gate {
            Gate::Input(i) => fresh[i as usize],
            // A constant has no mask: the masked value is the constant itself.
            Gate::Const(_) => false,
            Gate::Xor(a, b) => per_wire[a as usize] ^ per_wire[b as usize],
            // Negation is public and happens on the masked value, so the mask
            // passes straight through.
            Gate::Not(a) => per_wire[a as usize],
            Gate::And(_, _) => {
                let value = fresh[input_bits + and_index];
                and_index += 1;
                value
            }
        };
    }
    per_wire
}

/// Reconstruct the masks from every party's shares.
pub fn reconstruct_masks(circuit: &Circuit, shares: &[PartyShares]) -> Masks {
    let layout = Layout::of(circuit);
    let mut fresh = vec![false; layout.fresh_masks()];
    for party in shares {
        for (slot, bit) in party.masks.iter().enumerate() {
            fresh[slot] ^= bit;
        }
    }
    let per_wire = propagate(circuit, &fresh, layout.input_bits);

    // The product masks follow from the reconstructed wire masks.
    let mut products = Vec::with_capacity(layout.and_gates);
    for gate in circuit.gates() {
        if let Gate::And(a, b) = *gate {
            products.push(per_wire[a as usize] & per_wire[b as usize]);
        }
    }
    Masks { per_wire, products }
}

/// One party's mask share at every wire.
///
/// The online phase needs this; the cut-and-choose does not, which is the
/// distinction the module documentation is about.
pub fn party_wire_masks(circuit: &Circuit, shares: &PartyShares) -> Vec<bool> {
    let layout = Layout::of(circuit);
    propagate(circuit, &shares.masks, layout.input_bits)
}

/// Why a preprocessing instance could not be built or checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreprocessError {
    /// The wrong number of seeds for the party count.
    SeedCount { expected: usize, got: usize },
    /// A party count below two is not a protocol.
    TooFewParties { got: usize },
    /// The correction bits did not have one entry per AND gate.
    AuxLength { expected: usize, got: usize },
    /// A recomputed `aux` disagreed with the one supplied.
    ///
    /// `gate` is the first AND gate that differed, and here it really is a
    /// location: the preprocessing is checked gate by gate against values the
    /// verifier derived itself, with no hash in between.
    AuxMismatch { gate: usize },
}

impl core::fmt::Display for PreprocessError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            PreprocessError::SeedCount { expected, got } => {
                write!(f, "expected {expected} seeds, got {got}")
            }
            PreprocessError::TooFewParties { got } => {
                write!(f, "{got} parties is not a protocol")
            }
            PreprocessError::AuxLength { expected, got } => {
                write!(
                    f,
                    "aux has {got} bits, expected one per AND gate ({expected})"
                )
            }
            PreprocessError::AuxMismatch { gate } => {
                write!(f, "the recomputed aux differs from AND gate {gate} onwards")
            }
        }
    }
}

/// One preprocessing instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Preprocessing {
    layout: Layout,
    parties: usize,
    /// The last party's forced product shares, one bit per AND gate.
    aux: Vec<bool>,
}

impl Preprocessing {
    /// Build an instance from its party seeds, computing `aux`.
    pub fn generate(
        circuit: &Circuit,
        parties: usize,
        seeds: &[Seed],
    ) -> Result<Self, PreprocessError> {
        if parties < 2 {
            return Err(PreprocessError::TooFewParties { got: parties });
        }
        if seeds.len() != parties {
            return Err(PreprocessError::SeedCount {
                expected: parties,
                got: seeds.len(),
            });
        }
        let layout = Layout::of(circuit);
        let shares: Vec<PartyShares> = seeds
            .iter()
            .map(|seed| PartyShares::expand(seed, layout))
            .collect();
        let masks = reconstruct_masks(circuit, &shares);

        // The last party's share is forced: the total has to equal lambda_ab.
        let aux = (0..layout.and_gates)
            .map(|gate| {
                let mut bit = masks.product(gate);
                for party in &shares[..parties - 1] {
                    bit ^= party.products[gate];
                }
                bit
            })
            .collect();

        Ok(Preprocessing {
            layout,
            parties,
            aux,
        })
    }

    pub fn layout(&self) -> Layout {
        self.layout
    }

    pub fn parties(&self) -> usize {
        self.parties
    }

    /// The last party's forced product shares.
    pub fn aux(&self) -> &[bool] {
        &self.aux
    }

    /// Bytes `aux` occupies, which is what the size model charges for it.
    pub fn aux_bytes(&self) -> usize {
        self.aux.len().div_ceil(8)
    }
}

/// Check a preprocessing instance against its seeds.
///
/// What the verifier does for each of the `M - tau` instances the
/// cut-and-choose opens: expand every seed, recompute `aux`, and compare.
pub fn check(
    circuit: &Circuit,
    parties: usize,
    seeds: &[Seed],
    aux: &[bool],
) -> Result<(), PreprocessError> {
    let layout = Layout::of(circuit);
    if aux.len() != layout.and_gates {
        return Err(PreprocessError::AuxLength {
            expected: layout.and_gates,
            got: aux.len(),
        });
    }
    let recomputed = Preprocessing::generate(circuit, parties, seeds)?;
    if let Some(gate) = recomputed.aux().iter().zip(aux).position(|(a, b)| a != b) {
        return Err(PreprocessError::AuxMismatch { gate });
    }
    Ok(())
}

/// Every party's share of the product mask of one AND gate, after correction.
///
/// The last party's seed output is replaced by `aux`. Returned as a function
/// rather than stored, since the online phase reads each gate once.
pub fn corrected_product_share(
    shares: &[PartyShares],
    aux: &[bool],
    party: usize,
    gate: usize,
) -> bool {
    if party + 1 == shares.len() {
        aux[gate]
    } else {
        shares[party].products[gate]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mih_circuit::CircuitBuilder;
    use mih_core::SEED_LEN;
    use mih_sym::sha256::sha256_block_circuit;

    fn seeds(count: usize, base: u8) -> Vec<Seed> {
        let mut prg = Prg::from_seed([base; SEED_LEN]);
        (0..count).map(|_| prg.next_seed()).collect()
    }

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(6);
        let one = b.constant(true);
        let mut acc = b.and(inputs[0], inputs[1]);
        for input in inputs.iter().skip(2) {
            let x = b.xor(acc, *input);
            let n = b.not(x);
            acc = b.and(n, *input);
            acc = b.xor(acc, one);
        }
        b.output(acc);
        let n = b.not(acc);
        b.output(n);
        b.build()
    }

    #[test]
    fn the_shares_of_every_product_mask_add_up() {
        // The defining property of aux: once the last party's share is
        // replaced, the N shares XOR to lambda_a * lambda_b.
        let c = circuit();
        for parties in [2usize, 3, 4, 16] {
            let k = seeds(parties, parties as u8);
            let shares: Vec<PartyShares> = k
                .iter()
                .map(|s| PartyShares::expand(s, Layout::of(&c)))
                .collect();
            let masks = reconstruct_masks(&c, &shares);
            let pre = Preprocessing::generate(&c, parties, &k).unwrap();

            for gate in 0..c.and_gates() as usize {
                let total = (0..parties).fold(false, |acc, party| {
                    acc ^ corrected_product_share(&shares, pre.aux(), party, gate)
                });
                assert_eq!(
                    total,
                    masks.product(gate),
                    "N={parties}, gate {gate}: shares did not reconstruct the product mask"
                );
            }
        }
    }

    #[test]
    fn the_product_mask_is_the_product_of_the_wire_masks() {
        let c = circuit();
        let k = seeds(8, 20);
        let shares: Vec<PartyShares> = k
            .iter()
            .map(|s| PartyShares::expand(s, Layout::of(&c)))
            .collect();
        let masks = reconstruct_masks(&c, &shares);
        let mut gate_index = 0;
        for gate in c.gates() {
            if let Gate::And(a, b) = *gate {
                assert_eq!(
                    masks.product(gate_index),
                    masks.wire(a as usize) & masks.wire(b as usize)
                );
                gate_index += 1;
            }
        }
        assert_eq!(gate_index, c.and_gates() as usize);
    }

    #[test]
    fn the_mask_propagation_rules_hold() {
        let c = circuit();
        let k = seeds(4, 21);
        let shares: Vec<PartyShares> = k
            .iter()
            .map(|s| PartyShares::expand(s, Layout::of(&c)))
            .collect();
        let masks = reconstruct_masks(&c, &shares);
        for (position, gate) in c.gates().iter().enumerate() {
            match *gate {
                // A constant carries no mask, so the masked value is public.
                Gate::Const(_) => assert!(!masks.wire(position)),
                // XOR adds the masks.
                Gate::Xor(a, b) => assert_eq!(
                    masks.wire(position),
                    masks.wire(a as usize) ^ masks.wire(b as usize)
                ),
                // NOT leaves the mask alone; the flip is public.
                Gate::Not(a) => assert_eq!(masks.wire(position), masks.wire(a as usize)),
                _ => {}
            }
        }
    }

    #[test]
    fn per_party_mask_shares_reconstruct_the_mask_at_every_wire() {
        // The online phase works from per-party shares and the cut-and-choose
        // from reconstructed masks. Both call the same propagation, and this is
        // the test that says they agree.
        let c = circuit();
        let parties = 5;
        let k = seeds(parties, 22);
        let shares: Vec<PartyShares> = k
            .iter()
            .map(|s| PartyShares::expand(s, Layout::of(&c)))
            .collect();
        let masks = reconstruct_masks(&c, &shares);
        let per_party: Vec<Vec<bool>> = shares.iter().map(|s| party_wire_masks(&c, s)).collect();
        for wire in 0..c.gates().len() {
            let total = per_party.iter().fold(false, |acc, p| acc ^ p[wire]);
            assert_eq!(total, masks.wire(wire), "wire {wire}");
        }
    }

    #[test]
    fn an_instance_is_reproducible_from_its_seeds() {
        let c = circuit();
        let k = seeds(8, 23);
        let a = Preprocessing::generate(&c, 8, &k).unwrap();
        let b = Preprocessing::generate(&c, 8, &k).unwrap();
        assert_eq!(a, b);
        check(&c, 8, &k, a.aux()).unwrap();
    }

    #[test]
    fn different_seeds_give_different_aux() {
        let c = circuit();
        let a = Preprocessing::generate(&c, 8, &seeds(8, 24)).unwrap();
        let b = Preprocessing::generate(&c, 8, &seeds(8, 25)).unwrap();
        assert_ne!(a.aux(), b.aux());
    }

    #[test]
    fn a_tampered_aux_is_caught_and_located() {
        // The cut-and-choose's whole job. Unlike Phase 2's challenge mismatch,
        // the gate index here is a real location.
        let c = circuit();
        let k = seeds(8, 26);
        let pre = Preprocessing::generate(&c, 8, &k).unwrap();
        let mut aux = pre.aux().to_vec();
        let gate = 2.min(aux.len() - 1);
        aux[gate] = !aux[gate];
        assert_eq!(
            check(&c, 8, &k, &aux),
            Err(PreprocessError::AuxMismatch { gate })
        );
    }

    #[test]
    fn a_tampered_seed_is_caught() {
        let c = circuit();
        let k = seeds(8, 27);
        let pre = Preprocessing::generate(&c, 8, &k).unwrap();
        let mut other = k.clone();
        other[3] = [0x99; SEED_LEN];
        assert!(matches!(
            check(&c, 8, &other, pre.aux()),
            Err(PreprocessError::AuxMismatch { .. })
        ));
    }

    #[test]
    fn aux_has_one_bit_per_and_gate() {
        let c = circuit();
        let pre = Preprocessing::generate(&c, 16, &seeds(16, 28)).unwrap();
        assert_eq!(pre.aux().len(), c.and_gates() as usize);
        assert_eq!(pre.aux_bytes(), (c.and_gates() as usize).div_ceil(8));
    }

    #[test]
    fn aux_is_the_only_part_that_is_not_a_function_of_the_seeds() {
        // Stated as a test because it is the fact that shapes the proof size:
        // every party but the last costs a seed to open, and the last costs a
        // seed plus one bit per AND gate.
        let c = circuit();
        let parties = 8;
        let k = seeds(parties, 29);
        let layout = Layout::of(&c);
        let shares: Vec<PartyShares> = k.iter().map(|s| PartyShares::expand(s, layout)).collect();
        // Every party's masks and products come straight from its seed...
        for (party, share) in shares.iter().enumerate() {
            let again = PartyShares::expand(&k[party], layout);
            assert_eq!(*share, again);
        }
        // ...and only the last party's product shares are then overridden.
        let pre = Preprocessing::generate(&c, parties, &k).unwrap();
        let last = parties - 1;
        for gate in 0..layout.and_gates {
            assert_eq!(
                corrected_product_share(&shares, pre.aux(), last, gate),
                pre.aux()[gate]
            );
            for party in 0..last {
                assert_eq!(
                    corrected_product_share(&shares, pre.aux(), party, gate),
                    shares[party].products[gate]
                );
            }
        }
    }

    #[test]
    fn the_seed_layout_is_positional_and_documented() {
        // Masks, then products, then the opening. A shifted offset would
        // produce proofs that fail with nothing visibly wrong, so the order is
        // pinned here.
        let layout = Layout {
            input_bits: 10,
            and_gates: 20,
        };
        let seed = [0x31u8; SEED_LEN];
        let shares = PartyShares::expand(&seed, layout);
        assert_eq!(shares.masks.len(), 30);
        assert_eq!(shares.products.len(), 20);

        let mut prg = Prg::from_seed(seed);
        assert_eq!(prg.next_bits(30), shares.masks);
        assert_eq!(prg.next_bits(20), shares.products);
        assert_eq!(prg.next_bytes::<OPENING_LEN>(), shares.opening);
        assert_eq!(prg.next_bytes::<OPENING_LEN>(), shares.online_opening);
        assert_ne!(shares.opening, shares.online_opening);
    }

    #[test]
    fn argument_errors_are_reported() {
        let c = circuit();
        assert_eq!(
            Preprocessing::generate(&c, 1, &seeds(1, 30)),
            Err(PreprocessError::TooFewParties { got: 1 })
        );
        assert_eq!(
            Preprocessing::generate(&c, 8, &seeds(7, 31)),
            Err(PreprocessError::SeedCount {
                expected: 8,
                got: 7
            })
        );
        let k = seeds(8, 32);
        assert_eq!(
            check(&c, 8, &k, &[]),
            Err(PreprocessError::AuxLength {
                expected: c.and_gates() as usize,
                got: 0
            })
        );
    }

    #[test]
    fn a_real_circuit_at_a_real_party_count_works() {
        // SHA-256 at the party count the search likes. This is also the cost
        // the cut-and-choose pays M times, so if it were slow here it would be
        // unusable there.
        let c = sha256_block_circuit();
        let k = seeds(64, 33);
        let pre = Preprocessing::generate(&c, 64, &k).unwrap();
        assert_eq!(pre.aux().len(), 22_296);
        check(&c, 64, &k, pre.aux()).unwrap();
    }
}
