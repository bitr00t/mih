//! What the proof costs, next to what everyone else's costs.
//!
//! Phase 0 built a size model and the project has been arguing with it ever
//! since. The rule that came out of those arguments: a size figure you can't
//! check against a file is a model, not a measurement. So this module keeps the
//! two apart. Everything about this implementation gets computed from
//! [`crate::proof`], and everything about somebody else's scheme is a quoted
//! number with a source attached.
//!
//! # The honest comparison
//!
//! This implementation runs a flat N-party protocol. The specification runs a
//! hypercube, which gets the same soundness out of `log2(N)` simulated parties
//! instead of `N`, and that changes what a repetition costs. So the figures
//! here aren't a claim to have matched the specification. They're a claim about
//! what this construction costs when you build it the simple way, and the gap
//! to the published number is the price of not building the clever way. That
//! gap is about 36 percent. It's reported rather than buried.
//!
//! # Where the published numbers come from
//!
//! The SDitH figures are the round-1 NIST submission's own table, cross-checked
//! against two later papers that restate them. Picnic3 and FAEST come from
//! their specifications. Phase 4's number was measured here, from this
//! project's own known-answer vectors.
//!
//! One wrinkle worth recording. The round-1 submission lists `m = 230`,
//! `k = 126`, `w = 79` for Category 1, and those are the parameters this crate
//! implements. Version 1.1 of the specification raised them to `m = 242`,
//! `w = 87`, after an analysis put the real information-set-decoding cost near
//! 134.6 bits rather than the 143 originally claimed. Version 2.0 then
//! restructured the scheme entirely. The parameters here are the ones whose
//! false-positive rate [`crate::params`] reproduces, so they're the ones the
//! tests can check.

/// A scheme's size figures, for comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reference {
    /// What it's called.
    pub name: &'static str,
    /// Signature or proof size in bytes.
    pub signature: usize,
    /// Public key size in bytes.
    pub public_key: usize,
    /// Where the figure comes from.
    pub source: &'static str,
}

/// The published SDitH Category 1 hypercube variant.
pub const SDITH_L1_PUBLISHED: Reference = Reference {
    name: "SDitH-L1-gf256 (hypercube)",
    signature: 8_260,
    public_key: 120,
    source: "round-1 NIST submission, Table 5; restated in eprint 2024/069",
};

/// SDitH version 2.0, which restructured the scheme and got much smaller.
pub const SDITH_V2_L1_SHORT: Reference = Reference {
    name: "SDitH v2.0 L1 short",
    signature: 3_705,
    public_key: 70,
    source: "SDitH v2 presentation, NIST 2025",
};

/// Picnic3 at Category 1, the scheme Phase 4 followed.
pub const PICNIC3_L1: Reference = Reference {
    name: "Picnic3-L1",
    signature: 12_500,
    public_key: 34,
    source: "Picnic specification v3.0; 13,802 bytes maximum",
};

/// FAEST, the VOLE-in-the-Head entry in the same NIST round.
pub const FAEST_L1: Reference = Reference {
    name: "FAEST-128s",
    signature: 5_006,
    public_key: 32,
    source: "FAEST specification v1.1",
};

/// Phase 4's Picnic-style scheme, measured from this project's own vectors.
///
/// Three known-answer vectors at identical parameters came out at 25,398,
/// 25,315 and 25,443 bytes. The spread is real: the cut-and-choose tree cover
/// varies with the challenge, and Phase 3's documentation had to be corrected
/// once because it claimed otherwise. The largest of the three is quoted, since
/// that's the figure a buffer has to hold.
pub const MIH_SIG_PHASE_4: Reference = Reference {
    name: "mih-sig (Phase 4)",
    signature: 25_443,
    public_key: 25,
    source: "measured in mih-sig's known-answer tests",
};

/// Every reference figure, for a table.
pub const REFERENCES: [Reference; 5] = [
    SDITH_V2_L1_SHORT,
    FAEST_L1,
    SDITH_L1_PUBLISHED,
    PICNIC3_L1,
    MIH_SIG_PHASE_4,
];

/// This implementation's public key size in bytes.
///
/// A 32-byte matrix seed plus the syndrome, one byte an entry. The
/// specification gets 120 bytes because it uses a 16-byte seed; this uses 32
/// throughout, inherited from [`mih_core::prg`], so it pays 16 bytes more. That
/// isn't an improvement either way. It's one fewer constant to get wrong.
pub fn public_key_size(params: crate::instance::SdParams) -> usize {
    32 + params.syndrome_len()
}

/// This implementation's secret key size in bytes: the free part, nothing else.
pub fn secret_key_size(params: crate::instance::SdParams) -> usize {
    params.k
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instance::SDITH_L1_GF256;
    use crate::params::MpcParams;
    use crate::proof::{expected_size, Params};

    fn category_one() -> Params {
        Params {
            sd: SDITH_L1_GF256,
            mpc: MpcParams {
                parties: 256,
                points: 3,
                repetitions: 17,
            },
        }
    }

    #[test]
    fn the_keys_are_the_size_the_structure_says() {
        let params = SDITH_L1_GF256;
        assert_eq!(public_key_size(params), 32 + 104);
        assert_eq!(secret_key_size(params), 126);

        // Sixteen bytes more public key than the specification, and the reason
        // is the seed length rather than anything about the scheme.
        assert_eq!(public_key_size(params) - SDITH_L1_PUBLISHED.public_key, 16);
    }

    #[test]
    fn the_flat_protocol_costs_what_it_costs() {
        // The headline comparison, computed on one side and quoted on the
        // other. If a later change to the proof structure moved the first
        // number, this test is where it shows up.
        let ours = expected_size(&category_one());
        assert_eq!(ours, 11_201);

        let published = SDITH_L1_PUBLISHED.signature;
        assert!(
            ours > published,
            "the flat protocol is the more expensive one"
        );

        let overhead = (ours as f64 / published as f64) - 1.0;
        assert!(
            (0.30..0.42).contains(&overhead),
            "expected about 36 percent over the hypercube, got {:.1} percent",
            overhead * 100.0
        );
    }

    #[test]
    fn the_phase_four_signature_is_the_one_to_beat_and_this_beats_it() {
        // The arc the project has been on. Phase 4 produced 25.4 KB proving an
        // AES-like circuit. This produces 11.2 KB proving a syndrome decoding
        // instance, at the same security level, and the reason isn't a better
        // proof system. It's a better statement.
        let ours = expected_size(&category_one());
        assert!(ours < MIH_SIG_PHASE_4.signature / 2);
        assert!(ours < PICNIC3_L1.signature);

        // And it's still more than twice FAEST, which proves an AES circuit
        // after all. Circuit size isn't the whole story either.
        assert!(ours > 2 * FAEST_L1.signature);
    }

    #[test]
    fn the_references_are_ordered_and_each_says_where_it_came_from() {
        // A table with an unsourced row in it invites exactly the mistake
        // Phase 3 made, where a modelled figure sat in the documentation for a
        // whole phase looking like a measurement.
        for reference in REFERENCES {
            assert!(!reference.source.is_empty(), "{}", reference.name);
            assert!(reference.signature > 0);
            assert!(reference.public_key > 0);
        }
        for pair in REFERENCES.windows(2) {
            assert!(
                pair[0].signature <= pair[1].signature,
                "{} should not come after {}",
                pair[0].name,
                pair[1].name
            );
        }
    }

    #[test]
    fn version_two_is_smaller_than_anything_here_including_the_specification() {
        // Worth keeping in view. The construction this crate implements was
        // superseded by its own authors, and v2.0 is less than half the size of
        // the v1 hypercube it replaced. Implementing v1 was a deliberate choice
        // about what's instructive, not a claim that it's current.
        assert!(SDITH_V2_L1_SHORT.signature < SDITH_L1_PUBLISHED.signature / 2);
        assert!(SDITH_V2_L1_SHORT.signature < expected_size(&category_one()) / 3);
    }
}
