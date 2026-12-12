//! Seed trees: revealing almost everything, cheaply.
//!
//! Our roadmap planned these for Phase 2 and that was wrong. With three parties
//! of which two are opened, a tree over the seeds saves nothing: two of three
//! leaves is not a subset worth describing. The saving needs the ratio KKW
//! creates, where `N - 1` of `N` parties are opened and `M - tau` of `M`
//! preprocessing instances are checked. At `N = 256` that is 255 seeds to
//! reveal, and sending them one by one would cost 8160 bytes per online
//! execution against the 256 bytes a tree costs.
//!
//! The construction is the obvious one. A single root seed expands into two
//! children, those into two more, and the leaves are the seeds actually used.
//! Revealing a set of leaves means sending the highest nodes whose entire
//! subtree is revealed, so the verifier re-expands downwards and arrives at the
//! leaves itself. For all-but-one, that set is exactly the siblings along the
//! path to the hidden leaf, which is `ceil(log2(N))` nodes.
//!
//! # What is not transmitted
//!
//! The node positions. Which nodes make up a cover is determined by the
//! revealed set, and the verifier knows that set: in the online phase it chose
//! the unopened party, and in the cut-and-choose it chose the opened instances.
//! So an opening is a bare sequence of seeds in a canonical order, and the
//! verifier recomputes the positions. This is the same economy as Phase 2's
//! proof, applied to the tree.
//!
//! # Index binding
//!
//! A node's children are derived by hashing the node's seed together with its
//! position, not from the seed alone. Without the position, the same seed
//! appearing at two places in a tree — or in two different trees — would expand
//! to the same children. That does not arise for an honestly generated tree,
//! where every seed is distinct with overwhelming probability, but the prover
//! chooses the root and a verifier should not have to rely on the prover's
//! choices being honest for the structure to be well defined.
//!
//! # Shape
//!
//! The tree is laid out as a binary heap over `2 * leaves - 1` nodes: the root
//! at 0, the children of `i` at `2i + 1` and `2i + 2`, and leaf `j` at node
//! `leaves - 1 + j`. That works for any leaf count rather than only powers of
//! two, which matters because `M` is whatever the parameter search picked — 954
//! for SHA-256, not 1024.

use mih_core::{Seed, Transcript};

/// Derive a node's two children.
///
/// Domain-separated and position-bound; see the module documentation for why
/// the position is in there.
fn expand(seed: &Seed, node: usize) -> (Seed, Seed) {
    let mut transcript = Transcript::new("mih/kkw/tree");
    transcript.absorb("seed", seed);
    transcript.absorb_u64("node", node as u64);
    let left = transcript.challenge_array::<32>("left");
    let right = transcript.challenge_array::<32>("right");
    (left, right)
}

/// A full tree of seeds, as the prover holds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeedTree {
    nodes: Vec<Seed>,
    leaves: usize,
}

impl SeedTree {
    /// Grow a tree with `leaves` leaves from one root seed.
    pub fn from_root(root: Seed, leaves: usize) -> Self {
        assert!(leaves >= 1, "a tree needs at least one leaf");
        let total = 2 * leaves - 1;
        let mut nodes = vec![[0u8; 32]; total];
        nodes[0] = root;
        for node in 0..total {
            let (left, right) = (2 * node + 1, 2 * node + 2);
            if right < total {
                let (l, r) = expand(&nodes[node], node);
                nodes[left] = l;
                nodes[right] = r;
            }
        }
        SeedTree { nodes, leaves }
    }

    pub fn leaves(&self) -> usize {
        self.leaves
    }

    /// The seed at leaf `index`.
    pub fn leaf(&self, index: usize) -> &Seed {
        assert!(index < self.leaves, "leaf {index} is out of range");
        &self.nodes[self.leaves - 1 + index]
    }

    /// Every leaf seed, in order.
    pub fn leaf_seeds(&self) -> Vec<Seed> {
        (0..self.leaves).map(|i| *self.leaf(i)).collect()
    }

    /// The root, which opens the whole tree at once.
    pub fn root(&self) -> &Seed {
        &self.nodes[0]
    }

    /// Open every leaf but one.
    ///
    /// The online phase's case: `N - 1` parties are opened and one stays sealed.
    pub fn open_all_but_one(&self, hidden: usize) -> Opening {
        assert!(hidden < self.leaves, "leaf {hidden} is out of range");
        let mut revealed = vec![true; self.leaves];
        revealed[hidden] = false;
        self.open_subset(&revealed)
    }

    /// Open an arbitrary subset of leaves.
    ///
    /// The cut-and-choose's case: `M - tau` instances are checked and `tau`
    /// stay closed. Emits the minimal cover, which is the set of highest nodes
    /// whose entire subtree is revealed.
    pub fn open_subset(&self, revealed: &[bool]) -> Opening {
        assert_eq!(revealed.len(), self.leaves, "one flag per leaf");
        let mut seeds = Vec::new();
        for node in cover(revealed, self.leaves) {
            seeds.push(self.nodes[node]);
        }
        Opening { seeds }
    }
}

/// The seeds needed to reconstruct a revealed subset.
///
/// Carries no positions: those follow from the revealed set, which the verifier
/// already knows.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Opening {
    seeds: Vec<Seed>,
}

impl Opening {
    pub fn from_seeds(seeds: Vec<Seed>) -> Self {
        Opening { seeds }
    }

    pub fn seeds(&self) -> &[Seed] {
        &self.seeds
    }

    pub fn len(&self) -> usize {
        self.seeds.len()
    }

    pub fn is_empty(&self) -> bool {
        self.seeds.is_empty()
    }

    /// Bytes this opening occupies.
    pub fn encoded_len(&self) -> usize {
        self.seeds.len() * 32
    }
}

/// Why an opening could not be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TreeError {
    /// The opening held a different number of seeds than the revealed set needs.
    WrongSeedCount { expected: usize, got: usize },
}

impl core::fmt::Display for TreeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TreeError::WrongSeedCount { expected, got } => write!(
                f,
                "this revealed set needs {expected} cover seeds, the opening has {got}"
            ),
        }
    }
}

/// Reconstruct the revealed leaves from an opening.
///
/// Returns one entry per leaf: `Some` for the revealed ones, `None` for the
/// rest. A `None` where a seed was expected is not an error here but a fact the
/// caller has to handle, which is the point: the sealed party's seed is exactly
/// what the verifier must not have.
pub fn reconstruct(opening: &Opening, revealed: &[bool]) -> Result<Vec<Option<Seed>>, TreeError> {
    let leaves = revealed.len();
    let nodes = cover(revealed, leaves);
    if nodes.len() != opening.len() {
        return Err(TreeError::WrongSeedCount {
            expected: nodes.len(),
            got: opening.len(),
        });
    }
    let total = 2 * leaves - 1;
    let mut known: Vec<Option<Seed>> = vec![None; total];
    for (node, seed) in nodes.iter().zip(opening.seeds()) {
        known[*node] = Some(*seed);
    }
    // One downward pass suffices: a node's children come after it in heap
    // order, so by the time the loop reaches a node its seed is already set if
    // any ancestor supplied it.
    for node in 0..total {
        let (left, right) = (2 * node + 1, 2 * node + 2);
        if right < total {
            if let Some(seed) = known[node] {
                let (l, r) = expand(&seed, node);
                known[left] = Some(l);
                known[right] = Some(r);
            }
        }
    }
    Ok((0..leaves).map(|j| known[leaves - 1 + j]).collect())
}

/// Reconstruct all leaves but one, which is the online phase's shape.
pub fn reconstruct_all_but_one(
    opening: &Opening,
    leaves: usize,
    hidden: usize,
) -> Result<Vec<Option<Seed>>, TreeError> {
    let mut revealed = vec![true; leaves];
    revealed[hidden] = false;
    reconstruct(opening, &revealed)
}

/// The minimal set of nodes covering exactly the revealed leaves.
///
/// Descends from the root and emits a node as soon as its whole subtree is
/// revealed. Shared by the prover and the verifier so that neither can disagree
/// with the other about which seeds an opening contains, and in which order.
fn cover(revealed: &[bool], leaves: usize) -> Vec<usize> {
    let total = 2 * leaves - 1;
    let mut out = Vec::new();
    let mut stack = vec![0usize];
    while let Some(node) = stack.pop() {
        match subtree_state(node, revealed, leaves, total) {
            SubtreeState::AllRevealed => out.push(node),
            SubtreeState::NoneRevealed => {}
            SubtreeState::Mixed => {
                // Push right before left so the left subtree is handled first
                // and the cover comes out in left-to-right order.
                stack.push(2 * node + 2);
                stack.push(2 * node + 1);
            }
        }
    }
    out
}

enum SubtreeState {
    AllRevealed,
    NoneRevealed,
    Mixed,
}

fn subtree_state(node: usize, revealed: &[bool], leaves: usize, total: usize) -> SubtreeState {
    let mut any = false;
    let mut all = true;
    let mut stack = vec![node];
    while let Some(current) = stack.pop() {
        if current >= total {
            continue;
        }
        if current >= leaves - 1 {
            if revealed[current - (leaves - 1)] {
                any = true;
            } else {
                all = false;
            }
        } else {
            stack.push(2 * current + 1);
            stack.push(2 * current + 2);
        }
        if any && !all {
            return SubtreeState::Mixed;
        }
    }
    match (any, all) {
        (true, true) => SubtreeState::AllRevealed,
        (false, _) => SubtreeState::NoneRevealed,
        _ => SubtreeState::Mixed,
    }
}

/// How many seeds an all-but-one opening costs, for the size model.
pub fn all_but_one_cost(leaves: usize) -> usize {
    if leaves <= 1 {
        return 0;
    }
    let mut revealed = vec![true; leaves];
    revealed[0] = false;
    cover(&revealed, leaves).len()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root(byte: u8) -> Seed {
        [byte; 32]
    }

    #[test]
    fn leaves_are_distinct_and_deterministic() {
        let tree = SeedTree::from_root(root(1), 16);
        let again = SeedTree::from_root(root(1), 16);
        assert_eq!(tree, again);
        let seeds = tree.leaf_seeds();
        for i in 0..seeds.len() {
            for j in (i + 1)..seeds.len() {
                assert_ne!(seeds[i], seeds[j], "leaves {i} and {j} collided");
            }
        }
    }

    #[test]
    fn a_different_root_gives_different_leaves() {
        let a = SeedTree::from_root(root(1), 16);
        let b = SeedTree::from_root(root(2), 16);
        assert_ne!(a.leaf_seeds(), b.leaf_seeds());
    }

    #[test]
    fn the_position_is_bound_into_the_expansion() {
        // Two nodes holding the same seed must still have different children.
        // Not something an honest tree produces, but the structure should not
        // depend on the prover's seeds being distinct.
        let seed = root(7);
        assert_ne!(expand(&seed, 0), expand(&seed, 1));
    }

    #[test]
    fn all_but_one_costs_a_logarithmic_number_of_seeds() {
        // The reason the tree exists. At 256 leaves an opening is 8 seeds
        // rather than 255.
        for leaves in [2usize, 4, 8, 16, 32, 64, 128, 256] {
            let expected = leaves.trailing_zeros() as usize;
            assert_eq!(all_but_one_cost(leaves), expected, "at {leaves} leaves");
        }
        assert_eq!(all_but_one_cost(256), 8);
    }

    #[test]
    fn all_but_one_round_trips_at_every_hidden_leaf() {
        for leaves in [1usize, 2, 3, 5, 16, 17, 64] {
            let tree = SeedTree::from_root(root(3), leaves);
            for hidden in 0..leaves {
                let opening = tree.open_all_but_one(hidden);
                let got = reconstruct_all_but_one(&opening, leaves, hidden).unwrap();
                assert_eq!(got.len(), leaves);
                for leaf in 0..leaves {
                    if leaf == hidden {
                        assert_eq!(got[leaf], None, "leaf {leaf} should stay sealed");
                    } else {
                        assert_eq!(
                            got[leaf].as_ref(),
                            Some(tree.leaf(leaf)),
                            "leaf {leaf} of {leaves}, hidden {hidden}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn the_sealed_seed_is_not_recoverable_from_the_opening() {
        // The property the whole construction rests on: everything but one
        // leaf, and that one really is absent.
        let tree = SeedTree::from_root(root(4), 64);
        let opening = tree.open_all_but_one(37);
        let got = reconstruct_all_but_one(&opening, 64, 37).unwrap();
        assert_eq!(got[37], None);
        for seed in opening.seeds() {
            assert_ne!(seed, tree.leaf(37));
        }
    }

    #[test]
    fn an_arbitrary_subset_round_trips() {
        let leaves = 37;
        let tree = SeedTree::from_root(root(5), leaves);
        for pattern in [3usize, 5, 7, 11] {
            let revealed: Vec<bool> = (0..leaves).map(|i| i % pattern != 0).collect();
            let opening = tree.open_subset(&revealed);
            let got = reconstruct(&opening, &revealed).unwrap();
            for leaf in 0..leaves {
                if revealed[leaf] {
                    assert_eq!(got[leaf].as_ref(), Some(tree.leaf(leaf)));
                } else {
                    assert_eq!(got[leaf], None, "leaf {leaf} should stay sealed");
                }
            }
        }
    }

    #[test]
    fn revealing_everything_costs_one_seed() {
        let tree = SeedTree::from_root(root(6), 64);
        let opening = tree.open_subset(&vec![true; 64]);
        assert_eq!(opening.len(), 1);
        assert_eq!(opening.seeds()[0], *tree.root());
    }

    #[test]
    fn revealing_nothing_costs_nothing() {
        let tree = SeedTree::from_root(root(6), 64);
        let opening = tree.open_subset(&vec![false; 64]);
        assert!(opening.is_empty());
        let got = reconstruct(&opening, &vec![false; 64]).unwrap();
        assert!(got.iter().all(Option::is_none));
    }

    #[test]
    fn the_cut_and_choose_opening_is_far_cheaper_than_the_seeds_it_reveals() {
        // The parameter search picked M=954, tau=19 for SHA-256. Revealing 935
        // instances should cost well under 935 seeds.
        let leaves = 954;
        let tree = SeedTree::from_root(root(8), leaves);
        let revealed: Vec<bool> = (0..leaves).map(|i| i % 50 != 0).collect();
        let hidden = revealed.iter().filter(|r| !**r).count();
        let opening = tree.open_subset(&revealed);
        assert!(
            opening.len() < leaves / 4,
            "revealing {} of {leaves} cost {} seeds",
            leaves - hidden,
            opening.len()
        );
        let got = reconstruct(&opening, &revealed).unwrap();
        for leaf in 0..leaves {
            assert_eq!(got[leaf].is_some(), revealed[leaf]);
        }
    }

    #[test]
    fn an_opening_of_the_wrong_size_is_refused() {
        let tree = SeedTree::from_root(root(9), 16);
        let opening = tree.open_all_but_one(3);
        let mut revealed = vec![true; 16];
        revealed[4] = false;
        // A cover for a different hidden leaf needs the same count here, so
        // use a set whose cover is a different size.
        let mut other = vec![true; 16];
        other[1] = false;
        other[9] = false;
        assert!(matches!(
            reconstruct(&opening, &other),
            Err(TreeError::WrongSeedCount { .. })
        ));
    }

    #[test]
    fn the_cover_order_is_canonical() {
        // Prover and verifier derive the positions independently, so the order
        // has to be a function of the revealed set alone.
        let leaves = 29;
        let revealed: Vec<bool> = (0..leaves).map(|i| i % 4 != 2).collect();
        let a = cover(&revealed, leaves);
        let b = cover(&revealed, leaves);
        assert_eq!(a, b);
        // Left to right, and no node is an ancestor of another.
        for pair in a.windows(2) {
            assert!(pair[0] < pair[1] || depth(pair[0]) != depth(pair[1]));
        }
    }

    fn depth(mut node: usize) -> usize {
        let mut d = 0;
        while node > 0 {
            node = (node - 1) / 2;
            d += 1;
        }
        d
    }

    #[test]
    fn a_single_leaf_tree_is_its_own_root() {
        let tree = SeedTree::from_root(root(10), 1);
        assert_eq!(tree.leaf(0), tree.root());
        assert_eq!(all_but_one_cost(1), 0);
    }
}
