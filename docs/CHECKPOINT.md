# Checkpoints

One entry per completed phase: what was built, what was measured, and what was
deliberately left out. The last section matters most. A phase that claims to be
finished without a list of what it does not do is a phase whose boundaries were
never thought about.

---

## Phase 0 — Groundwork and the proof-size wall

### Built

**`mih-circuit`** — the boolean circuit IR. A circuit is a flat, topologically
ordered gate list, where wire `i` is by definition the output of gate `i`, so
every operand index is strictly smaller than the gate's own. The builder is the
only way to construct one, which makes that invariant free; `validate()` exists
for later phases, which will build circuits from deserialized data and from the
Phase 5 frontend. Gates are `Input`, `Const`, `Xor`, `And`, `Not`. Constant
folding is eager and local. `evaluate_with_and_trace` returns one bit per AND
gate in gate order, which is the trace Phase 1 needs. Statistics carry gate
counts by kind and multiplicative depth. No dependencies.

**`mih-core`** — transcript, commitments, PRG, encoding. The transcript is a
32-byte state, updated by hashing a tag byte, the old state and length-prefixed
arguments; challenges ratchet the state so the same label cannot yield the same
challenge twice. Commitments are salted SHA-256 with the repetition index and
party index bound in, so a commitment cannot be moved between slots, and are
compared in constant time. The PRG is seeded ChaCha20. The encoder is strict and
canonical: explicit length prefixes, rejection of trailing bytes, rejection of
non-zero padding bits in bit strings.

**`mih-sym`** — SHA-256 and LowMC as circuits, plus GF(2) matrices. SHA-256
covers one compression against the standard IV; additions are ripple-carry at 31
AND gates each, `Ch` and `Maj` are one AND per bit via the standard rewrites, and
rotations and shifts are pure rewiring. LowMC is parameterized over `(n, k, m, r)`
with instances derived reproducibly from a seed, and ships with a native
reference implementation that the circuit is differentially tested against.

**`mih-wall`** — the baseline size model, as arithmetic on circuit statistics
with its own tests.

### Measured

```
circuit                 AND gates  total gates  AND depth    view bits    naive proof
--------------------------------------------------------------------------------------
SHA-256, one block          22296       134671       1604        45104       2.38 MiB
LowMC 128/128/10/20           600       336072         20         1328       91.5 KiB
LowMC 256/256/10/38          1140      2523089         38         2536      156.1 KiB
```

At 128-bit soundness the naive protocol needs 219 repetitions, and a view holds
the witness share plus two bits per AND gate (tape and broadcast). Reproduce with
`cargo bench -p mih-wall`.

The AND counts are pinned as constants and asserted by tests. They should never
move silently: every proof size in this project is linear in them.

Two observations to carry forward. SHA-256 costs 27 times what LowMC L1 costs
despite having *fewer* total gates, because only AND gates are charged. And the
repetition count, not the circuit, is what makes the naive number embarrassing:
219 multiplies everything.

### Verified

- The SHA-256 circuit agrees with `sha2` on the published vectors, on every
  message length from 0 to 55 bytes, and on 200 random messages.
- The LowMC circuit agrees with the native reference at a small parameter set and
  at Picnic L1; the OWF circuit at a fixed plaintext agrees with the full cipher.
- LowMC AND counts are exactly `3 * m * r` and multiplicative depth is exactly
  `r`, at all three parameter sets.
- The transcript resists concatenation ambiguity: absorbing `("ab", "c")` and
  `("a", "bc")` give different challenges. Challenge indices over `{0,1,2}` are
  uniform to within a few percent over 3000 draws.
- Commitments break under a change to any bound field: opening, payload,
  repetition index, party index.
- The encoder round-trips every field kind; the decoder rejects trailing bytes,
  truncated input, oversized length prefixes, and non-canonical bit padding.

### Deliberately not done

- **No proving.** No sharing, no decomposition, no views. That is Phase 1.
- **No seed trees.** They only pay off once there are many repetitions to open
  across, which is Phase 2.
- **No multi-block SHA-256.** One padded block covers messages up to 55 bytes,
  which is enough for a preimage statement. Chaining is gates nobody needs yet.
- **No circuit optimization.** Constant folding is as far as it goes. No common
  subexpression elimination, no AND-count minimization. The IR is a faithful
  representation, not a synthesis tool.
- **No interoperable LowMC instances.** Matrices come from a seeded ChaCha20
  stream rather than the specified Grain LFSR, so instances here do not match
  Picnic or the LowMC reference code.
- **No constant-time guarantees** beyond commitment comparison. Circuit
  evaluation branches on data. It becomes a real concern in Phase 4 and gets a
  review pass there.
- **No criterion.** The Phase 0 deliverable is a size, which is exact. Timings
  are printed as rough single samples and labelled as such.

### Notes for Phase 1

- `evaluate_with_and_trace` already fixes the ordering convention the prover
  needs: AND gates are indexed in gate order, and the tape is indexed the same
  way. Do not invent a second ordering.
- `Transcript::challenge_index` does rejection sampling over `{0, 1, 2}`, which
  is exactly the ZKBoo challenge. It is already tested for uniformity.
- `commit::Position` exists so that the repetition and party index are bound into
  every commitment from the first proof onward, rather than being retrofitted
  after someone notices a view can be relocated.
- The 219 repetitions should be derived in code from the soundness expression,
  not hardcoded. `mih_wall::repetitions` does this and its test checks
  minimality, not just the formula.

---

## Phase 1 — ZKBoo: the (2,3)-decomposition

### Built

Eight modules in `mih-zkboo`, in dependency order, each one commit.

**`params`** — the soundness expression rather than a table. One run has error
2/3, so 219 repetitions buy 128 bits. `Parameters::with_repetitions` refuses a
count that falls short: a proof system that quietly accepts underparameterisation
is worse than one that will not run, because the output still looks like a proof.

**`share`** — three-way additive sharing over GF(2). Any two shares are jointly
uniform; all three reconstruct.

**`decompose`** — the gate rules and two duals. `execute` runs all three parties
in lockstep, which is forced rather than chosen: the AND rule reads the
successor's wire values at the same gate, so no party can be run to completion
alone. `replay` recomputes one party from an opened pair. They live in the same
module because they have to agree about gate ordering, affine-party handling and
tape indexing, and drift between them would produce proofs that fail with nothing
visibly wrong in either half.

**`view`** — what a party saw, and what a seed unlocks. The tape is not stored;
the seed is, and it expands to the tape and then to the commitment opening, in
that order, defined in exactly one place. For SHA-256 that replaces 22,296 bits
of tape with 256 bits of seed per party per repetition.

**`proof`** — the transmittable object, canonically encoded, with every decode
length taken from the circuit the verifier already holds rather than from the
bytes. `check_shape` is separate from verification so a malformed proof and a
false proof are distinguishable; they are entirely different events.

**`prove`** — the move order enforced by the API. `commit` returns a `Committed`,
`respond` consumes it. There is no route to a `Proof` without commitments first,
and one commitment set cannot be answered twice — two challenge vectors against
one set would open all three views, which is the witness.

**`verify`** — four checks. Openings are genuine; the first party's AND outputs
replay; the opened views produce the output shares credited to them; the three
shares reconstruct to the statement. The third view is never opened and never
checked, which is the 1-in-3 gap the repetition count exists to close.

**`simulate`** — the zero-knowledge argument as something that runs. Given the
statement and the challenges but no witness, it produces a transcript that passes
every check a real proof does.

### Measured

A SHA-256 preimage proof at 128-bit soundness, from `ProofShape::encoded_len`:

```
Phase 1 (ZKBoo)        1,321,486 bytes   1.26 MiB
Phase 0 baseline       2,490,468 bytes   2.38 MiB
                                         factor 1.88
```

The whole saving is the seed replacing the tape. ZKBoo halves the naive baseline
without doing anything clever; the clever part is Phase 2.

> **Corrected in Phase 2.** This entry first recorded 1,295,206 bytes and a
> factor of 1.92. That number was computed before the three output shares were
> added to `Round`, which happened later in the same phase when the verifier was
> written and the omission surfaced. The figure was never recomputed, so the
> checkpoint carried a size the code had not produced since.
>
> It went unnoticed because nothing checked it: the number was computed by hand
> from `ProofShape::encoded_len` and pasted in. Phase 2's benchmark now measures
> an actual encoded proof alongside the model, which is what caught it.

### Verified

- End-to-end accept for SHA-256 and LowMC preimages, at every challenge value.
- Negative tests for each of the four checks, each failing with its own error.
- A cheating prover with no witness wins at exactly one challenge in three.
- A simulated transcript verifies, and is statistically alike to a real one in
  the property a broken simulator would most likely violate.

### Two things the tests found

**The affine-party rule was justified wrongly.** The claim in the first draft was
that `NOT` and `Const` *cannot* be applied by every party. At three parties they
can: an odd number of additions over GF(2) is one addition, so both conventions
agree. The real argument is that the single-party convention is the one that
survives an even party count, where applying it everywhere cancels the constant
and the circuit silently computes the wrong function. Phase 3 runs at 16, 64 and
128 parties. The test now checks the claim at 2, 3, 4, 16 and 64 parties instead
of asserting it at three.

**The first soundness experiment was methodologically wrong.** It let the cheater
rebuild its views for each challenge, and the cheater won all three. That says
nothing about the protocol and everything about the experiment: a real cheater
commits once and then faces the challenge. After the fix it still won two in
three, because the test circuit had a single AND gate and a garbage view agrees
by chance half the time. Only with sixteen gates does the experiment measure what
it claims. Both mistakes are recorded in the test comments.

### Deliberately not done

- **Interactive only.** The challenge comes from the verifier. Fiat-Shamir is
  Phase 2, and `draw_challenges` is shaped so that the call site barely changes.
- **Views carry everything.** The input share and the AND outputs are transmitted
  in full. Phase 2 re-derives what it can from seeds and adds seed trees.
- **No proof-size benchmark yet.** The figure above is computed from the
  encoding, not measured on a produced proof. Phase 2 measures both — and the
  first thing that turned up was that this figure had gone stale.
- **Nothing is constant-time.** The prover branches on witness-dependent data
  throughout.

### Notes for Phase 2

- The simulator and the cheating prover are the same algorithm; only the truth of
  the statement differs. Both need the challenge in advance. That equivalence is
  the reason Fiat-Shamir has to bind the commitments before deriving the
  challenge, and it is worth re-reading `simulate`'s module docs before starting.
- `Round` carries all three output shares. When views become partly
  seed-derived, check which of them still need to be transmitted.
- `ProofShape::encoded_len` is the number to report against. It was wrong by
  64 bytes once, because the length prefix around each embedded view was
  forgotten; it is now checked against the actual encoding by a test.

---

## Phase 2 — ZKB++ and non-interactivity

### Built

Seven modules in `mih-zkbpp`, plus the comparison table in `mih-wall`. The crate
is new rather than a rewrite of `mih-zkboo`: keeping ZKBoo alive is what makes
the size table possible, and the two protocols share the decomposition and the
parameters unchanged.

**`share`** — two of the three input shares become `G(k_i)`. The third is the
XOR remainder, depends on the witness, and is the only one that can ever need
sending. It is opened by two challenges out of three, so the expected cost is
two thirds of one share per repetition instead of three whole ones.

**`view`** — what travels and what is rebuilt. Three of the six published
optimisations live here: only the sealed commitment is sent, no output shares
are sent, and the first opened view's AND outputs are replayed rather than
received.

**`challenge`** — Fiat-Shamir over the statement, the circuit shape, and every
repetition's three commitments and three output shares. The transmitted form is
deliberately not hashed: it determines the commitments, and those are bound.

**`proof`** — the compact object, a canonical encoding, and a per-component size
breakdown that is asserted to equal the encoded length.

**`prove`** — one call. Phase 1 enforced the move order in the type system;
here it is arithmetic, since the challenge is a function of the commitments.
Every repetition is run before any challenge exists, because repetition 0's
challenge depends on repetition 218's commitments.

**`verify`** — four checks collapsed into one.

### Measured

```
SHA-256, one block (22296 AND gates, 512 input bits)
construction            modelled      measured         bytes    vs naive
naive MPCitH             2.49 MB             -       2490468       1.00x
ZKBoo (Phase 1)          1.32 MB       1.32 MB       1321486       1.88x
ZKB++ (Phase 2)         644.1 KB      644.0 KB        643975       3.87x

LowMC 128/128/10/20 (600 AND gates, 128 input bits)
construction            modelled      measured         bytes    vs naive
naive MPCitH             93.7 KB             -         93732       1.00x
ZKBoo (Phase 1)         102.1 KB      102.1 KB        102078       0.92x
ZKB++ (Phase 2)          43.2 KB       43.4 KB         43407       2.16x
```

ZKB++ against ZKBoo on SHA-256 is a factor of 2.05, against the paper's
"factor of two". Prove 202 ms, verify 132 ms, single samples.

Where the bytes go, for the SHA-256 proof:

```
AND outputs    610353   94.8%
seeds           14016    2.2%
auxiliary        9216    1.4%
commitments      7008    1.1%
framing          3123    0.5%
challenges        219    0.0%
statement          40    0.0%
```

### Reconciled against the paper

The published figures are about 1287 KB for ZKBoo and about 618 KB for ZKB++ on
a SHA-256 preimage at this level. Our construction matches their size formula
term by term:

```
commitments   219 x 32                   =   7008
seeds         219 x 64                   =  14016
auxiliary     realised                   =   9216
AND outputs   219 x ceil(22296/8)        = 610353
challenges    219 x log2(3) bits         =     43
                                           -------
                                            640636
```

Our 643975 is that plus 3123 bytes of framing, plus 176 bytes for encoding each
challenge in a byte rather than in log2(3) bits, plus 40 bytes of statement that
the formula does not carry. Nothing is missing and nothing is counted twice.

Four percent remain against their headline 618 KB. Since the formula reconciles
exactly, the difference is in what is being counted rather than in the
construction — most likely a slightly lower AND count for their SHA-256 circuit,
which would need their circuit to check and is recorded here as unverified
rather than explained away.

### Two findings from the table

**ZKBoo is larger than the naive baseline for LowMC.** 102 KB against 94 KB.
Not a bug in either: the naive model is deliberately generous, assuming perfect
bit packing and charging nothing for framing, while ZKBoo pays real length
prefixes, three commitments and three output shares per repetition. On a circuit
with 600 AND gates that overhead outweighs the tape it saves. The comparison is
only meaningful where the AND term dominates, which for SHA-256 it does and for
LowMC it does not.

**The Phase 1 figure in this document was stale**, and the measured column is
what caught it. See the correction above.

### Deliberately not done

- **No seed trees.** Our roadmap put them in this phase and that was wrong: they
  are not among the six ZKB++ optimisations, and at three parties with two
  opened a tree over the seeds saves nothing. They belong to Phase 3, where one
  party out of many stays sealed.
- **No Unruh transform.** Fiat-Shamir gives a proof in the random oracle model
  and nothing more. Against a quantum adversary the model to want is the QROM,
  and the transform with a QROM proof costs roughly 1.6x to 2x after the
  authors' optimisations. Recorded as a known gap, not a solved problem: these
  proofs are built from symmetric primitives that would survive a quantum
  adversary and carry a security argument that would not.
- **Challenges are a byte each.** Packing them at log2(3) bits would save 176
  bytes out of 644 KB, or 0.03%. Not worth the code.
- **Nothing is constant-time.**

### Notes for Phase 3

- 95% of a ZKB++ proof is the AND outputs of one opened view, and the remaining
  5% is spread across four components. Making a repetition cheaper is finished
  as a direction; making repetitions fewer is the only one left.
- `VerifyError::ChallengeMismatch` carries a repetition index that is *not* the
  location of the fault. The challenges are one hash over every repetition, so
  damage anywhere moves all of them.
- The seed expansion is positional and word-aligned: tape, then opening, then
  share, advancing in 32-bit words. Phase 3 adds more to unlock from one seed
  and will need to extend that layout rather than reorder it.

---

## Phase 3 — KKW, preprocessing and cut-and-choose

### Built

- `mih-kkw/params`: the soundness expression
  `max over k of C(k, M-tau) / (C(M, M-tau) * N^(k-M+tau))`, evaluated in
  logarithms over a cached table of log-factorials; `minimal_online`, which
  finds the smallest sufficient `tau`; a size model; and a search that
  enumerates `(N, M, tau)` and reports the smallest estimate at a given
  security level.
- `mih-kkw/tree`: seed trees over a binary heap of `2 * leaves - 1` nodes, with
  `open_all_but_one` for the party trees and `open_subset` for the
  cut-and-choose tree. Expansion binds the node's position, so a seed cannot be
  replayed at another place in the tree. An opening carries bare seeds and no
  positions; the verifier recomputes the cover.
- `mih-kkw/preprocess`: per-party mask and product shares derived from a seed,
  the `aux` correction bits that make the last party's shares consistent, and
  `check`, which recomputes `aux` for an opened instance and reports the gate it
  disagrees at.
- `mih-kkw/online`: the masked-value online phase. `run` executes all `N`
  parties, `replay` reconstructs from the `N - 1` opened ones plus the sealed
  party's broadcast bits, and `unmask_output` recovers the statement.
- `mih-kkw/instance`: per-party commitments with the last party's `aux` folded
  into its payload, separate online commitments, the fold to an instance
  commitment, and `rebuild`, which reconstructs an instance from an opening.
- `mih-kkw/proof`: proof structure, encoding, the Fiat-Shamir challenge, and a
  per-component size breakdown asserted equal to the encoded length.
- `mih-kkw/prove` and `mih-kkw/verify`: the prover and the verifier.
- `mih-wall`: the size table now has four rows.

109 tests in `mih-kkw`.

### Measured

The table, from `cargo bench -p mih-wall`, with parameters searched per circuit
at 128-bit soundness:

```
SHA-256, one block (22296 AND gates)
construction            modelled      measured    vs naive
naive MPCitH             2.49 MB             -       1.00x
ZKBoo (Phase 1)          1.32 MB       1.32 MB       1.88x
ZKB++ (Phase 2)         644.1 KB      644.0 KB       3.87x
KKW (Phase 3)           201.5 KB      203.3 KB      12.25x
  N = 16, M = 512, tau = 32, 128.0 bits

LowMC 128/128/10/20 (600 AND gates)
naive MPCitH             93.7 KB             -       1.00x
ZKBoo (Phase 1)         102.1 KB      102.1 KB       0.92x
ZKB++ (Phase 2)          43.2 KB       43.4 KB       2.16x
KKW (Phase 3)            23.3 KB       24.6 KB       3.81x
  N = 16, M = 172, tau = 44, 128.2 bits
```

Where a KKW SHA-256 proof's bytes go:

```
component                  bytes    share
sealed broadcasts          89184    43.5%
aux                        86397    42.1%
opened online commits      15360     7.5%
party trees                 4096     2.0%
cut-and-choose tree         3360     1.6%
masked inputs               2048     1.0%
sealed commitments          2048     1.0%
sealed output shares        1024     0.5%
framing                     1328     0.6%
challenge                    256     0.1%
statement                     40     0.0%
```

Rough prover timings on SHA-256, single samples: 0.9 s at `N = 4, M = 218`,
4.0 s at `N = 16, M = 352`, 10.5 s at `N = 32, M = 462`. The verifier is about
a third of that throughout. The cost is the cut-and-choose, and it falls on the
prover twice over: all `M` preprocessing instances, and all `M` online
executions as well.

### Verified

- The soundness expression reproduces all six published parameter sets —
  `(4, 218, 65)`, `(8, 252, 44)`, `(16, 352, 33)`, `(32, 462, 27)`,
  `(64, 631, 23)`, `(128, 916, 20)` — at 128.0 to 128.1 bits, each minimal in
  `tau`, each with its worst `k` strictly inside the range.
- The search, pointed at LowMC with `N = 64`, returns `M = 631, tau = 23`:
  the paper's own set for that party count, arrived at from the size model
  rather than looked up.
- Honest proofs verify. Tampering with the masked input, a broadcast bit, an
  `aux` bit, a commitment, an opened seed, a tree node, the statement or any
  index in the proof is rejected, each by the check it belongs to.
- An instance whose `aux` is wrong is reported with the gate it fails at — the
  one error in three phases that points at a location, because `aux` is checked
  per gate against a recomputation rather than through a hash.

### Three things the tests found

**The parameter search was choosing `tau` by binary search over a curve that is
not monotone.** Soundness in `tau` rises to a peak near `M/2` and then falls
back to nothing at `tau = M`, where nothing is opened and a prover who botched
every preprocessing instance wins outright. The monotonicity test that gave
confidence swept `tau` only to 40, entirely inside the rising part. Replaced
with a linear scan, and the curve's actual shape is now three tests: it rises
then falls, `tau = M` proves nothing, and the sufficient range is an interval —
for `N = 16, M = 352` it is `[33, 326]`.

**The size model was missing a term, and a measurement found it.** The
verifier never receives the opened instances' masked inputs, so it cannot
recompute their online commitments, so those `M - tau` commitments travel in the
proof. That is 7.5% of a SHA-256 proof and it grows with `M` while every other
term shrinks, which is exactly the shape that moves an optimum. Until it was
added the search recommended a larger `M` than the encoding liked.

**A KKW proof's size is not fixed by its parameters.** The last party's `aux`
travels only in the runs that do not seal that party, so the count of `aux`
blocks is a draw around `tau * (N - 1) / N`, each block one bit per AND gate.
Across seven seeds at `N = 16, M = 352` the measured size ran from 199,958 to
208,375 bytes — a spread wider than the gap to the neighbouring parameter sets.
A single measurement of one set against another orders them by nothing. The
model estimates the mean and says so.

### A design error the paper caught

The first version of the proof structure derived the challenge from the
preprocessing commitments and the masked outputs, drew the cut-and-choose
subset, and only then ran the online phase for the `tau` chosen instances. That
is the interactive protocol with the rounds collapsed in the wrong order: in the
non-interactive form both the opened set and the sealed parties come out of a
single hash, which means every online transcript has to be fixed before the
challenge exists. The prover therefore runs the online phase for all `M`
instances and commits to each, and the `M - tau` that end up opened have their
online commitments sent so the verifier can bind them too. Found by reading
Figure 2 after the module was written, which is later than it should have been.

### Deliberately not done

- **No Unruh transform**, as in Phase 2, and now with one more reason: the
  challenge is a single hash over `2M` commitments, so a QROM treatment would
  have to cover the cut-and-choose as well.
- **Nothing is constant-time**, including the mask derivation, which is
  witness-dependent in the online phase.
- **No multithreading.** The `M` instances are embarrassingly parallel and the
  prover is seconds long because of them. Left serial: it is a dependency and a
  source of nondeterminism in exchange for a constant factor, and the point here
  is proof size.
- **The size model omits framing.** About 0.6% of a proof, and keeping it out
  is what keeps the modelled and measured columns independent.

### Notes for Phase 4

- Parameters are per circuit. LowMC at `N = 64` wants `M = 631, tau = 23`,
  SHA-256 at `N = 16` wants `M = 512, tau = 32`, and the signature scheme
  should search rather than inherit a constant.
- The prover's cost is `N * M` twice over. A signature that takes four seconds
  to produce is not a signature, so Phase 4 either moves down to `N = 4` and
  accepts 340 KB, or parallelises, or both. This is the first phase where the
  timing column stops being a footnote.
- `aux` and the sealed broadcasts are 85% of the proof and both are one bit per
  AND gate per online run. LowMC's 600 AND gates against SHA-256's 22,296 is
  the whole argument for Phase 4's choice of one-way function, and it is now
  measured rather than asserted.
- The seed layout gained a second opening value per party (preprocessing and
  online commitments open separately). Phase 4 adds a salt and must extend that
  layout at the end rather than reorder it.
