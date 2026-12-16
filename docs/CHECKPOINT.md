# Checkpoints

One entry per completed phase: what was built, what was measured, and what was
deliberately left out. The last section matters most. A phase that claims to be
finished without a list of what it does not do is a phase whose boundaries were
never thought about.

---

## Phase 0: Groundwork and the proof-size wall

### Built

**`mih-circuit`**: the boolean circuit IR. A circuit is a flat, topologically
ordered gate list, where wire `i` is by definition the output of gate `i`, so
every operand index is strictly smaller than the gate's own. The builder is the
only way to construct one, which makes that invariant free; `validate()` exists
for later phases, which will build circuits from deserialized data and from the
Phase 5 frontend. Gates are `Input`, `Const`, `Xor`, `And`, `Not`. Constant
folding is eager and local. `evaluate_with_and_trace` returns one bit per AND
gate in gate order, which is the trace Phase 1 needs. Statistics carry gate
counts by kind and multiplicative depth. No dependencies.

**`mih-core`**: transcript, commitments, PRG, encoding. The transcript is a
32-byte state, updated by hashing a tag byte, the old state and length-prefixed
arguments; challenges ratchet the state so the same label cannot yield the same
challenge twice. Commitments are salted SHA-256 with the repetition index and
party index bound in, so a commitment cannot be moved between slots, and are
compared in constant time. The PRG is seeded ChaCha20. The encoder is strict and
canonical: explicit length prefixes, rejection of trailing bytes, rejection of
non-zero padding bits in bit strings.

**`mih-sym`**: SHA-256 and LowMC as circuits, plus GF(2) matrices. SHA-256
covers one compression against the standard IV; additions are ripple-carry at 31
AND gates each, `Ch` and `Maj` are one AND per bit via the standard rewrites, and
rotations and shifts are pure rewiring. LowMC is parameterized over `(n, k, m, r)`
with instances derived reproducibly from a seed, and ships with a native
reference implementation that the circuit is differentially tested against.

**`mih-wall`**: the baseline size model, as arithmetic on circuit statistics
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

## Phase 1: ZKBoo and the (2,3)-decomposition

### Built

Eight modules in `mih-zkboo`, in dependency order, each one commit.

**`params`**: the soundness expression rather than a table. One run has error
2/3, so 219 repetitions buy 128 bits. `Parameters::with_repetitions` refuses a
count that falls short: a proof system that quietly accepts underparameterisation
is worse than one that will not run, because the output still looks like a proof.

**`share`**: three-way additive sharing over GF(2). Any two shares are jointly
uniform; all three reconstruct.

**`decompose`**: the gate rules and two duals. `execute` runs all three parties
in lockstep, which is forced rather than chosen: the AND rule reads the
successor's wire values at the same gate, so no party can be run to completion
alone. `replay` recomputes one party from an opened pair. They live in the same
module because they have to agree about gate ordering, affine-party handling and
tape indexing, and drift between them would produce proofs that fail with nothing
visibly wrong in either half.

**`view`**: what a party saw, and what a seed unlocks. The tape is not stored;
the seed is, and it expands to the tape and then to the commitment opening, in
that order, defined in exactly one place. For SHA-256 that replaces 22,296 bits
of tape with 256 bits of seed per party per repetition.

**`proof`**: the transmittable object, canonically encoded, with every decode
length taken from the circuit the verifier already holds rather than from the
bytes. `check_shape` is separate from verification so a malformed proof and a
false proof are distinguishable; they are entirely different events.

**`prove`**: the move order enforced by the API. `commit` returns a `Committed`,
`respond` consumes it. There is no route to a `Proof` without commitments first,
and one commitment set can't be answered twice: two challenge vectors against
one set would open all three views, which is the witness.

**`verify`**: four checks. Openings are genuine; the first party's AND outputs
replay; the opened views produce the output shares credited to them; the three
shares reconstruct to the statement. The third view is never opened and never
checked, which is the 1-in-3 gap the repetition count exists to close.

**`simulate`**: the zero-knowledge argument as something that runs. Given the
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
  encoding, not measured on a produced proof. Phase 2 measures both, and the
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

## Phase 2: ZKB++ and non-interactivity

### Built

Seven modules in `mih-zkbpp`, plus the comparison table in `mih-wall`. The crate
is new rather than a rewrite of `mih-zkboo`: keeping ZKBoo alive is what makes
the size table possible, and the two protocols share the decomposition and the
parameters unchanged.

**`share`**: two of the three input shares become `G(k_i)`. The third is the
XOR remainder, depends on the witness, and is the only one that can ever need
sending. It is opened by two challenges out of three, so the expected cost is
two thirds of one share per repetition instead of three whole ones.

**`view`**: what travels and what is rebuilt. Three of the six published
optimisations live here: only the sealed commitment is sent, no output shares
are sent, and the first opened view's AND outputs are replayed rather than
received.

**`challenge`**: Fiat-Shamir over the statement, the circuit shape, and every
repetition's three commitments and three output shares. The transmitted form is
deliberately not hashed: it determines the commitments, and those are bound.

**`proof`**: the compact object, a canonical encoding, and a per-component size
breakdown that is asserted to equal the encoded length.

**`prove`**: one call. Phase 1 enforced the move order in the type system;
here it is arithmetic, since the challenge is a function of the commitments.
Every repetition is run before any challenge exists, because repetition 0's
challenge depends on repetition 218's commitments.

**`verify`**: four checks collapsed into one.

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
construction, most likely a slightly lower AND count for their SHA-256 circuit,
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

## Phase 3: KKW, preprocessing and cut-and-choose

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

- The soundness expression reproduces all six published parameter sets,
  `(4, 218, 65)`, `(8, 252, 44)`, `(16, 352, 33)`, `(32, 462, 27)`,
  `(64, 631, 23)` and `(128, 916, 20)`, at 128.0 to 128.1 bits, each minimal in
  `tau`, each with its worst `k` strictly inside the range.
- The search, pointed at LowMC with `N = 64`, returns `M = 631, tau = 23`:
  the paper's own set for that party count, arrived at from the size model
  rather than looked up.
- Honest proofs verify. Tampering with the masked input, a broadcast bit, an
  `aux` bit, a commitment, an opened seed, a tree node, the statement or any
  index in the proof is rejected, each by the check it belongs to.
- An instance whose `aux` is wrong is reported with the gate it fails at, and the
  one error in three phases that points at a location, because `aux` is checked
  per gate against a recomputation rather than through a hash.

### Three things the tests found

**The parameter search was choosing `tau` by binary search over a curve that is
not monotone.** Soundness in `tau` rises to a peak near `M/2` and then falls
back to nothing at `tau = M`, where nothing is opened and a prover who botched
every preprocessing instance wins outright. The monotonicity test that gave
confidence swept `tau` only to 40, entirely inside the rising part. Replaced
with a linear scan, and the curve's actual shape is now three tests: it rises
then falls, `tau = M` proves nothing, and the sufficient range is an interval,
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
208,375 bytes, a spread wider than the gap to the neighbouring parameter sets.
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

---

## Phase 4: A signature scheme

### Built

- `mih-sig/params`: parameter sets per security level, with `(M, tau)` searched
  against the real circuit rather than hard-coded, and the party-count choice
  argued from measurements instead of inherited from Phase 3's SHA-256 curve.
- `mih-sig/keys`: key generation, deterministic and from a PRG; `SecretKey`
  without `PartialEq`, `Hash` or `Display`, with a constant-time comparison and
  a `Debug` that prints the width and not the bits; canonical encodings with a
  fixed level tag.
- `mih-sig/binding`: the message, the salt, the public key and the level,
  hashed into the 32 bytes the challenge absorbs.
- `mih-sig/signature`: the signature type, its canonical encoding, and a size
  breakdown that separates what this crate adds from what it inherits.
- `mih-sig/sign`: a reusable `Scheme`, randomised and deterministic signing,
  and signing with a caller-chosen salt for the vectors.
- `mih-sig/verify`: verification, with specific rejection reasons and the
  argument for why specific is safe here.
- `mih-sig/kat`: three frozen signatures at the real L1 parameters, with a
  generator example for regenerating them deliberately.
- `mih-sig/timing`: the constant-time review, as seven numbered findings.
- `mih-kkw`: `derive_in_context`, `prove_in_context` and `verify_in_context`.
  The existing entry points delegate with an empty context, so no Phase 1 to 3
  call site changed.

56 tests in `mih-sig`, 383 across the workspace.

### Measured

From `cargo bench -p mih-sig`, LowMC 128/128/10/20 at 128 bits, `(M, tau)`
searched per party count:

```
    N     M  tau    modelled    measured       sign     verify
    4   206   66       28045       29540      0.97s      0.38s
    8   187   49       23941       25613      1.55s      0.58s
   16   172   44       23299       24686      2.43s      0.64s
   32   240   33       23196       24231      6.92s      1.19s
```

Where a signature's bytes go, at `N = 8`:

```
             party trees      4704    18.6%
   opened online commits      4416    17.4%
       sealed broadcasts      3675    14.5%
                     aux      3150    12.4%
      sealed commitments      3136    12.4%
     cut-and-choose tree      2272     9.0%
                 framing      1977     7.8%
           masked inputs       784     3.1%
    sealed output shares       784     3.1%
               challenge       392     1.5%
                    salt        32     0.1%
               statement        24     0.1%
               level tag         1     0.0%
                   total     25347
```

A public key is 25 bytes; a signing key is the 128-bit LowMC key. Binding a
message to a proof (the salt and the level tag) costs 33 bytes, 0.13%.

Against the published scheme this follows: Picnic3-L1 is about 12.5 KB, so this
is 2.03x its size. Picnic3 reached a similar party-count conclusion from the
other direction, `N = 16` where its predecessor used `N = 64`.

### Verified

- Sign and verify round-trip over a message corpus: empty, one byte, lengths
  either side of the hash's block boundary, non-ASCII, and 1000 bytes.
- The corpus checked crosswise: no signature in it verifies under any other
  message in it.
- Tamper tests on the message, the salt, the public key, and every byte of the
  signature: 150 positions sampled across the encoding, none of them free.
- Truncated, extended, relabelled and malformed encodings rejected, with an
  encoding error distinguishable from a proof failure.
- Known-answer vectors at the real L1 parameters, including the parameter set
  itself, so a search that starts returning something else fails readably.
- Deterministic signing is reproducible, and separates messages from each other
  and keys from each other.

### Three things the tests found

**The verifier catches a rewritten statement before the challenge does.** The
forgery test takes a real signature, points it at a victim's public key and
rewrites the statement bytes inside the proof to match. The expectation was a
challenge mismatch. What actually fires is `OutputMismatch`, from the replay:
the online instances produce the image the forger's key really maps to, which
is no longer the statement. The challenge would have caught it a step later.
That's a second case, after Phase 3's measurement over broadcast flips, where
only one of the two checks fires, and it is the one that names an instance.

The test now decodes the rewritten signature and asserts the statement really
did change before checking the rejection. Without that, a mistaken byte offset
would have made it a test that flips bytes in the middle of a proof and says
nothing about statements.

**A signature's size has two variable components, not one.** Phase 3 found that
`aux` travels only in the online runs that do not seal the last party and
attributed the whole measured spread to it. The three known-answer vectors span
128 bytes, which is not a multiple of the 75-byte `aux` block. Measuring the
components found the cut-and-choose tree moving too: its cover is minimal for
the subset the challenge picked, and how many nodes that takes depends on
*which* instances were picked, not only how many. The vectors separate the two
effects cleanly: vector 2 differs from vector 1 in `aux` alone, vector 3 from
vector 2 in the tree alone. Phase 3's documentation and its spread test are
corrected; that test had been passing by luck.

**The size optimum in the party count is interior for LowMC.** For SHA-256 the
estimate falls monotonically to the search bound, so a scheme written against
Phase 3's curve would take the largest party count it could afford. LowMC's
curve turns: at 600 AND gates the terms growing with `M` outweigh the
per-execution saving, and `N = 64` is worse than `N = 32`. The parameter choice
is a search against the circuit for that reason.

### The constant-time review

Seven findings, in `mih-sig::timing`. The signing path has no branch on secret
data at the Rust level, since `&` on `bool` doesn't short-circuit, LowMC's S-box is
the same, and `mul_vec` filters on the matrix's public bits while only indexing
the secret vector. What the review found instead:

1. **Nothing is wiped.** No secret in this crate or the three below it is zeroed
   on drop. Unfixed, and the largest piece of work this project would need
   before any of it could be taken seriously.
2. **Branch-freedom holds in the source, not demonstrably in the binary.** Rust
   promises no timing behaviour for `bool` arithmetic and nothing here stops
   LLVM from compiling `a & b` into a branch. Checking would need the generated
   assembly, which was not done.
3. **Secrets are stored one bit per byte**, which is both the performance
   problem and a large surface for finding 1.
4. `SecretKey::ct_eq` is constant time and allocates two unwiped copies of the
   key getting there, which is finding 1 eating its own fix.
5. The expensive key-membership check is a `debug_assert`, verified by a test
   that would notice it becoming an `assert`.
6. No error path in signing depends on a key's contents.
7. Deterministic signing concentrates the risk: the per-signature seed is a hash
   of the signing key, with no fault countermeasures.

No timing measurements were taken, deliberately: finding 1 is irrelevant to
timing, finding 2 needs assembly rather than a stopwatch, and a noisy
measurement that showed nothing would have been read as evidence of safety.

### Deliberately not done

- **No bitslicing.** Signing takes 1.55 seconds, almost all of it walking
  LowMC's 335,844 gates once per party per instance. Real implementations
  bitslice the linear layers into word-wide matrix products and spend nothing on
  the XOR gates. It is the obvious next engineering step and it is a
  circuit-evaluator problem, not a protocol one.
- **No multithreading**, as in Phase 3. The `M` instances remain embarrassingly
  parallel and the prover remains serial.
- **L5 is defined and arithmetically tested but not exercised.** One signature
  measured 34.3 seconds to produce over a circuit of 2,522,243 gates.
- **No zeroization**, per finding 1.
- **No interoperability.** The LowMC matrices come from a published seed rather
  than published constants, which keeps them reproducible without carrying
  hundreds of kilobytes in the repository and means this scheme interoperates
  with nothing.

### Notes for Phase 5

- The first term to look at is 4,416 bytes of online commitments for the opened
  instances, 17% of the signature. They are sent because the verifier cannot
  recompute them without those instances' masked inputs. Whether that is
  necessary is the clearest open question this phase leaves.
- Party trees are now the single largest term at 18.6%, ahead of the broadcasts
  that dominated every earlier phase. The AND count stopped being the whole
  story somewhere between Phase 3 and here.
- The context parameter in `mih-kkw` is the hook a typed frontend would use to
  bind whatever it needs to bind. It takes opaque bytes and will not need
  changing.
- Signing time is now a first-class number. Phase 5 should not report a size
  without one beside it.

---

## Phase 5: A typed frontend for decompositions

### Built

- `mih-lang/leak`: party markers, dependency sets over the three shares, and
  the visibility rule as three `impl` blocks, one per party, no blanket impl,
  no escape hatch. Carries `#[diagnostic::on_unimplemented]`, so a violation
  reports the violated property rather than a missing trait.
- `mih-lang/budget`: the KKW soundness bound evaluated during compilation,
  including a `const fn` base-two logarithm, because no transcendental in the
  standard library is `const`.
- `mih-lang/wire`: typed wires branded to their program by an invariant
  lifetime, and bundles carrying their width as a const generic.
- `mih-lang/rules`: the (2,3) AND rule, written once in a macro and
  instantiated for each party, with its leakage obligation discharged at the one
  checked exit.
- `mih-lang/derive`: the circuit walk that applies the rules, producing the
  three parties' views.
- `mih-lang/programs`: SHA-256 and LowMC through the frontend.
- `mih-lang/identity`: byte-identity carried out to proofs and a signature.
- `mih-lang/limits`: what the type system proves and what it does not.
- `tests/compile-fail/`: seven programs that must not compile, each paired with
  the error it must produce.

57 tests in `mih-lang`, 444 across the workspace, plus the compile-fail suite.

### Recorded after the fact: the debug profile

This section was written during Phase 6, because the finding arrived after the
Phase 5 pull request had already merged and the correction was deferred rather
than rushed.

`cargo test` without `--release` panicked in
`mih-kkw/src/online.rs`: `parties as u8 + byte` overflows at 16 parties and byte
`0xff`. Release builds turn overflow checks off, and for the first five phases
every test run in this project used `--release`, so a `u8` addition in a test
helper had been wrapping silently since Phase 3.

The fix is `wrapping_add` at five sites, which is what the code meant all along.
The interesting part is the class rather than the bug. One arithmetic class had
been invisible by construction for five phases, in a project whose whole subject
is arithmetic. Running the entire workspace in debug found exactly one failure,
so the blast radius was small, but nothing about the testing discipline
guaranteed that. Debug runs about ten times slower (`mih-sig` takes 194 seconds
against 17, `mih-lang` 51 against 9) and the README now asks for both profiles.

### Verified

- **The typed circuits are the hand-written ones gate for gate.** SHA-256 at
  134,671 gates and LowMC at PICNIC_L1 at 8,243, compared position by position.
- **A signature built over the typed circuit reproduces Phase 4's frozen
  vectors.** This is the test worth having: the vectors were written down a
  phase ago, by digest, and cannot have been written to match a frontend that
  did not exist. Everything else here compares two things built in the same run.
- KKW and ZKB++ proofs over the typed circuits are byte-identical to those over
  the hand-written ones, and each verifies against the other's circuit.
- The derived decomposition agrees with `mih_zkboo::decompose::execute` bit for
  bit, exhaustively over a mixed circuit, and once at LowMC's full size.
- The typed AND rule agrees with Phase 1's over all 64 input combinations, and
  the three parties' broadcasts reconstruct the product over all 512.
- The compile-time budget agrees with Phase 3's runtime implementation on all
  six published parameter sets and on a grid of over a hundred other
  combinations.
- The `const fn` logarithm agrees with `f64::log2` to twelve digits across nine
  orders of magnitude, and on subnormals.

### Four things the compiler found that review had not

**An algebraically correct reformulation is a different circuit.** The typed
`majority` was written as `((a^b) & (c^b)) ^ b`, which computes majority
correctly. The builder's is `((a^c) & (b^c)) ^ c`. Same function, different
gates in different positions, and SHA-256 came out 2,308 gates short. `choose`
had the AND's operands the other way round, which is also a different gate.
Byte-identity is not preserved by algebraic equivalence, and that is the whole
reason this phase's hardest requirement is worth having.

**LowMC's round constant and round key do not commute, for the encoder.** The
first draft applied the constant first, as a constant wire XOR-ed in. The
hand-written version XORs the key first and turns a set constant bit into a
`not` directly. Both are the same circuit algebraically; the builder folds
`xor(x, true)` into `not(x)`, so one order emits `Not` then `Xor` and the other
the reverse. Found at gate 3,455 of 8,243.

**`Bits::rotate_right` indexes the other way from SHA-256's words.** The generic
bundle is least-significant-bit first; a SHA-256 word is most-significant-bit
first, which is how the standard is written. Using the generic helper would have
built a circuit that compiles, evaluates, and rotates in the wrong direction.
The word helpers are their own for that reason and the convention clash is a
test.

**A snapshot of rustc's prose is not a test.** The suite had an eighth case,
for the program brand, and it failed on a second machine immediately: one
toolchain renders the borrow-check note as "`p` is a reference that is only
valid in the closure body" and another as "`p` is only valid in the closure
body". Same error, same line, same reason.

The brand is an invariant lifetime, so there is no `on_unimplemented` hook and
no way for this crate to phrase the message. The case was removed, the brand is
tested positively in `wire`, and `limits` records it as a gap. The distinction
that matters is which checks the project can speak for: the four leakage cases
carry this crate's own text, the two budget cases carry its panic string, and
the width case's content is its own type names. Those are snapshot-stable in a
way a borrow-check error is not.

**The budget's obligation does not fire under `cargo check`.** The
compile-fail suite found this, not reasoning about it. `Proves::CHECK` is an
associated constant of a generic impl, so it is evaluated at monomorphisation,
and a metadata-only build never gets there. `trybuild` builds that way, and so
does anyone who runs `cargo check` and says "it compiles". The fix is
`require_soundness!`, which expands to a concrete `const` item; concrete const
items are evaluated during type checking. The generic function is kept for
generic contexts with the limitation written on it.

### The design decision that took a false start

The leakage obligation is on *emission*, not on construction.

A prover knows everything: it holds all three shares and all three tapes, and
`execute` runs all three parties in one pass. So "party `i` may not compute from
share `i + 2`" is false about the implementation and would have made the prover
untypable. Putting the bound on construction also let a leak through anywhere a
value was built in two steps.

The obligation belongs on what enters a view, because a view is what gets
committed and possibly opened, and it is therefore the only place leakage can
happen. That makes the prover typable and the leak impossible, through that
door. `limits` is explicit that there are others.

### What the type system does not prove

Stated in full in `mih-lang/limits`, with runnable demonstrations. The three
largest:

- **`Local::peek` bypasses the obligation entirely**, and has to, because the
  prover reads its own results. The guarantee is about one door.
- **The type records which party's tape a value came from, not that the tape is
  random.** A rule with a constant tape types perfectly and reveals the witness.
- **Well-typed is not zero-knowledge.** The typing rule is a necessary condition
  extracted from the simulation argument, not the argument itself.

Phase 4's constant-time findings stand unchanged. A well-typed decomposition
compiled into a binary that leaks through timing is well-typed and leaking.

### Deliberately not done

- **No optimising frontend, ever.** An optimisation that changed the gate order
  would change every proof the project has produced, and `mih-sig`'s vectors
  would catch it. The IR's folding set is Phase 0's, inherited unchanged, and
  `wire` tests that this layer adds nothing to it.
- **The prover was not retargeted.** It consumes a `Circuit`, which is what the
  frontend produces, so there was nothing to retarget. `derive` is an
  alternative to Phase 1's walk, checked against it, and not a replacement for
  it.
- **`mih-lang/derive` depends on `mih-zkboo`**, which points the wrong way. It
  imports Phase 1's affine-party convention rather than declaring it again,
  because a second declaration of a constant that must agree with the first is
  worse. The right fix is moving the convention below both; deferred.
- **No parsed DSL.** The frontend is embedded in Rust, because the roadmap asks
  for `tests/compile-fail/` and "does not compile", and that means rustc.

### Notes for Phase 6

- The leakage rule is specific to the (2,3)-decomposition. Phase 3's `N`-party
  preprocessing has a different rule, since the sealed party is chosen per instance,
  and nothing here types it. A modern variant will need its own.
- `derive` and `mih_zkboo::decompose::execute` now both exist and agree. One of
  them should go, and the argument for keeping the typed one is the compile-fail
  suite rather than anything about its output.
- The writeup should lead with the gap statement in `limits`. The mechanised
  arguments are the smaller half of what this phase has to say.

---

## Phase 6: SDitH, syndrome decoding in the head

### What is there

- `mih-sd/field`: GF(256) with the Rijndael modulus, and GF(2^32) as a degree-4
  extension of it. The extension is where the identity gets checked.
- `mih-sd/poly`: polynomial arithmetic over either field, with division that
  returns its remainder rather than hiding it, Lagrange interpolation, and
  evaluation of a base-field polynomial at an extension point.
- `mih-sd/instance`: the syndrome decoding instance. `H` in standard form,
  key generation, regular weight across splits, and a secret key whose `Debug`
  prints its shape and not the witness.
- `mih-sd/encode`: the reduction. Witness to `S`, `Q`, `P`, with the weight bound
  enforced here and nowhere later.
- `mih-sd/share`: additive sharing over both fields.
- `mih-sd/mpc`: the masked multiplication check, one Beaver triple per point.
- `mih-sd/params`: the false-positive rate and the Kales-Zaverucha forgery bound.
- `mih-sd/proof`: the five-round structure, two Fiat-Shamir challenges, canonical
  encoding, and a size breakdown that has to add up to the encoded length.
- `mih-sd/prove` and `mih-sd/verify`: the prover, the party machinery the verifier
  re-runs, and a deliberately cheating prover used to measure soundness.
- `mih-sd/sizes`: the comparison table, computed on this side and sourced on the
  other.
- `tests/category_one.rs`: the published parameters, end to end, through the bytes.

117 tests in `mih-sd`, 561 across the workspace.

### Verified

- **The false-positive rate reproduces the published table.** The derivation here
  gives `p = ((m + w)/|K|)^t`, which at `m = 230`, `w = 79`, `t = 3` and
  `|K| = 2^32` is `(309/2^32)^3 = 2^-71.2`. The specification's Category 1
  hypercube row prints `2^-71.2`. Two derivations, one from the construction here
  and one published, agreeing to the digit on the page.
- **The predicted proof size equals the measured one.** 11,201 bytes at Category 1,
  computed by `expected_size` and checked against the encoded file. The breakdown
  by purpose sums to the same number.
- **The `1/N` is measured.** A prover with a corrupted `Q` parks the discrepancy on
  one party's broadcast. Over 400 trials at `N = 8` it gets through at the
  expected rate, and per proof it gets through exactly when the challenge seals
  the party it chose.
- **A degenerate point is caught rather than accepted.** Every evaluation point on
  the grid is refused by the Lagrange basis, which is where `F(r) = 0` would
  otherwise make the check vacuous.
- **The affine constants are carried once.** Both the syndrome and `Q`'s monic
  leading coefficient go to party zero alone, tested at even and odd party counts,
  because an odd count hides the bug.

### Found while building

- **The multiplication check was unsound without a mask.** The error polynomial can
  be a non-zero constant, and one false triple then cancels it at every point in
  the field. Found by writing the soundness analysis for `params`, after `mpc`
  had been written and tested. `epsilon` is drawn after the commitment, so the
  prover has to guess it.
- **An AES known-answer value was wrong in the test, not the code.** The expectation
  asserted `0xd4 * 0xbf = 0x6b`, which is a MixColumns intermediate rather than a
  field product. The real product is `0xf3`, confirmed independently.
- **The parity in `the_constant_term_is_carried_once` was inverted.** Adding a
  constant `N` times equals adding it once exactly when `N` is odd, not even. The
  test failed at two parties and the comment was the thing that was wrong.
- **The repetition count is not `lambda / log2(N)`.** That gives 16 at `N = 256`,
  and 16 reaches exactly 120 bits. A forger grinds one repetition's MPC check for
  2^67 and then guesses the sealed party in the remaining fifteen for 2^120.
  Eight bits short, which is small enough that the naive figure looks right.
- **More evaluation points help for longer than expected.** The first draft of the
  test claimed they stop mattering past three. They stop mattering once grinding
  a single repetition costs more than the whole forgery, which at `t = 10` is true
  and at `t = 3` is not. So the specification's `t = 3` is a size choice rather
  than a soundness one: a tenth point saves a repetition, and a repetition costs
  far more bytes than seven more evaluations.

### Deliberately not done

- **No hypercube.** The specification simulates `N` parties from `log2(N)`
  executions. This runs all of them, and pays 36% over the published size for it.
  The hypercube optimises the simulation rather than the argument.
- **`d = 1` only.** The d-split variant needs one triple per block per point and
  the proof structure carries one. Category 1 uses `d = 1`. `prove` and `verify`
  refuse `d > 1` instead of producing something that doesn't mean what it says,
  and `encode` handles general `d` and is tested at `d = 2`.
- **Version 1, not version 2.** The scheme's own authors superseded this design.
  v1.1 raised the parameters after an analysis put the real ISD cost near 134.6
  bits rather than 143, and v2.0 restructured it into a general
  polynomial-constraint framework at under half the size. v1 is implemented
  because its reduction is the instructive one.
- **The hardness of the instance is inherited.** Nothing here models
  information-set decoding or generalised birthday costs. Everything in `params`
  is about the proof system sitting on top.
- **Not constant-time.** Phase 4's seven findings apply unchanged, starting with
  the first: nothing gets wiped. Field inversion here is Fermat exponentiation,
  which is at least data-independent, but that's one line item on a list this
  phase did not work through.
