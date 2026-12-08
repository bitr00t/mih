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
