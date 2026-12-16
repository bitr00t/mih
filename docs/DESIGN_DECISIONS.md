# Design decisions

Decisions that were not forced, with the reasoning at the time. Entries are
appended, not rewritten: if a decision is reversed later, the reversal gets its
own entry and the original stays.

---

## Phase 0

### The dependency line

Primitives and plumbing come from crates. Anything that is the object of study is
written here.

Reimplementing SHA-256 in software would teach nothing this project is about, and
a hand-rolled version would be slower and more likely to be wrong. But the
circuit form of SHA-256, the decompositions, the commitment structure, the
transcript framing and the proof systems are the subject matter, and taking those
from a library would hollow the project out.

Each dependency, justified:

- `sha2`: SHA-256 for the transcript and the commitment scheme, and the
  reference oracle for the SHA-256 circuit. Having an independent implementation
  to differentially test against is strictly better than self-consistency.
- `rand_chacha`: deterministic, reproducible seed expansion. Randomness tapes
  must be identical for prover and verifier from the same seed, on any machine.
- `rand_core`: the trait both of the above agree on.
- `subtle`: constant-time equality for commitment comparison.

Not taken: any MPCitH, ZK or signature library, not even for comparison inside
the code. Comparisons against published figures happen in prose, in the
checkpoint.

`mih-circuit` has no dependencies at all. The IR is what every later phase agrees
on; it is data structures and arithmetic and should stay that way.

### `Not` as its own gate

It could be desugared to `Xor(x, Const(true))`. Keeping it explicit costs a
variant and makes the statistics honest: a reader looking at the gate counts sees
2,553 negations in SHA-256 rather than 2,553 XOR gates that are not really XORs.
It is free in every decomposition, exactly like XOR, so nothing downstream cares.

### Eager constant folding, and nothing more

The word-level helpers generate constants constantly: shifts feed in zeros, round
constants get added, the OWF circuit hardwires a plaintext. Without folding the
circuit fills with gates whose value is known at build time, and the AND count
stops meaning anything.

Folding is local and syntactic: constant operands, `x XOR x`, `x AND x`, double
negation. No common subexpression elimination, no rewriting, no AND-count
minimization. Those are synthesis, they would make the IR's output depend on an
optimizer's mood, and Phase 5 needs an IR whose output is predictable.

Consequence worth stating: the SHA-256 AND count of 22,296 is slightly below the
figure usually quoted for a naive gate-level SHA-256, because folding removes
gates around the round constants. It is not comparable to published numbers to
the last digit, and it is not meant to be.

### The PRG lives in `mih-core`, not `mih-sym`

The roadmap put seed expansion in `mih-sym` alongside the primitives. It ended up
in `mih-core` instead, because it is used by the proof machinery rather than by
the circuits, and `mih-sym` should be about circuit constructions only. Seed
trees will follow it into `mih-core` in Phase 2.

### Randomness tapes as `Vec<bool>`

One byte per bit, eight times the memory of a packed representation. Accepted for
now: tapes are tens of kilobytes, and the prover's access pattern is gate-indexed,
which is far easier to get right against a flat slice than against packed words.
Revisit if Phase 3, where the party count grows, makes it hurt.

### Position binding in commitments

The repetition index and party index are hashed into every commitment. Without
it, a commitment valid in one slot is valid in every slot, and a prover gains a
small amount of freedom to relocate views after seeing the challenge. Each such
freedom is a hole in soundness, and retrofitting this after the proof format
exists means changing the format.

### A strict, hand-written encoder rather than serde

Proofs get hashed, so the encoding must be canonical: one value, one byte string.
A derived encoding hides exactly the decisions that matter: field order, length
framing, how a bit string's padding is handled. The decoder therefore rejects
trailing bytes, oversized length prefixes, and non-zero padding bits in bit
strings, since each of those would give a second encoding of the same proof and
hence malleability.

Every `read_bytes` takes an explicit limit. A decoder that allocates whatever a
length prefix asks for is a denial-of-service primitive.

### Transcript framing

The state update hashes a tag byte, the previous state, and every argument with
an explicit length prefix. The length prefixes are the point: without them,
absorbing `("ab", "c")` and `("a", "bc")` produce the same state, which is the
most common way transcript constructions break. There is a test for exactly that.

Challenges ratchet the state, so drawing twice with the same label gives
different values. This makes accidental randomness reuse impossible rather than
merely discouraged.

Challenge indices use rejection sampling rather than `x % 3`. The bias of modular
reduction is small here, but it is real, and there is no reason to accept it.

### LowMC instance generation departs from the specification

The reference derives matrices and round constants from a Grain LFSR. This uses a
seeded ChaCha20 stream instead: simpler, reproducible, and adequate, since the
instance is public and only has to match between prover and verifier.

The cost is that instances here are not interoperable with Picnic or the LowMC
reference code. That is acceptable while nothing external needs to verify a
proof. If Phase 4 ever wants interoperability, `LowMcInstance::generate` is the
single function to replace.

Linear layers are drawn by rejection until invertible. A random binary matrix is
invertible with probability around 0.289, so this terminates quickly; the loop is
bounded at 256 attempts anyway, because an unbounded retry in instance generation
is how a test suite hangs at three in the morning.

### The S-box sits on the lowest `3m` bits

The reference places it differently. Since instances are generated here anyway,
the choice is free; it is recorded so that a future attempt at interoperability
knows to check it.

### No criterion

The Phase 0 deliverable is a proof size, which is exact arithmetic on circuit
statistics. A statistical benchmarking framework would add a dependency tree and
noise to a number that has neither. Timings are printed as single rough samples
and labelled as such. Criterion arrives when there is something worth
micro-benchmarking, which is Phase 1 at the earliest.

### The wall model is generous to the naive construction

It assumes perfect bit packing, charges nothing for framing or length prefixes,
and ignores the challenge. The real thing would be larger. This is deliberate:
the baseline should be a lower bound on a bad idea, so that later improvements
cannot be accused of beating a strawman.

---

## Phase 4

### The EUF-CMA argument, and what it rests on

The roadmap asked for this to be written out rather than cited. Written out, it
is short, because almost all of it is inherited.

**The claim.** Existential unforgeability under chosen-message attack: an
adversary given a public key and a signing oracle cannot produce a valid
signature on a message it did not query.

**The argument.** Suppose an adversary produces one. Its signature is a KKW
proof whose challenge was drawn over a context binding this level, this public
key, a salt and a message. The message is one the oracle never signed, so the
context is one no honest proof was ever produced under, since the oracle's contexts
all bind messages that were queried, and the binding transcript separates its
fields by label and length, so a context cannot be read as another context with
a different message. Two routes remain.

The adversary could have produced a proof under a fresh context without a
witness. That is a soundness break: by the KKW soundness bound, a prover that
does not know a preimage convinces the verifier with probability at most
`max over k of C(k, M-tau) / (C(M, M-tau) * N^(k-M+tau))`, which the parameter
search holds at or below `2^-lambda`. The Fiat-Shamir transform makes this a
statement about the number of random-oracle queries rather than about a single
challenge, so the bound degrades by the query count; the parameter sets here
are chosen against the soundness error alone and do not budget for that
degradation.

Or the adversary could have learned the key from the signatures it was given.
That is a zero-knowledge break: each signature is simulatable from the public
key alone, so the oracle's answers are independent of the witness. The
simulator is the one `mih-zkboo::simulate` was written for in Phase 1 and the
property is unchanged by the KKW structure: the opened instances reveal
preprocessing that is independent of the witness, and the online instances
reveal `N - 1` parties, whose joint view is uniform.

**What is inherited and not argued here.**

1. **LowMC with a fixed plaintext is a one-way function of its key.** This is the
   assumption the public key rests on and it is an assumption, not a theorem.
   It has been attacked repeatedly: the parameter sets here use a full S-box
   layer, which is the response to the attacks on the partial-layer variants,
   and nothing in this repository evaluates whether that response is adequate.
2. **The KKW soundness bound.** Reproduced and checked against the paper's
   published parameter sets in `mih-kkw::params`, but reproduced, not reproved.
3. **The Fiat-Shamir transform in the random oracle model.** SHA-256 is not a
   random oracle. The transform is also not analysed in the quantum random
   oracle model anywhere in this project, which is discussed under Phase 2.
4. **The simulator's indistinguishability.** Phase 1 wrote a simulator and
   tested that its transcripts pass the same checks; it did not prove the
   distributions equal.

**What would break the argument that is this project's own doing.** The
implementation. The constant-time review in `mih-sig::timing` finds that no
secret is wiped, that branch-freedom holds in the source but is not guaranteed
in the binary, and that a signature's randomness in deterministic mode is a
hash of the signing key with no fault countermeasures. An EUF-CMA argument says
nothing about any of that, and a reader who takes the argument as a safety
claim has read it as more than it is.

### Why the message is bound through a digest rather than concatenated

The context absorbed into the challenge is a hash of the level, the public key,
the salt and the message, each under its own transcript label with its length.
It could have been their concatenation. It is not, because concatenation admits
`"ab" || "c" == "a" || "bc"`, and a signature over one message would be a
signature over another. The transcript's framing is what prevents it and
`mih-sig::binding` tests the property directly rather than trusting the
framing. The test exists because the framing is easy to assume and the
consequence of it being wrong is total.

The digest is also a fixed 32 bytes however long the message is, which keeps
`mih-kkw`'s context parameter opaque: that crate absorbs bytes and knows
nothing about messages, which is the division of labour that let the context be
added without changing any existing call site.

### Why a salt, when the message and key are already bound

The salt is not needed for a signature to be about its message; the public key
and the message do that. It is there for what happens across many signatures.
Without it, an attacker collecting `q` public keys can search for a single hash
input that yields a favourable challenge against all of them at once, paying
once for the whole collection rather than once per target. The salt separates
the hash inputs so each target must be attacked on its own. It also stops two
signatures over the same message under the same key from sharing a challenge.

At 32 bytes on a 25 KB signature it is 0.13% of the cost, measured.

### Eight parties rather than sixteen

Phase 3 optimised proof size and said so. This phase cannot: a signature is
produced on demand, and the measured curve at L1 runs from 29.5 KB at 0.97s
(`N = 4`) to 24.2 KB at 6.92s (`N = 32`). The smallest is 5.4% smaller than
`N = 8` and 4.5 times slower to sign. Eight is where the two curves stop
arguing.

Picnic3 reached a similar conclusion from the other direction, settling on
`N = 16` where its predecessor used `N = 64`, and lands at about half this
scheme's size from there. The difference in party count is not the difference
in size; the largest single term here that invites a look is 4,416 bytes of
online commitments for the *opened* instances, 17% of the signature, which this
design sends because the verifier cannot recompute them without those
instances' masked inputs. Whether Picnic3's transcript avoids that term or pays
it elsewhere is not established in this repository.

### The signature's size is a distribution, not a number

Three known-answer vectors at identical parameters are 25,398, 25,315 and
25,443 bytes. Two independent components move: `aux`, which travels only in the
online runs that do not seal the last party, and the cut-and-choose tree's
cover, which takes a different number of nodes depending on which instances the
challenge picked rather than only how many. Phase 3 found the first and
attributed the whole spread to it; the vectors are what found the second,
because 128 bytes is not a multiple of the 75-byte `aux` block.

Anyone sizing a buffer from one signature is wrong, and the error is tens of
bytes in each of two directions at once.

### Specific verification errors, in a signature scheme

Signature verifiers conventionally return a single bit, on the grounds that
telling an attacker why a forgery failed hands them an oracle. `mih-sig::verify`
returns a reason. Everything verification touches is public (public key,
message, signature, parameters) and the verifier holds no secret, so there is
nothing for the oracle to extract. The variants are also kept small enough to
collapse into a bare failure by a caller who disagrees. This would need
revisiting for batch verification against secret data, which this phase does
not have.

## Phase 5

### Rust's type system as the checker, not a parsed DSL

The roadmap asks for `tests/compile-fail/` and for programs that "fail to
compile". That names rustc. A parsed DSL with its own checker would satisfy the
spirit and not the letter, and the letter is the better design here: a type error
from the compiler the user is already running is one they cannot skip, and the
tooling for asserting it exists.

Marker traits rather than const assertions for the leakage rule, because
unsatisfied trait bounds carry `#[diagnostic::on_unimplemented]` and const
panics carry only a static string.

### The leakage obligation is on emission, not construction

A prover holds all three shares and all three tapes, since `execute` runs all
three parties in one pass, so an obligation of the form "party `i` may not compute
from share `i + 2`" is false about the implementation and makes the prover
untypable. The first draft put it on construction and had both problems, plus a
hole: a value built in two steps escaped it.

The obligation belongs on what enters a view, because a view is what is
committed and possibly opened and therefore the only place leakage can occur.
Construction is free, `emit` is the checked exit. `mih-lang/limits` is explicit
that it is the only checked exit and not the only exit.

### The AND rule is instantiated three times, not written generically

Generic over the party, `ShareOf<P::Next>` is an opaque associated type and
every intermediate union needs its own `where` clause, which means a dozen bounds
restating what the rule already says. Three concrete instantiations from one
macro body are also the stronger statement: each is type-checked with concrete
types, so no generic bound can be satisfiable for one party and wrong for
another.

### Byte-identity is not preserved by algebraic equivalence

The phase's central practical finding, and the reason its hardest requirement
earns its place.

`maj(a, b, c)` written as `((a^b) & (c^b)) ^ b` is correct and is a different
circuit from `((a^c) & (b^c)) ^ c`. `ch`'s AND with its operands swapped is a
different gate. Applying LowMC's round constant before the round key rather than
after produces `Not` then `Xor` instead of `Xor` then `Not`, because the builder
folds `xor(x, true)`. Each of these type-checks, evaluates correctly, and
changes every proof the project has ever produced.

Which is also why this frontend will not become an optimising one. There is
nothing to optimise that would not invalidate the known-answer vectors, and the
IR's folding set is Phase 0's, inherited rather than extended. Phase 0 chose it
deliberately and said why: "Phase 5 needs an IR whose output is predictable."

### A `const fn` logarithm

`f64::log2` is not `const` and neither is any other transcendental in the
standard library, so the compile-time budget needed its own: exponent from the
bit pattern, mantissa normalised into `[1, 2)`, and the `atanh` series on
`(m-1)/(m+1)`, which converges geometrically over that range. It agrees with the
standard library to twelve digits, which is eleven more than a bound in bits
needs.

Float arithmetic in `const fn` is available; that is what makes this possible at
all.

### `require_soundness!` rather than `require::<Config<..>, ..>()`

The generic function's check is an associated constant of a generic impl, so it
is evaluated at monomorphisation, which is codegen. A metadata-only build never
reaches it, which means `cargo check` passes an underparameterised
configuration, and so does `trybuild`.

The compile-fail suite is what found this. The macro expands to a concrete
`const` item, and concrete const items are evaluated during type checking, so it
fires everywhere. The generic form is kept for generic contexts with the
limitation documented on it rather than removed, because it is still the right
shape where the parameters are not literals.

### Only what the project can phrase gets a snapshot test

The compile-fail suite asserts full `stderr`, which is a bet on the wording
staying put. For the leakage cases the wording is this crate's, through
`#[diagnostic::on_unimplemented]`; for the budget cases it is this crate's panic
string. Those are safe bets.

The program brand is not. It is an invariant lifetime, so a violation is an
`E0521` worded by rustc, and two toolchains word it differently: "`p` is a
reference that is only valid in the closure body" against "`p` is only valid in
the closure body". The case was in the suite and failed on the second machine it
ran on. It was removed rather than regenerated: regenerating would have pinned it
to whichever toolchain ran last, and a project that sits idle for months would
lose that bet again without learning anything.

The brand is still enforced and still tested, positively, in `mih-lang/wire`,
and `mih-lang/limits` records the gap. `mismatched_widths` is kept despite also
being a rustc error, because the content of an `E0308` is the type names and
those are this crate's.

The general rule this leaves: a check enforced through a trait bound or a const
panic can be asserted by its message; a check enforced through the borrow checker
can only be asserted by its existence.

### The workspace dependency entry for a leaf crate is unused

`mih-lang` is the first crate here that nothing depends on, so a
`[workspace.dependencies]` entry for it has no `workspace = true` to serve and
cargo warns about it. The entry was there out of symmetry with the other crates
and is removed; the workspace *member* entry is what matters.

Worth noting because the warning is newer than the toolchain this was written
against and did not appear locally, which is the same shape of problem as the
snapshot above: a check that only one of two machines performs.

### `mih-lang/derive` depends on `mih-zkboo`, which is backwards

The frontend should sit below the provers; the roadmap's own wording is
"retarget the Phase 3 prover to consume DSL output". `derive` nonetheless
imports `AFFINE_PARTY` from Phase 1.

The alternative was declaring the convention a second time. Phase 1's own
comment on that constant says what happens when two declarations drift apart: "a
proof that fails to verify for no visible reason". One inverted dependency edge
is cheaper, and it is one `usize`. The right fix is moving the convention into
`mih-circuit`; that is a change to a crate five phases old for the sake of a
constant and it is deferred rather than smuggled in.

Only `derive` reaches for it. `wire` depends on the IR alone, so the part a
prover would consume keeps the layering the roadmap describes.

### Two conventions for bit order, kept apart rather than unified

`Bits` indexes least-significant-bit first, which is the right default for a
bundle. SHA-256's words are most-significant-bit first, which is how the
standard is written. The word helpers in `mih-lang/programs` are therefore their
own, and the clash is a test rather than a comment.

Unifying them would mean either rewriting SHA-256 against the other convention,
changing its gate order and every proof with it, or changing `Bits` to a convention
that is wrong for everything else.

### The suite is run in both profiles

Release builds have overflow checks off by default. For five phases every test
run in this project used `--release`, for the obvious reason that the proof
systems are arithmetic in a loop and debug is ten times slower. The consequence
was that a whole class of bug could not be seen: a `u8` seed computed as
`parties as u8 + byte` in a Phase 3 test helper overflowed at 16 parties and
byte `0xff`, wrapped silently, and the test passed for three phases.

It was one bug and it was in a test rather than in the library, which is the
best case. The point is that it was invisible by construction rather than by
luck, and four other sites in the test code derive a seed the same way, all
currently safe, all one larger parameter away from not being.

So the seed arithmetic is `wrapping_add` where it takes a parameter, which is
honest about a seed not needing to be injective, and the README asks for both
profiles with the reason attached. Debug is the run that checks arithmetic;
release is the run that finishes.

## Phase 6

### Version 1 of the specification, not version 2

SDitH v2.0 restructured the scheme into a general polynomial-constraint framework
and got under half the size. It's the current design and this crate doesn't
implement it.

The reason is that v1's reduction is the thing worth learning. A weight bound
becomes `S·Q = P·F` and a degree count, and you can hold the whole argument in
your head: if the identity holds and `deg Q = w`, then at each evaluation point
either `Q` vanishes or the witness entry does, `Q` has at most `w` roots, done.
v2.0's framing is more general and the generality is the point of it, which makes
it the worse thing to implement first.

What this costs in honesty is recorded in `sizes`: v2.0 at Category 1 short is
3,705 bytes against the 8,260 of the v1 hypercube and the 11,201 here.

### A flat N-party protocol, not the hypercube

The specification simulates `N = 256` parties using a hypercube, which gets the
same soundness out of `log2(N)` simulated executions. This runs all 256.

The hypercube is an optimisation of the simulation, not of the argument, and
implementing it would have obscured the argument. The cost is 36% over the
published size and it's printed in the size table rather than left out of it.
Phase 3 made the opposite mistake once, carrying a modelled figure in the
documentation that read like a measurement, which is why every number in `sizes`
is either computed here or carries its source.

### `d = 1` only, and a refusal rather than a wrong proof

The d-split variant distributes the weight regularly over `d` blocks, which needs
one polynomial triple per block per point. The proof structure here carries one.
Category 1 uses `d = 1`, so the gap costs nothing at these parameters, and
`prove` returns `Unsupported` for `d > 1` rather than producing a proof that
doesn't mean what it says. `encode` handles general `d` and is tested at `d = 2`,
so the missing part is the protocol rather than the reduction.

### The mask on the multiplication check

The first version of `mpc` computed `alpha = S(r) + a` with no mask, and it was
unsound. A prover can arrange for the error polynomial `E = P·F - S·Q` to be a
non-zero constant, because `E(gamma_i) = -x_i·Q(gamma_i)` at every evaluation
point and nothing forces those values to differ. Then a single false triple with
`delta = a·b - c` set to that constant cancels it at every point in the field.
One escape, unlimited repetitions, no soundness.

With `epsilon` drawn after the commitment, the prover has to guess it, which is
`1/|K|`. Writing the soundness analysis in `params` is what found this, after
`mpc` had already been written and tested. The lesson is cheap to state and was
expensive to learn: a module that computes the right thing on honest input isn't
finished until somebody has tried to write down why a dishonest input fails.

### Only the second challenge is transmitted

Phases 2 and 3 transmit the whole Fiat-Shamir challenge and check it by
recomputation, because the verifier can't rebuild without the challenge and can't
compute the challenge without rebuilding. Here that circle is smaller. The first
challenge hashes the salt, the statement and the `N` party commitments, and the
verifier can assemble those as soon as it knows which party is sealed. So the
sealed index alone breaks the circle and the evaluation points are derived rather
than carried, which saves `t` field elements a repetition.

### A degenerate evaluation point is refused, and the prover retries

Nothing stops a hashed evaluation point from landing on a root of `F`, where
`F(r) = 0` makes the check say nothing at all. The Lagrange basis catches it,
since the same root divides by zero there. The prover draws a fresh salt and
tries again, up to eight times; the verifier rejects such a proof outright.

The chance is `m/|K|`, about `2^-24` a point and `2^-18.5` across a whole
Category 1 proof. Small enough never to see in testing. Large enough that leaving
it to chance would be a bug waiting for a few hundred thousand signatures, which
is the kind of arithmetic that decides whether something is negligible or merely
rare.

### The soundness measurement is a test, not a comment

`verify` has two tests that run a prover with a corrupted `Q`. It parks the whole
discrepancy on one chosen party's broadcast so the sum comes out zero, which is
what a real cheating prover does. One test counts how often that gets through at
`N = 8` over 400 trials and checks the count against 1/8. The other checks, per
proof, that it gets through exactly when the challenge seals the chosen party.

A comment claiming `1/N` would have been cheaper and would not have caught a
wiring mistake. These do.

## Housekeeping

Decisions that belong to no phase.

### rustfmt, adopted after Phase 0

Phase 0 was written by hand and never formatted, which left 33 places across 16
files that `cargo fmt` disagreed with. None of them were wrong, but a repository
where the formatter has an opinion nobody acts on accumulates noise in every
later diff: a one-line change arrives alongside a reflow of its neighbours, and
review attention goes to the reflow.

So `cargo fmt` now owns formatting, and `cargo fmt --check` joins the per-phase
checklist alongside `cargo test`.

`rustfmt.toml` sets two things and nothing else. The edition, because rustfmt
parses differently without it. And `newline_style = "Unix"`, because development
happens on Windows and the default preserves whatever it finds, which is how a
file ends up half CRLF after one editor touches it.

Everything else is left at the defaults. A formatter earns its keep by removing
the argument, and a configuration file full of personal preferences puts the
argument back.

### MIT rather than a dual licence

The manifest said `MIT OR Apache-2.0` and the README said MIT, which is the kind
of disagreement that is invisible until someone wants to use the code. MIT wins,
there is now a `LICENSE` file to point at, and the manifest matches it.

The Rust ecosystem convention is the dual licence, and the reason for it is real:
the Apache-2.0 half carries an explicit patent grant that MIT does not. For a
learning implementation that nobody should be depending on, the simpler licence
is the better fit. If this ever becomes something to depend on, that is the
moment to revisit it.
