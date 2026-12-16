# mih

From-scratch MPC-in-the-Head zero-knowledge proofs in Rust: ZKBoo, ZKB++, KKW and
SDitH, plus a typed frontend where a leaky decomposition doesn't compile.

> **This is a learning implementation.** It is not audited, not constant-time
> outside the few places that say so, and not interoperable with any deployed
> scheme. Do not use it for anything real.

## Status

All seven phases are complete. See [`docs/ROADMAP.md`](docs/ROADMAP.md) for the
plan, [`docs/CHECKPOINT.md`](docs/CHECKPOINT.md) for what each phase actually
delivered, and [`docs/BLOG.md`](docs/BLOG.md) for the writeup.

| Phase | Contents                                                                                               | State       |
| ----- | ------------------------------------------------------------------------------------------------------ | ----------- |
| 0     | Circuit IR, SHA-256 and LowMC as circuits, transcript, commitments, PRG, encoding, baseline size model | done        |
| 1     | ZKBoo: the (2,3)-decomposition, interactive                                                            | done        |
| 2     | ZKB++: Fiat-Shamir, size reduction                                                                     | done        |
| 3     | KKW: preprocessing model, cut-and-choose, seed trees                                                   | done        |
| 4     | Picnic-style signature scheme                                                                          | done        |
| 5     | Typed frontend: leakage types and a soundness budget                                                   | done        |
| 6     | SDitH: syndrome decoding, the polynomial reduction, a 5-round protocol, writeup                         | done        |

## What MPC-in-the-Head is

Take a multi-party protocol that computes some function and is private against a
minority of corrupted parties. A prover who knows a witness can simulate all the
parties by itself, commit to each party's view of the execution, and let the
verifier open a subset. Soundness comes from the fact that a false statement
forces at least one pair of views to be inconsistent; zero-knowledge comes from
the privacy of the underlying protocol, since the opened views are simulatable
without the witness.

The paradigm is from Ishai, Kushilevitz, Ostrovsky and Sahai (2007). It became
practical with ZKBoo in 2016, and it's now one of the main routes to
post-quantum signatures. NIST advanced nine schemes to round 3 of its Additional
Digital Signatures process on 14 May 2026, and three of them (FAEST, MQOM,
SDitH) are built this way. Eight remain: the HAWK team withdrew their
lattice-based scheme on 29 July 2026, the day after a key-recovery attack cut
HAWK-256's estimated work factor from 2^64 to 2^38.

## The Phase 0 baseline

The starting point is a number, produced by `cargo bench -p mih-wall`:

```
circuit                 AND gates  total gates  AND depth    view bits    naive proof
--------------------------------------------------------------------------------------
SHA-256, one block          22296       134671       1604        45104       2.38 MiB
LowMC 128/128/10/20           600       336072         20         1328       91.5 KiB
LowMC 256/256/10/38          1140      2523089         38         2536      156.1 KiB
```

That last column is the size of a proof of preimage knowledge under the most
literal reading of the paradigm: three parties, all views stored in full, two
opened per repetition, 219 repetitions for 128-bit soundness. Two and a half
megabytes to prove knowledge of a SHA-256 preimage.

Two things fall out of the table immediately, and they set up everything that
follows:

**Proof size is linear in AND gates, and in nothing else.** SHA-256 has 134,671
gates but only 22,296 of them are AND gates, and only those cost anything. LowMC
has more than twice as many gates in total and produces a proof 27 times smaller,
because it was designed for exactly this cost model. This is why Phase 4 will
build its signature scheme on LowMC and not on a standard hash.

**ZKBoo already halves it.** A view carries a 32-byte seed instead of its
randomness tape, so a SHA-256 proof comes to 1.26 MB against the 2.49 MB
baseline. That is the only saving ZKBoo makes on its own.

**ZKB++ halves it again.** Everything else in a view is either recomputable or
derivable from a seed the verifier already has, so a SHA-256 proof comes to
644 KB. At that point 95% of the proof is one thing, the AND outputs of a single
opened view, and no further trimming has anywhere to go.

**The factor of 219 is the real enemy.** A single run of the naive protocol
catches a cheating prover with probability only 1/3, so soundness is bought by
repetition, and everything else in the proof gets multiplied by it. Phase 2
attacks the per-repetition cost by re-deriving views from seeds; Phase 3 changes
the protocol so that the per-run soundness error is much smaller to begin with.

**KKW cuts the repetitions rather than their cost.** Move the expensive part
into a preprocessing phase, check it by opening most of the instances, and run
the online phase with 16 parties instead of 3 so that guessing the sealed one
costs the cheater a factor of `N` rather than a factor of 3. A SHA-256 proof
comes to 203 KB, twelve times under the baseline, from 32 online runs instead
of 219:

```
construction            modelled      measured    vs naive
naive MPCitH             2.49 MB             -       1.00x
ZKBoo (Phase 1)          1.32 MB       1.32 MB       1.88x
ZKB++ (Phase 2)         644.1 KB      644.0 KB       3.87x
KKW (Phase 3)           201.5 KB      203.3 KB      12.25x
```

The bill is time: the prover now runs every one of the `M = 512` preprocessing
instances *and* their online phases, which is four seconds against ZKB++'s two
hundred milliseconds. Phase 4 is where that stops being a footnote.

**And the AND gates are still the proof.** 85% of a KKW proof is the sealed
party's broadcasts plus the last party's correction bits, and both are one bit
per AND gate per online run. Three phases of size reduction have changed the
multiplier in front of the AND count without touching the AND count itself,
which is why Phase 4 builds its signature on LowMC's 600 AND gates and not on
SHA-256's 22,296.

## The signature

Phase 4 turns the proof system into a signature scheme. The signing key is a
LowMC key, the public key is that key applied to a fixed public block, and a
signature is a proof of knowing a preimage, with the message bound into the
challenge so the proof is about this message and no other.

It is the first phase where size is not the whole answer. A signature is
produced on demand, so the party count is a trade rather than a minimisation,
and the measured curve at 128 bits says so:

```
    N     M  tau    modelled    measured       sign     verify
    4   206   66       28045       29540      0.97s      0.38s
    8   187   49       23941       25613      1.55s      0.58s
   16   172   44       23299       24686      2.43s      0.64s
   32   240   33       23196       24231      6.92s      1.19s
```

The scheme signs at `N = 8`. The smallest set in the table is 5.4% smaller and
4.5 times slower. Picnic3 reached a similar conclusion from the other direction,
settling on `N = 16` where its predecessor used `N = 64`, and its signatures are
about 12.5 KB against this scheme's 25.3 KB. A public key here is 25 bytes and
the signing key is the 128-bit LowMC key.

Signing takes 1.55 seconds, which is not a signing time. The bottleneck is not
the protocol: LowMC L1 is 600 AND gates inside 335,844 total gates and the
online phase walks every one of them, per party, per instance. Real
implementations bitslice the linear layers and spend nothing on the XOR gates.
That is a circuit-evaluator problem and this phase does not fix it.

What this phase does not have is written down rather than implied.
[`mih-sig/src/timing.rs`](crates/mih-sig/src/timing.rs) is a constant-time
review in seven numbered findings. The first of them, that nothing gets wiped,
is unfixed, and it's the reason none of this is safe to deploy. The EUF-CMA argument
and the assumptions it inherits are in
[`docs/DESIGN_DECISIONS.md`](docs/DESIGN_DECISIONS.md).

## The typed frontend

Phases 0 to 4 build a working signature scheme whose safety rests on arguments
written in doc comments and checked by a human reading them. Phase 5 turns two
of those arguments into typing rules, so that code violating them does not
compile.

The first is Phase 1's, about the decomposition:

> Party `i` reads the wire values of party `i + 1`, but never those of party
> `i + 2`. So no party ever sees more than two shares of any wire.

It is now three `impl` blocks, one per party, and a violation reports what it
violated:

```
error[E0277]: this value depends on a share that P0 may not read
   |     emit(combined);
   |     ---- ^^^^^^^^ placing it in this view would reveal all three shares of a wire
   = note: party i may read shares i and i+1, never i+2
   = note: a verifier opening views i and i+1 must not thereby learn share i+2
```

The second is the soundness budget: a parameter set that cannot prove the level
it is used at is a build error rather than a runtime panic. The KKW bound is
evaluated during compilation, which needed a `const fn` logarithm, because no
transcendental in the standard library is `const`.

`tests/compile-fail/` holds seven programs that must not compile, each paired
with the error it must produce. SHA-256 and LowMC go through the frontend and
come out gate for gate identical to the hand-written circuits. A signature built
over the typed circuit also reproduces the known-answer vectors frozen in Phase
4, and those can't have been written to match a frontend that didn't exist yet.

**What this does not prove** is stated in full, with runnable demonstrations, in
[`mih-lang/src/limits.rs`](crates/mih-lang/src/limits.rs). The short version:
the obligation sits on one door and the building has windows, the type records
which party's tape a value came from but not that the tape is random, and
well-typed is not zero-knowledge. Being precise about that gap is part of what
this phase is for.

## Leaving the circuit behind

Phases 0 to 5 all prove the same shape of statement: I know a witness this
circuit maps to this output. Three phases of size reduction changed the
multiplier in front of the AND count and never touched the AND count itself.
Phase 6 changes the statement instead.

The problem is syndrome decoding. Given a matrix `H` over GF(256) and a syndrome
`y`, prove you know a vector `x` with `H·x = y` and at most `w` non-zero entries.
Take `H` in standard form `[H' | I]` and the linear constraint costs nothing at
all: write `x` as a free part `x_A` and a determined part `x_B = y - H'·x_A`, and
every `x_A` you can think of satisfies it. Only the weight bound is left to
prove.

That bound becomes one polynomial identity. Interpolate the witness as `S`, let
`F` vanish on all `m` evaluation points, let `Q` be monic of degree `w` with
roots at the non-zero positions, and set `P = S·Q/F`. Then:

```
S · Q = P · F
```

If that holds and `deg Q = w`, then at each evaluation point either `Q` vanishes
or `x` does. `Q` has at most `w` roots, so at most `w` entries are non-zero. The
whole weight bound sits in a degree count.

The protocol checks the identity at three random points of GF(2^32) rather than
multiplying the polynomials out, because evaluation is linear and multiplication
isn't. A Beaver triple handles the one product, with a mask that turned out to
matter more than it looked: without it a prover can arrange for the error to be a
non-zero constant and cancel it at every point with a single false triple. One
escape, unlimited repetitions, no soundness at all. Writing the analysis is what
found that.

Sizes, with this project's figures computed and everyone else's quoted:

```
scheme                        signature     public key
SDitH v2.0 L1 short               3,705             70
FAEST-128s                        5,006             32
SDitH-L1-gf256 (hypercube)        8,260            120
mih-sd (Phase 6)                 11,201            136
Picnic3-L1                       12,500             34
mih-sig (Phase 4)                25,443             25
```

Half the size of Phase 4, at the same security level, and the reason isn't a
better proof system. It's a better statement. The 36% gap to the published SDitH
figure is the price of running a flat 256-party protocol where the specification
runs a hypercube, which buys the same soundness from `log2(N)` simulated parties.
That gap is reported rather than buried.

Two results worth singling out. The repetition count is 17 rather than the 16 you
get from `lambda / log2(N)`, because a 5-round protocol lets a Fiat-Shamir forger
attack the two challenges separately: grinding one repetition's MPC check costs
2^67, which is cheaper than the eight bits of party-guessing it saves, so 16
repetitions reach exactly 120 bits and not 128. And the `1/N` is measured rather
than asserted. A prover with a corrupted `Q` that parks the discrepancy on one
party's broadcast gets through exactly when the challenge seals that party, which
`mih-sd/src/verify.rs` checks over several hundred trials.

**What this isn't.** The construction here is version 1 of the specification. Its
own authors superseded it: v1.1 raised the parameters after an analysis put the
real information-set-decoding cost near 134.6 bits instead of 143, and v2.0
restructured the scheme into a general polynomial-constraint framework at under
half the size. Version 1 is implemented because its reduction is the instructive
one, not because it's current. The hardness of the syndrome decoding instance is
inherited and not modelled here at all.

## Layout

```
crates/mih-circuit   boolean circuit IR, builder, evaluator, cost statistics
crates/mih-core      transcript, commitments, PRG, canonical encoding
crates/mih-sym       SHA-256 and LowMC as circuits, GF(2) matrices
crates/mih-wall      the baseline proof-size model and its benchmark
crates/mih-zkboo     ZKBoo: parameters, sharing, decomposition, prover, verifier, simulator
crates/mih-zkbpp     ZKB++: pseudorandom shares, Fiat-Shamir, the compact proof
crates/mih-kkw       KKW: N-party preprocessing, cut-and-choose, seed trees, parameter search
crates/mih-sig       the signature scheme: keys, message binding, signing, verification, vectors
crates/mih-lang      the typed frontend: leakage types, a compile-time soundness budget, the DSL
crates/mih-sd        SDitH: GF(256) and GF(2^32), polynomials, the syndrome decoding instance, the 5-round protocol
```

`mih-circuit` has no dependencies at all, cryptographic or otherwise. The IR is
the one thing every later phase has to agree on, and it is arithmetic and data
structures, so it should stay free of everything else.

## Building

```sh
cargo test --release       # the full suite, including the differential tests
cargo test                 # the same suite with overflow checks on
cargo bench -p mih-wall    # prints the proof-size table above
cargo bench -p mih-sig     # prints the signature table above
cargo test -p mih-lang     # includes the compile-fail suite
cargo test -p mih-sd       # includes the full-size Category 1 proof
```

**Run it both ways.** Release takes about half a minute and debug about five,
because the proof systems are arithmetic in a loop. The difference is not only
speed: release builds have overflow checks off by default, and for the first
five phases every test run in this project used `--release`, so a `u8` addition
in a test helper wrapped silently from Phase 3 until a debug run found it. One
bug, in a test rather than in the library, but the class had been invisible by
construction. Debug is the run that checks arithmetic; release is the run that
finishes.

The first benchmark proves and verifies every construction in the table for both
circuits, which takes about a minute, most of it KKW's cut-and-choose. The
second signs and verifies at four party counts, which takes about half of one.

`mih-sd` follows the same split. Its unit tests run on a 20-entry instance
because they run a few hundred times, and `tests/category_one.rs` proves and
verifies once at the published `m = 230, k = 126, w = 79` with 256 parties. That
takes about 0.8 seconds a side in release and twelve in debug, the difference
being a carry-less base field multiply rather than a table.

The test suite signs at the real parameters in one place, the known-answer
vectors, and runs everything else over a deliberately weak two-round LowMC of
the same widths: the proof system stays at full strength and the suite stays
usable. `cargo run --release -p mih-sig --example vectors` regenerates the
vectors when a change to them is intended.

Requires a stable Rust toolchain; developed against 1.75.

## Dependencies

Primitives and plumbing come from established crates. Anything that is the object
of study is written here. See
[`docs/DESIGN_DECISIONS.md`](docs/DESIGN_DECISIONS.md) for the line and for the
justification of each dependency.

| Crate           | Why                                                                                                        |
| --------------- | ---------------------------------------------------------------------------------------------------------- |
| `sha2`        | SHA-256 for the transcript and commitments, and the reference oracle the SHA-256 circuit is tested against |
| `rand_chacha` | deterministic seed expansion for randomness tapes and instance generation                                  |
| `rand_core`   | the RNG traits those two agree on                                                                          |
| `subtle`      | constant-time comparison of commitments and of signing keys                                                |

## References

- Ishai, Kushilevitz, Ostrovsky, Sahai, *Zero-knowledge from secure multiparty computation*, STOC 2007
- Giacomelli, Madsen, Orlandi, *ZKBoo: Faster Zero-Knowledge for Boolean Circuits*, USENIX Security 2016
- Chase et al., *Post-Quantum Zero-Knowledge and Signatures from Symmetric-Key Primitives*, CCS 2017
- Katz, Kolesnikov, Wang, *Improved Non-Interactive Zero Knowledge with Applications to Post-Quantum Signatures*, CCS 2018
- Albrecht, Rechberger, Schneider, Tiessen, Zohner, *Ciphers for MPC and FHE*, EUROCRYPT 2015 (LowMC)
- Kales, Zaverucha, *An Attack on Some Signature Schemes Constructed From Five-Pass Identification Schemes*, CANS 2020
- Baum, Nof, *Concretely Efficient Zero-Knowledge Arguments for Arithmetic Circuits and Their Application to Lattice-Based Cryptography*, PKC 2020
- Feneuil, Joux, Rivain, *Shared Permutation for Syndrome Decoding: New Zero-Knowledge Protocol and Code-Based Signature*, Designs, Codes and Cryptography 2022
- Aguilar-Melchor, Gama, Howe, Hülsing, Joseph, Yue, *The Return of the SDitH*, EUROCRYPT 2023
- *The Syndrome Decoding in the Head (SD-in-the-Head) Signature Scheme*, NIST Additional Digital Signatures submission

## License

MIT. See [`LICENSE`](LICENSE).
