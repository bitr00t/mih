# Two and a half megabytes, and what it took to get them down

I spent a while building MPC-in-the-Head zero-knowledge proofs from scratch, in
Rust, one construction at a time. Seven phases, starting from the 2007 paper and
ending at a scheme that's currently in NIST's additional-signatures process. This
is what I learned, organised around the one number that drove every decision.

Here's the number. A proof that you know a SHA-256 preimage, built the most
literal way the paradigm allows, is 2.38 MiB.

That's the whole story in one figure. Everything after it is an argument about
where the megabytes went and which ones you can get back.

## How the paradigm works

Take a multi-party protocol that computes some function and keeps its inputs
private against a minority of corrupted parties. A prover who knows a witness can
simulate every party by itself, commit to each party's view of the run, and let
the verifier open a subset of them.

Soundness falls out of inconsistency. If the statement is false, at least one pair
of views has to disagree, so opening a random pair catches a liar with some
probability. Zero-knowledge falls out of the protocol's own privacy: the views the
verifier opens are simulatable without the witness, because the protocol was
private against that many corruptions in the first place.

Ishai, Kushilevitz, Ostrovsky and Sahai wrote this down in 2007. ZKBoo made it
practical in 2016. It's now one of the main routes to post-quantum signatures:
NIST moved nine schemes into round 3 of its additional-signatures process in May
2026, and three of them are built this way. Eight remain, since the HAWK team
withdrew theirs that July after a key-recovery attack.

## The wall

Phase 0 built the circuits and then measured what a proof over them would cost.

```
circuit                 AND gates  total gates  AND depth    view bits    naive proof
SHA-256, one block          22296       134671       1604        45104       2.38 MiB
LowMC 128/128/10/20           600       336072         20         1328       91.5 KiB
LowMC 256/256/10/38          1140      2523089         38         2536      156.1 KiB
```

Two things come straight out of that table and they set up everything after it.

**Only AND gates cost anything.** SHA-256 has 134,671 gates and 22,296 of them are
ANDs. LowMC has more than twice as many gates in total and produces a proof 27
times smaller, because somebody designed it for exactly this cost model. XOR gates
are free in the decomposition, so they're free in the proof.

**The repetition count is the real enemy.** One run of the naive protocol catches
a cheating prover with probability 1/3. Getting to 128-bit soundness takes 219
runs, and every byte in the proof gets multiplied by 219. That factor, not the
circuit, is what makes the number megabytes instead of kilobytes.

Those are two different attack surfaces, and the next three phases go after them
in turn.

## Getting the megabytes back

ZKBoo stores a 32-byte seed in place of a party's randomness tape, since the tape
was generated from that seed anyway. SHA-256 drops to 1.32 MB. That's the only
saving ZKBoo makes on its own.

ZKB++ pushes the same idea everywhere it goes. Two of three input shares become
PRG output. Three of six published values get recomputed by the verifier rather
than sent. SHA-256 drops to 644 KB, and at that point 95% of the proof is one
thing: the AND gate outputs of a single opened view. There's nowhere left to trim.

KKW stops trimming and changes the protocol. Move the expensive part into a
preprocessing phase, verify it by opening most of the preprocessed instances, and
run the online phase with 16 parties instead of 3. Guessing which party stays
sealed now costs a cheater a factor of 16 rather than a factor of 3, so the
repetition count collapses from 219 to 32.

```
construction            modelled      measured    vs naive
naive MPCitH             2.49 MB             -       1.00x
ZKBoo (Phase 1)          1.32 MB       1.32 MB       1.88x
ZKB++ (Phase 2)         644.1 KB      644.0 KB       3.87x
KKW (Phase 3)           201.5 KB      203.3 KB      12.25x
```

Twelve times under the baseline. The bill arrives as time: the prover now runs all
512 preprocessing instances and their online phases, which took four seconds
against ZKB++'s two hundred milliseconds.

And 85% of a KKW proof is still one bit per AND gate per online run.

Three phases of size reduction changed the multiplier in front of the AND count
and never once touched the AND count.

## The part where measuring beats modelling

Phase 2 added something that mattered more than any single optimisation: it
started measuring the encoded proof instead of computing what the encoding should
come to.

Those are different activities and I learned the difference the hard way. The
Phase 3 size model was missing the opened instances' online commitments, which is
7.5% of a proof and grows with the instance count. The documentation carried the
modelled figure for a whole phase, reading exactly like a measurement.

Then the correction produced a second mistake. I concluded from the fix that the
model mis-ranked parameter sets, which turned out to be my own single-sample
error: measuring seven seeds gave proofs between 199,958 and 208,375 bytes. The
spread was wider than the gap I thought I'd found.

A size figure you can't check against a file is a model. Both my mistakes came
from forgetting which one I was holding. Every size claim in the project now has
a test that sums its parts and compares against the encoded length.

## When size stops being the answer

Phase 4 turned the proof system into a signature scheme. The signing key is a
LowMC key, the public key is that key applied to a fixed block, and a signature is
a proof of knowing a preimage with the message bound into the challenge.

This is the first phase where minimising size is wrong. A signature gets produced
on demand, by somebody who's waiting, so the party count is a trade:

```
    N     M  tau    modelled    measured       sign     verify
    4   206   66       28045       29540      0.97s      0.38s
    8   187   49       23941       25613      1.55s      0.58s
   16   172   44       23299       24686      2.43s      0.64s
   32   240   33       23196       24231      6.92s      1.19s
```

The smallest set is 5.4% smaller and 4.5 times slower. I signed at `N = 8`.
Picnic3 reached a similar conclusion from the other direction, settling on
`N = 16` where its predecessor used 64.

Picnic3's signatures are about 12.5 KB. Mine are 25.4 KB. That gap is mostly a
circuit evaluator problem, not a protocol problem, and this phase didn't fix it.

## Writing the argument down in a type

By Phase 4 the scheme worked and its safety rested on arguments living in doc
comments, checked by a human reading them. The central one is a single sentence
from Phase 1:

> Party `i` reads the wire values of party `i + 1`, but never those of party
> `i + 2`. So no party ever sees more than two shares of any wire.

Phase 5 made that sentence a typing rule. It's three `impl` blocks, one per party,
and a violation reports what it violated:

```
error[E0277]: this value depends on a share that P0 may not read
   |     emit(combined);
   |     ---- ^^^^^^^^ placing it in this view would reveal all three shares of a wire
   = note: party i may read shares i and i+1, never i+2
```

A second rule puts the soundness budget in the compiler, so a parameter set that
can't prove the level it's used at is a build error. That needed a `const fn`
logarithm, because nothing transcendental in the standard library is `const`.

The frontend has to produce the same circuits the hand-written ones produced, or
it's a different project. SHA-256 and LowMC come out gate for gate identical, and
a signature over the typed circuit reproduces the known-answer vectors frozen in
Phase 4. Those vectors can't have been written to match a frontend that didn't
exist yet, which is why that's the test I trust most in the repository.

It also found four bugs in my own frontend code, every one of them algebraically
correct and byte-wrong. I wrote majority as `((a^b) & (c^b)) ^ b` where the
builder uses `((a^c) & (b^c)) ^ c`. Same function, different gate order,
SHA-256 came out 2,308 gates short.

**What the types don't prove** is the part I'd put first if I were writing this
again. The obligation sits on one door and the building has windows:
`Local::peek` bypasses it entirely, and has to, because the prover reads its own
results. The type records which party's tape a value came from, not that the tape
is random, so a rule with a constant tape types perfectly and reveals the witness.
Well-typed isn't zero-knowledge. It's a necessary condition extracted from the
simulation argument, not the argument.

Being exact about that gap is most of what the phase is for.

## Changing the statement instead

Every phase to that point proves the same shape of thing: I know a witness this
circuit maps to this output. Phase 6 stopped optimising the proof and changed what
gets proved.

The problem is syndrome decoding. Given a matrix `H` over GF(256) and a syndrome
`y`, prove you know an `x` with `H·x = y` and at most `w` non-zero entries. Take
`H` in standard form `[H' | I]` and the linear half costs nothing at all: write
`x` as a free part `x_A` and a determined part `x_B = y - H'·x_A`, and every
`x_A` you can think of satisfies it.

Only the weight bound is left, and it becomes one polynomial identity.
Interpolate the witness as `S`. Let `F` vanish on all `m` evaluation points, let
`Q` be monic of degree `w` with roots at the non-zero positions, and set
`P = S·Q/F`. Then:

```
S · Q = P · F
```

If that holds and `deg Q = w`, then at each evaluation point either `Q` vanishes
or the witness entry does. `Q` has at most `w` roots. So at most `w` entries are
non-zero, and the entire weight bound now sits in a degree count.

The protocol checks the identity at three random points of GF(2^32) rather than
multiplying it out, because evaluation is linear and multiplication isn't. One
Beaver triple handles the single product.

```
scheme                        signature     public key
SDitH v2.0 L1 short               3,705             70
FAEST-128s                        5,006             32
SDitH-L1-gf256 (hypercube)        8,260            120
mih-sd (Phase 6)                 11,201            136
Picnic3-L1                       12,500             34
mih-sig (Phase 4)                25,443             25
```

Half of Phase 4 at the same security level. The reason isn't a better proof
system. It's a better statement. The AND count was never the thing to optimise;
the circuit was the thing to get rid of.

My 36% gap to the published SDitH figure is the price of running a flat 256-party
protocol where the specification runs a hypercube, which buys the same soundness
from `log2(N)` simulated parties. I built the simple version on purpose and
printed the gap rather than leaving it out.

## Three things I got wrong in the last phase

These are the parts worth reading, so I'll be specific.

**The multiplication check was unsound and the tests all passed.** I wrote `mpc`,
tested it against honest and tampered witnesses, watched it catch 16 out of 16
tampered ones, and moved on. Then I sat down to write the soundness analysis for
the next module and found that a prover can arrange for the error polynomial
`E = P·F - S·Q` to be a non-zero constant. At every evaluation point
`E(gamma_i) = -x_i·Q(gamma_i)`, and nothing forces those values to differ. Set a
single false triple to cancel that constant and the check passes at every point in
the field. One escape, unlimited repetitions, no soundness at all.

The fix is a mask drawn after the commitment, so the prover has to guess it. What
bothers me is the sequence: the module computed the right answer on every input I
thought to give it, and the thing that caught it was writing down why a dishonest
input fails. A module isn't finished when its tests pass. It's finished when
somebody has written the attack.

**The repetition count isn't `lambda / log2(N)`.** At 256 parties and 128 bits
that arithmetic gives 16, and 16 is wrong. A five-round protocol has two
Fiat-Shamir challenges, and Kales and Zaverucha showed a forger attacks them
separately: grind the first challenge until enough repetitions pass the MPC check,
then grind the second to guess the sealed party in the rest. Grinding one
repetition costs 2^67 here, which is cheaper than the eight bits of party-guessing
it saves. So 16 repetitions reach exactly 120 bits, and the answer is 17.

Eight bits short is the dangerous amount. Enough to be a break, small enough that
the naive figure looks right.

**I asserted a parity backwards and the test told me.** A constant added by every
party instead of one party is added `N` times, and that equals adding it once
exactly when `N` is odd. I wrote the opposite in a comment and in an assertion.
The test failed at two parties, which is the smallest case, and the comment was
the thing that was wrong. This is the second time the same parity caught me out in
this project.

I'll add a fourth, from Phase 5. Running `cargo test` without `--release` panicked
on an integer overflow in a test helper that had been wrapping silently since
Phase 3. Release builds turn overflow checks off, and every test run for five
phases had used `--release`. One bug, in a test rather than the library, but an
entire arithmetic class had been invisible by construction in a project about
arithmetic. Debug is the run that checks your arithmetic. Release is the run that
finishes.

## What this is and isn't

It's a learning implementation. Not audited, not constant-time outside the few
places that say so, not interoperable with anything deployed. The first finding in
the constant-time review is that nothing gets wiped, and it's unfixed.

The SDitH version I implemented has been superseded by its own authors twice over:
v1.1 raised the parameters after an analysis put the real information-set-decoding
cost near 134.6 bits instead of the 143 claimed, and v2.0 restructured the whole
thing at under half the size. I built v1 because its reduction is the one you can
hold in your head.

The code is at [github.com/bitr00t/mih](https://github.com/bitr00t/mih). Every
phase has a checkpoint document saying what it delivered, what it verified, what
it found, and what it deliberately left out. That last section is usually the one
worth reading.
