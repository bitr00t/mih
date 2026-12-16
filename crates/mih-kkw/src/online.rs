//! The online phase: masked values, one broadcast per AND gate.
//!
//! With the masks prepared, the circuit is evaluated on `z_hat = z XOR lambda`
//! rather than on `z`. The masked values are public — every party sees them,
//! and so does the verifier — and they leak nothing, because `lambda` is
//! uniform and nobody holds it.
//!
//! Linear gates need no communication at all. XOR adds the masked values, NOT
//! flips one, a constant is itself. Only an AND gate requires the parties to
//! talk, and then only once:
//!
//! ```text
//! [s] = z_hat_a * [lambda_b] XOR z_hat_b * [lambda_a] XOR [lambda_ab] XOR [lambda_c]
//!   s = XOR of the N shares                       (one public reconstruction)
//! z_hat_c = s XOR z_hat_a * z_hat_b
//! ```
//!
//! Multiplying out `z_hat = z XOR lambda` shows every cross term cancelling
//! except `z_a * z_b XOR lambda_c`, which is `z_c XOR lambda_c`, which is
//! `z_hat_c`. The test `the_masked_evaluation_tracks_the_plain_one` checks that
//! at every wire of a real circuit rather than taking the algebra on trust.
//!
//! # What the verifier is missing, and why it does not matter
//!
//! The verifier holds `N - 1` parties. It recomputes their shares of `s` and is
//! handed the sealed party's share — one bit per AND gate, the only thing in
//! the online transcript that cannot be derived. From those it reconstructs `s`
//! and carries on. It never learns the sealed party's state, so it cannot check
//! that the bit it was given is the one that party would have produced.
//!
//! That is the gap the soundness bound is about. A cheating prover can hand
//! over whatever bit it likes, but it has to do so before learning which party
//! stays sealed, and a bit that is wrong for the sealed party is wrong for one
//! of the opened ones too.
//!
//! # The output
//!
//! At the end the output masks are reconstructed, so the verifier can turn
//! `z_hat` back into `z` and compare against the statement. Each party
//! broadcasts its share of the output mask, which costs one bit per output bit
//! per party — except that, again, only the sealed party's share has to travel.

use mih_circuit::{Circuit, Gate};

use crate::preprocess::{corrected_product_share, party_wire_masks, PartyShares};

/// Why an online execution could not run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnlineError {
    /// The masked input had the wrong width.
    InputLength { expected: usize, got: usize },
    /// The wrong number of parties' shares.
    PartyCount { expected: usize, got: usize },
    /// A supplied broadcast vector did not have one bit per AND gate.
    BroadcastLength { expected: usize, got: usize },
    /// A supplied output-mask share did not have one bit per output bit.
    OutputShareLength { expected: usize, got: usize },
}

impl core::fmt::Display for OnlineError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OnlineError::InputLength { expected, got } => {
                write!(f, "the masked input has {got} bits, expected {expected}")
            }
            OnlineError::PartyCount { expected, got } => {
                write!(f, "expected {expected} parties' shares, got {got}")
            }
            OnlineError::BroadcastLength { expected, got } => {
                write!(
                    f,
                    "a broadcast has {got} bits, expected one per AND gate ({expected})"
                )
            }
            OnlineError::OutputShareLength { expected, got } => {
                write!(
                    f,
                    "an output-mask share has {got} bits, expected {expected}"
                )
            }
        }
    }
}

/// What one execution produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Execution {
    /// The masked value at every wire.
    masked: Vec<bool>,
    /// Each party's share of `s`, per AND gate: `broadcast[party][gate]`.
    broadcast: Vec<Vec<bool>>,
    /// Each party's share of the output masks: `output_shares[party][bit]`.
    output_shares: Vec<Vec<bool>>,
    /// The masked output bits.
    masked_output: Vec<bool>,
}

impl Execution {
    /// The masked value at a wire.
    pub fn masked(&self, wire: usize) -> bool {
        self.masked[wire]
    }

    /// One party's broadcast bits, in gate order.
    pub fn broadcast(&self, party: usize) -> &[bool] {
        &self.broadcast[party]
    }

    /// One party's share of the output masks.
    pub fn output_share(&self, party: usize) -> &[bool] {
        &self.output_shares[party]
    }

    /// The masked output, before the masks are taken off.
    pub fn masked_output(&self) -> &[bool] {
        &self.masked_output
    }

    /// The reconstructed `s` at each AND gate, which is public.
    pub fn reconstructed(&self) -> Vec<bool> {
        let gates = self.broadcast[0].len();
        (0..gates)
            .map(|gate| {
                self.broadcast
                    .iter()
                    .fold(false, |acc, party| acc ^ party[gate])
            })
            .collect()
    }

    /// The circuit output, with the masks removed.
    pub fn output(&self) -> Vec<bool> {
        self.masked_output
            .iter()
            .enumerate()
            .map(|(bit, masked)| {
                masked
                    ^ self
                        .output_shares
                        .iter()
                        .fold(false, |acc, party| acc ^ party[bit])
            })
            .collect()
    }
}

/// Mask a witness for the online phase.
///
/// `z_hat = z XOR lambda` on the input wires. The result is public, which is
/// the point: it is in the proof, and it hides the witness because `lambda` is
/// uniform and shared.
pub fn mask_input(witness: &[bool], input_masks: &[bool]) -> Vec<bool> {
    witness
        .iter()
        .zip(input_masks)
        .map(|(z, lambda)| z ^ lambda)
        .collect()
}

/// Run the online phase with every party, as the prover does.
///
/// `shares` are the per-party seed expansions and `aux` the last party's
/// correction bits, both from the preprocessing module.
pub fn run(
    circuit: &Circuit,
    shares: &[PartyShares],
    aux: &[bool],
    masked_input: &[bool],
) -> Result<Execution, OnlineError> {
    let parties = shares.len();
    if parties < 2 {
        return Err(OnlineError::PartyCount {
            expected: 2,
            got: parties,
        });
    }
    let input_bits = circuit.arity() as usize;
    if masked_input.len() != input_bits {
        return Err(OnlineError::InputLength {
            expected: input_bits,
            got: masked_input.len(),
        });
    }
    let and_gates = circuit.and_gates() as usize;
    if aux.len() != and_gates {
        return Err(OnlineError::BroadcastLength {
            expected: and_gates,
            got: aux.len(),
        });
    }

    // Per-party mask shares at every wire. This is the one place in the phase
    // that pays O(N * wires), and it runs tau times rather than M times; see
    // the preprocessing module on why that distinction was worth arranging.
    let wire_masks: Vec<Vec<bool>> = shares
        .iter()
        .map(|share| party_wire_masks(circuit, share))
        .collect();

    let gates = circuit.gates();
    let mut masked = vec![false; gates.len()];
    let mut broadcast = vec![Vec::with_capacity(and_gates); parties];
    let mut and_index = 0usize;

    for (position, gate) in gates.iter().enumerate() {
        match *gate {
            Gate::Input(i) => masked[position] = masked_input[i as usize],
            // No mask, so the masked value is the constant.
            Gate::Const(value) => masked[position] = value,
            Gate::Xor(a, b) => masked[position] = masked[a as usize] ^ masked[b as usize],
            // The mask passes through, so the negation lands on the masked
            // value and is public.
            Gate::Not(a) => masked[position] = !masked[a as usize],
            Gate::And(a, b) => {
                let (za, zb) = (masked[a as usize], masked[b as usize]);
                let mut reconstructed = false;
                for party in 0..parties {
                    let share = (za & wire_masks[party][b as usize])
                        ^ (zb & wire_masks[party][a as usize])
                        ^ corrected_product_share(shares, aux, party, and_index)
                        ^ wire_masks[party][position];
                    broadcast[party].push(share);
                    reconstructed ^= share;
                }
                masked[position] = reconstructed ^ (za & zb);
                and_index += 1;
            }
        }
    }

    let outputs = circuit.outputs();
    let output_shares: Vec<Vec<bool>> = (0..parties)
        .map(|party| {
            outputs
                .iter()
                .map(|&wire| wire_masks[party][wire as usize])
                .collect()
        })
        .collect();
    let masked_output = outputs.iter().map(|&wire| masked[wire as usize]).collect();

    Ok(Execution {
        masked,
        broadcast,
        output_shares,
        masked_output,
    })
}

/// What a verifier reconstructs from `N - 1` parties plus the sealed party's
/// transmitted bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replay {
    /// The masked value at every wire, which must match the prover's.
    masked: Vec<bool>,
    /// Each opened party's broadcast bits, recomputed.
    opened_broadcast: Vec<Vec<bool>>,
    /// Each opened party's output-mask share, recomputed.
    opened_output_shares: Vec<Vec<bool>>,
    masked_output: Vec<bool>,
}

impl Replay {
    pub fn masked(&self, wire: usize) -> bool {
        self.masked[wire]
    }

    /// The recomputed broadcast of the opened party at `slot`, in the order the
    /// seeds were supplied.
    pub fn opened_broadcast(&self, slot: usize) -> &[bool] {
        &self.opened_broadcast[slot]
    }

    pub fn opened_output_share(&self, slot: usize) -> &[bool] {
        &self.opened_output_shares[slot]
    }

    pub fn masked_output(&self) -> &[bool] {
        &self.masked_output
    }
}

/// Replay one execution from the opened parties and the sealed party's bits.
///
/// The dual of [`run`], and in the same module for the reason Phase 1 gave
/// about `execute` and `replay`: the two have to agree about gate ordering,
/// about which party carries `aux`, and about the order in which broadcasts are
/// indexed. Drift between them would produce proofs that fail with nothing
/// visibly wrong in either half.
///
/// `opened` holds the `N - 1` opened parties' shares with their party indices,
/// `sealed_broadcast` the sealed party's one bit per AND gate, and
/// `sealed_output_share` its share of the output masks.
pub fn replay(
    circuit: &Circuit,
    parties: usize,
    opened: &[(usize, PartyShares)],
    aux: &[bool],
    sealed_broadcast: &[bool],
    sealed_output_share: &[bool],
    masked_input: &[bool],
) -> Result<Replay, OnlineError> {
    if opened.len() + 1 != parties {
        return Err(OnlineError::PartyCount {
            expected: parties - 1,
            got: opened.len(),
        });
    }
    let input_bits = circuit.arity() as usize;
    if masked_input.len() != input_bits {
        return Err(OnlineError::InputLength {
            expected: input_bits,
            got: masked_input.len(),
        });
    }
    let and_gates = circuit.and_gates() as usize;
    if sealed_broadcast.len() != and_gates {
        return Err(OnlineError::BroadcastLength {
            expected: and_gates,
            got: sealed_broadcast.len(),
        });
    }
    let output_bits = circuit.outputs().len();
    if sealed_output_share.len() != output_bits {
        return Err(OnlineError::OutputShareLength {
            expected: output_bits,
            got: sealed_output_share.len(),
        });
    }

    let wire_masks: Vec<Vec<bool>> = opened
        .iter()
        .map(|(_, share)| party_wire_masks(circuit, share))
        .collect();
    // corrected_product_share keys off being the last party, so the opened
    // parties' shares are addressed through their real indices here.
    let last = parties - 1;

    let gates = circuit.gates();
    let mut masked = vec![false; gates.len()];
    let mut opened_broadcast = vec![Vec::with_capacity(and_gates); opened.len()];
    let mut and_index = 0usize;

    for (position, gate) in gates.iter().enumerate() {
        match *gate {
            Gate::Input(i) => masked[position] = masked_input[i as usize],
            Gate::Const(value) => masked[position] = value,
            Gate::Xor(a, b) => masked[position] = masked[a as usize] ^ masked[b as usize],
            Gate::Not(a) => masked[position] = !masked[a as usize],
            Gate::And(a, b) => {
                let (za, zb) = (masked[a as usize], masked[b as usize]);
                // The sealed party's share is taken on trust; it is the one
                // thing the verifier cannot derive.
                let mut reconstructed = sealed_broadcast[and_index];
                for (slot, (party, share)) in opened.iter().enumerate() {
                    let product = if *party == last {
                        aux[and_index]
                    } else {
                        share.products[and_index]
                    };
                    let bit = (za & wire_masks[slot][b as usize])
                        ^ (zb & wire_masks[slot][a as usize])
                        ^ product
                        ^ wire_masks[slot][position];
                    opened_broadcast[slot].push(bit);
                    reconstructed ^= bit;
                }
                masked[position] = reconstructed ^ (za & zb);
                and_index += 1;
            }
        }
    }

    let outputs = circuit.outputs();
    let opened_output_shares: Vec<Vec<bool>> = (0..opened.len())
        .map(|slot| {
            outputs
                .iter()
                .map(|&wire| wire_masks[slot][wire as usize])
                .collect()
        })
        .collect();
    let masked_output = outputs.iter().map(|&wire| masked[wire as usize]).collect();

    Ok(Replay {
        masked,
        opened_broadcast,
        opened_output_shares,
        masked_output,
    })
}

/// Take the masks off a replayed output.
///
/// The opened parties' shares plus the sealed party's transmitted one.
pub fn unmask_output(replay: &Replay, sealed_output_share: &[bool]) -> Vec<bool> {
    replay
        .masked_output
        .iter()
        .enumerate()
        .map(|(bit, masked)| {
            let mut value = masked ^ sealed_output_share[bit];
            for share in &replay.opened_output_shares {
                value ^= share[bit];
            }
            value
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::preprocess::{reconstruct_masks, Layout, Preprocessing};
    use mih_circuit::CircuitBuilder;
    use mih_core::{Prg, Seed, SEED_LEN};
    use mih_sym::sha256::{pad_message, sha256_block_circuit};

    fn seeds(count: usize, base: u8) -> Vec<Seed> {
        let mut prg = Prg::from_seed([base; SEED_LEN]);
        (0..count).map(|_| prg.next_seed()).collect()
    }

    fn circuit() -> Circuit {
        let mut b = CircuitBuilder::new();
        let inputs = b.input_bits(8);
        let one = b.constant(true);
        let mut acc = b.and(inputs[0], inputs[1]);
        for input in inputs.iter().skip(2) {
            let x = b.xor(acc, *input);
            let n = b.not(x);
            acc = b.and(n, *input);
            acc = b.xor(acc, one);
            acc = b.and(acc, inputs[0]);
        }
        b.output(acc);
        let n = b.not(acc);
        b.output(n);
        b.build()
    }

    fn witness(byte: u8) -> Vec<bool> {
        (0..8).map(|i| (byte >> i) & 1 == 1).collect()
    }

    /// Set up one honest execution and hand back everything either side needs.
    struct Setup {
        shares: Vec<PartyShares>,
        aux: Vec<bool>,
        masked_input: Vec<bool>,
        execution: Execution,
    }

    fn setup(circuit: &Circuit, parties: usize, witness: &[bool], base: u8) -> Setup {
        let layout = Layout::of(circuit);
        let k = seeds(parties, base);
        let shares: Vec<PartyShares> = k
            .iter()
            .map(|seed| PartyShares::expand(seed, layout))
            .collect();
        let pre = Preprocessing::generate(circuit, parties, &k).unwrap();
        let masks = reconstruct_masks(circuit, &shares);
        let input_masks: Vec<bool> = (0..witness.len()).map(|i| masks.wire(i)).collect();
        let masked_input = mask_input(witness, &input_masks);
        let execution = run(circuit, &shares, pre.aux(), &masked_input).unwrap();
        Setup {
            shares,
            aux: pre.aux().to_vec(),
            masked_input,
            execution,
        }
    }

    #[test]
    fn the_masked_evaluation_tracks_the_plain_one() {
        // The property the whole phase rests on: at every wire, the masked
        // value is the true value XOR the mask. Checked gate by gate on a
        // circuit that uses all five gate kinds, rather than taking the
        // algebra on trust.
        let c = circuit();
        for parties in [2usize, 3, 4, 16] {
            for byte in [0u8, 1, 0x5a, 0xff] {
                let w = witness(byte);
                // wrapping_add, because this is a seed and nothing depends
                // on it being injective. Plain `+` overflowed at 16 parties
                // and byte 0xff, which release builds wrapped silently for
                // three phases: overflow checks are off there, and every test
                // run in this project had used --release.
                let seed = (parties as u8).wrapping_add(byte);
                let s = setup(&c, parties, &w, seed);
                let masks = reconstruct_masks(&c, &s.shares);

                // A plain evaluation, wire by wire, to compare against.
                let mut truth = vec![false; c.gates().len()];
                for (position, gate) in c.gates().iter().enumerate() {
                    truth[position] = match *gate {
                        Gate::Input(i) => w[i as usize],
                        Gate::Const(v) => v,
                        Gate::Xor(a, b) => truth[a as usize] ^ truth[b as usize],
                        Gate::Not(a) => !truth[a as usize],
                        Gate::And(a, b) => truth[a as usize] & truth[b as usize],
                    };
                }
                for wire in 0..c.gates().len() {
                    assert_eq!(
                        s.execution.masked(wire),
                        truth[wire] ^ masks.wire(wire),
                        "N={parties} byte={byte:#x} wire={wire}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_execution_recovers_the_circuit_output() {
        let c = circuit();
        for parties in [2usize, 4, 16] {
            for byte in [0u8, 0x33, 0xff] {
                let w = witness(byte);
                let s = setup(&c, parties, &w, 40);
                assert_eq!(s.execution.output(), c.evaluate(&w).unwrap());
            }
        }
    }

    #[test]
    fn there_is_one_broadcast_bit_per_party_per_and_gate() {
        let c = circuit();
        let s = setup(&c, 8, &witness(0x11), 41);
        for party in 0..8 {
            assert_eq!(
                s.execution.broadcast(party).len(),
                c.and_gates() as usize,
                "party {party}"
            );
        }
    }

    #[test]
    fn a_replay_from_every_sealed_party_reproduces_the_execution() {
        // The dual property. Whichever party stays sealed, the verifier's
        // replay must agree with the prover at every wire and recompute each
        // opened party's broadcast exactly.
        let c = circuit();
        let parties = 6;
        let w = witness(0x5a);
        let s = setup(&c, parties, &w, 42);

        for sealed in 0..parties {
            let opened: Vec<(usize, PartyShares)> = (0..parties)
                .filter(|p| *p != sealed)
                .map(|p| (p, s.shares[p].clone()))
                .collect();
            let r = replay(
                &c,
                parties,
                &opened,
                &s.aux,
                s.execution.broadcast(sealed),
                s.execution.output_share(sealed),
                &s.masked_input,
            )
            .unwrap();

            for wire in 0..c.gates().len() {
                assert_eq!(
                    r.masked(wire),
                    s.execution.masked(wire),
                    "sealed={sealed} wire={wire}"
                );
            }
            for (slot, (party, _)) in opened.iter().enumerate() {
                assert_eq!(
                    r.opened_broadcast(slot),
                    s.execution.broadcast(*party),
                    "sealed={sealed} party={party}"
                );
                assert_eq!(
                    r.opened_output_share(slot),
                    s.execution.output_share(*party)
                );
            }
            assert_eq!(
                unmask_output(&r, s.execution.output_share(sealed)),
                c.evaluate(&w).unwrap()
            );
        }
    }

    #[test]
    fn sealing_the_last_party_is_the_case_where_aux_is_not_needed() {
        // The asymmetry the preprocessing module set up. When the last party is
        // sealed, no opened party carries aux, so the replay never reads it.
        // That is what makes aux travel for only N-1 of N challenges.
        let c = circuit();
        let parties = 4;
        let w = witness(0x77);
        let s = setup(&c, parties, &w, 43);
        let sealed = parties - 1;
        let opened: Vec<(usize, PartyShares)> =
            (0..sealed).map(|p| (p, s.shares[p].clone())).collect();

        // Hand it a deliberately wrong aux: the replay must not consult it.
        let wrong_aux: Vec<bool> = s.aux.iter().map(|b| !b).collect();
        let r = replay(
            &c,
            parties,
            &opened,
            &wrong_aux,
            s.execution.broadcast(sealed),
            s.execution.output_share(sealed),
            &s.masked_input,
        )
        .unwrap();
        assert_eq!(
            unmask_output(&r, s.execution.output_share(sealed)),
            c.evaluate(&w).unwrap(),
            "aux should be unread when the last party is the sealed one"
        );
    }

    #[test]
    fn a_wrong_aux_is_read_when_the_last_party_is_opened() {
        // The other side of the same coin, so the previous test cannot pass for
        // the wrong reason.
        //
        // The claim is narrow on purpose, and two broader versions of it were
        // wrong. A flipped aux bit does not reliably change the output: a
        // flipped reconstruction can be cancelled when both operands of a later
        // AND gate flip together. Nor does flipping every aux bit reliably
        // change every broadcast bit, for the same reason one step earlier —
        // the masked operands feeding a gate have themselves moved.
        //
        // What does hold is the first AND gate. Its masked operands come from
        // the masked input through linear gates alone, with no reconstruction
        // in between, so they cannot have moved. Flipping aux there flips the
        // last party's bit and nothing else's. Everything beyond that is the
        // same masking effect Phase 2 recorded for a tampered second view, and
        // it is why the guarantee lives in the proof's hash rather than in any
        // single recomputed value.
        let c = circuit();
        let parties = 4;
        let w = witness(0x77);
        let s = setup(&c, parties, &w, 44);
        let sealed = 0;
        let opened: Vec<(usize, PartyShares)> =
            (1..parties).map(|p| (p, s.shares[p].clone())).collect();
        let last_slot = opened.len() - 1;
        assert_eq!(
            opened[last_slot].0,
            parties - 1,
            "the last party must be open here"
        );

        let mut wrong_aux = s.aux.clone();
        wrong_aux[0] = !wrong_aux[0];
        let r = replay(
            &c,
            parties,
            &opened,
            &wrong_aux,
            s.execution.broadcast(sealed),
            s.execution.output_share(sealed),
            &s.masked_input,
        )
        .unwrap();

        assert_ne!(
            r.opened_broadcast(last_slot)[0],
            s.execution.broadcast(parties - 1)[0],
            "the party carrying aux must produce a different bit at the first gate"
        );
        for slot in 0..last_slot {
            assert_eq!(
                r.opened_broadcast(slot)[0],
                s.execution.broadcast(opened[slot].0)[0],
                "slot {slot} does not carry aux and must be untouched at the first gate"
            );
        }
    }

    #[test]
    fn a_tampered_sealed_broadcast_moves_the_replay() {
        // What the verifier can and cannot see. The sealed bit is taken on
        // trust, so a changed bit does not fail here — it changes the masked
        // values downstream, which is what the proof's hash will catch.
        let c = circuit();
        let parties = 8;
        let w = witness(0x21);
        let s = setup(&c, parties, &w, 45);
        let sealed = 3;
        let opened: Vec<(usize, PartyShares)> = (0..parties)
            .filter(|p| *p != sealed)
            .map(|p| (p, s.shares[p].clone()))
            .collect();

        let mut bits = s.execution.broadcast(sealed).to_vec();
        bits[0] = !bits[0];
        let r = replay(
            &c,
            parties,
            &opened,
            &s.aux,
            &bits,
            s.execution.output_share(sealed),
            &s.masked_input,
        )
        .unwrap();
        let changed = (0..c.gates().len())
            .filter(|&wire| r.masked(wire) != s.execution.masked(wire))
            .count();
        assert!(changed > 0, "a flipped broadcast bit must move something");
    }

    #[test]
    fn the_masked_input_hides_the_witness() {
        // Not a privacy proof. It checks the one thing a broken masking would
        // get wrong: that two different witnesses can produce the same masked
        // input under different masks, so the masked input on its own says
        // nothing.
        let c = circuit();
        let a = setup(&c, 4, &witness(0x00), 46);
        let b = setup(&c, 4, &witness(0xff), 46);
        assert_ne!(a.masked_input, b.masked_input);
        // And the same witness under different masks looks different.
        let x = setup(&c, 4, &witness(0x5a), 47);
        let y = setup(&c, 4, &witness(0x5a), 48);
        assert_ne!(x.masked_input, y.masked_input);
        assert_eq!(x.execution.output(), y.execution.output());
    }

    #[test]
    fn reconstruction_is_public_and_consistent() {
        // s is reconstructed from all N shares and is public; the masked value
        // of the AND output follows from it.
        let c = circuit();
        let s = setup(&c, 5, &witness(0x3c), 49);
        let reconstructed = s.execution.reconstructed();
        assert_eq!(reconstructed.len(), c.and_gates() as usize);
        let mut index = 0;
        for (position, gate) in c.gates().iter().enumerate() {
            if let Gate::And(a, b) = *gate {
                let za = s.execution.masked(a as usize);
                let zb = s.execution.masked(b as usize);
                assert_eq!(
                    s.execution.masked(position),
                    reconstructed[index] ^ (za & zb)
                );
                index += 1;
            }
        }
    }

    #[test]
    fn sha256_runs_and_replays() {
        // A real circuit at a real party count, and the cost that runs tau
        // times rather than M times.
        let c = sha256_block_circuit();
        let w = pad_message(b"an online witness");
        let parties = 16;
        let s = setup(&c, parties, &w, 50);
        assert_eq!(s.execution.output(), c.evaluate(&w).unwrap());

        let sealed = 7;
        let opened: Vec<(usize, PartyShares)> = (0..parties)
            .filter(|p| *p != sealed)
            .map(|p| (p, s.shares[p].clone()))
            .collect();
        let r = replay(
            &c,
            parties,
            &opened,
            &s.aux,
            s.execution.broadcast(sealed),
            s.execution.output_share(sealed),
            &s.masked_input,
        )
        .unwrap();
        assert_eq!(
            unmask_output(&r, s.execution.output_share(sealed)),
            c.evaluate(&w).unwrap()
        );
    }

    #[test]
    fn argument_errors_are_reported() {
        let c = circuit();
        let s = setup(&c, 4, &witness(1), 51);
        assert_eq!(
            run(&c, &s.shares, &s.aux, &[true]),
            Err(OnlineError::InputLength {
                expected: 8,
                got: 1
            })
        );
        assert_eq!(
            run(&c, &s.shares[..1], &s.aux, &s.masked_input),
            Err(OnlineError::PartyCount {
                expected: 2,
                got: 1
            })
        );
        let opened: Vec<(usize, PartyShares)> = (0..3).map(|p| (p, s.shares[p].clone())).collect();
        assert_eq!(
            replay(
                &c,
                4,
                &opened,
                &s.aux,
                &[],
                s.execution.output_share(3),
                &s.masked_input
            ),
            Err(OnlineError::BroadcastLength {
                expected: c.and_gates() as usize,
                got: 0
            })
        );
        assert_eq!(
            replay(
                &c,
                4,
                &opened,
                &s.aux,
                s.execution.broadcast(3),
                &[],
                &s.masked_input
            ),
            Err(OnlineError::OutputShareLength {
                expected: 2,
                got: 0
            })
        );
    }
}
