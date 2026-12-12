//! Prints the proof-size table: the baseline, and every construction built
//! against it so far.
//!
//! Run with `cargo bench -p mih-wall`. There is no criterion harness: the
//! headline figures are proof sizes, which are exact, and a statistical
//! benchmarking framework would add noise and dependencies to numbers that have
//! neither. Timings are printed as single rough samples and labelled as such.
//!
//! Two columns, deliberately. The modelled size is computed from the circuit
//! and the parameters alone; the measured size is the length of an encoded
//! proof that a verifier accepted. Keeping both is what stops a size model from
//! drifting away from the thing it claims to describe, which is exactly what
//! happened once in Phase 1 when a length prefix was forgotten, and again in
//! Phase 3 when a per-instance commitment was left out of the model.
//!
//! The KKW row's measured column is an average over several seeds, and the
//! others are single exact encodings. The difference is not sloppiness: a KKW
//! proof's length genuinely varies with the challenge, because the last party's
//! `aux` travels only in the runs that do not seal that party. One sample of it
//! would carry a few KB of noise into a table whose point is comparison.

use std::time::Instant;

use mih_circuit::Circuit;
use mih_core::{Prg, SEED_LEN};
use mih_sym::lowmc::{LowMcInstance, PICNIC_L1, PICNIC_L5};
use mih_sym::sha256::{pad_message, sha256_block_circuit};
use mih_wall::{estimate_circuit, repetitions};
use mih_zkboo::params::Parameters;

const LAMBDA: u32 = 128;

/// Party count for the KKW row.
///
/// The search would happily go further: `N = 64` is smaller again on SHA-256,
/// and smaller still at 256. But the prover checks every one of the `M`
/// preprocessing instances for all `N` parties, so the table would take minutes
/// to print for a last few percent. Sixteen is the knee.
const KKW_PARTIES: usize = 16;

/// Seeds averaged for the KKW measured column.
const KKW_SAMPLES: u8 = 3;

struct Row {
    name: &'static str,
    modelled: u64,
    measured: Option<u64>,
}

fn bytes(value: u64) -> String {
    if value >= 1_000_000 {
        format!("{:.2} MB", value as f64 / 1_000_000.0)
    } else {
        format!("{:.1} KB", value as f64 / 1_000.0)
    }
}

/// Model and measure a ZKBoo proof (Phase 1).
fn zkboo(circuit: &Circuit, witness: &[bool], parameters: Parameters) -> Row {
    let shape = mih_zkboo::proof::ProofShape::new(circuit, parameters);
    let mut transcript = mih_core::Transcript::new("mih/wall/zkboo");
    let challenges = mih_zkboo::verify::draw_challenges(&mut transcript, parameters.repetitions());
    let proof = mih_zkboo::prove::Prover::new(circuit, parameters)
        .commit(witness, &mut Prg::from_seed([1u8; SEED_LEN]))
        .expect("the witness fits the circuit")
        .respond(&challenges)
        .expect("one challenge per repetition");
    let output = circuit.evaluate(witness).expect("the witness fits");
    mih_zkboo::verify::verify(circuit, parameters, &output, &proof).expect("an honest proof");
    Row {
        name: "ZKBoo (Phase 1)",
        modelled: shape.encoded_len() as u64,
        measured: Some(proof.encoded_len() as u64),
    }
}

/// Model and measure a ZKB++ proof (Phase 2).
fn zkbpp(circuit: &Circuit, witness: &[bool], parameters: Parameters) -> (Row, String) {
    let shape = mih_zkbpp::proof::ProofShape::new(circuit, parameters);
    let proof = mih_zkbpp::prove::Prover::new(circuit, parameters)
        .prove(witness, &mut Prg::from_seed([2u8; SEED_LEN]))
        .expect("the witness fits the circuit");
    let output = circuit.evaluate(witness).expect("the witness fits");
    mih_zkbpp::verify::verify(circuit, parameters, &output, &proof).expect("an honest proof");

    let breakdown = proof.size_breakdown();
    let mut report = String::new();
    report.push_str(&format!(
        "{:<20}{:>12}{:>9}\n",
        "component", "bytes", "share"
    ));
    for (label, part) in [
        ("AND outputs", breakdown.and_outputs),
        ("seeds", breakdown.seeds),
        ("auxiliary shares", breakdown.auxiliary_shares),
        ("commitments", breakdown.commitments),
        ("framing", breakdown.framing),
        ("challenges", breakdown.challenges),
        ("statement", breakdown.statement),
    ] {
        report.push_str(&format!(
            "{:<20}{:>12}{:>8.1}%\n",
            label,
            part,
            breakdown.share(part)
        ));
    }
    (
        Row {
            name: "ZKB++ (Phase 2)",
            modelled: shape.expected_len() as u64,
            measured: Some(proof.encoded_len() as u64),
        },
        report,
    )
}

/// Model and measure a KKW proof (Phase 3).
///
/// Unlike the earlier rows this one chooses its own parameters, because KKW has
/// parameters worth choosing: the online count `tau` trades against the
/// instance count `M`, and the balance moves with the circuit. On SHA-256 the
/// search lands far from where it lands on LowMC, and using one set for both
/// would misreport whichever one it was not chosen for.
fn kkw(circuit: &Circuit, witness: &[bool]) -> (Row, String, String) {
    let model = mih_kkw::params::SizeModel::of(circuit);
    let candidate = mih_kkw::params::best_for_parties(&model, LAMBDA, KKW_PARTIES)
        .expect("a parameter set exists at this party count");
    let p = candidate.parameters;
    let output = circuit.evaluate(witness).expect("the witness fits");

    let mut total = 0u64;
    let mut smallest = usize::MAX;
    let mut largest = 0usize;
    let mut last = None;
    for seed in 0..KKW_SAMPLES {
        let proof = mih_kkw::prove::Prover::new(circuit, p)
            .prove(witness, &mut Prg::from_seed([seed; SEED_LEN]))
            .expect("the witness fits the circuit");
        mih_kkw::verify::verify(circuit, p, &output, &proof).expect("an honest proof");
        let len = proof.encoded_len();
        total += len as u64;
        smallest = smallest.min(len);
        largest = largest.max(len);
        last = Some(proof);
    }

    let setting = format!(
        "  KKW parameters for this circuit: N = {}, M = {}, tau = {}, {:.1} bits of soundness
  measured over {KKW_SAMPLES} seeds, {} to {}
",
        p.parties(),
        p.instances(),
        p.online(),
        -mih_kkw::params::soundness_error(p.parties(), p.instances(), p.online())
            .0
            .log2(),
        bytes(smallest as u64),
        bytes(largest as u64)
    );

    let proof = last.expect("at least one sample");
    let breakdown = proof.size_breakdown();
    let mut report = String::new();
    report.push_str(&format!(
        "{:<24}{:>12}{:>9}\n",
        "component", "bytes", "share"
    ));
    for (label, part) in [
        ("sealed broadcasts", breakdown.sealed_broadcasts),
        ("aux", breakdown.aux),
        ("opened online commits", breakdown.opened_online_commitments),
        ("party trees", breakdown.party_trees),
        ("cut-and-choose tree", breakdown.cut_and_choose_tree),
        ("masked inputs", breakdown.masked_inputs),
        ("sealed commitments", breakdown.sealed_commitments),
        ("sealed output shares", breakdown.sealed_output_shares),
        ("framing", breakdown.framing),
        ("challenge", breakdown.challenge),
        ("statement", breakdown.statement),
    ] {
        report.push_str(&format!(
            "{:<24}{:>12}{:>8.1}%\n",
            label,
            part,
            breakdown.share(part)
        ));
    }

    (
        Row {
            name: "KKW (Phase 3)",
            modelled: candidate.estimated_bytes as u64,
            measured: Some(total / KKW_SAMPLES as u64),
        },
        setting,
        report,
    )
}

fn table(title: &str, circuit: &Circuit, witness: &[bool], parameters: Parameters) -> String {
    let naive = estimate_circuit(circuit, LAMBDA);
    let mut rows = vec![Row {
        name: "naive MPCitH",
        modelled: naive.total_bytes,
        measured: None,
    }];
    rows.push(zkboo(circuit, witness, parameters));
    let (zkbpp_row, _) = zkbpp(circuit, witness, parameters);
    rows.push(zkbpp_row);
    let (kkw_row, kkw_setting, _) = kkw(circuit, witness);
    rows.push(kkw_row);

    let baseline = naive.total_bytes as f64;
    let mut out = String::new();
    out.push_str(&format!(
        "{title} ({} AND gates, {} input bits)\n",
        circuit.and_gates(),
        circuit.arity()
    ));
    out.push_str(&format!(
        "{:<18}{:>14}{:>14}{:>14}{:>12}\n",
        "construction", "modelled", "measured", "bytes", "vs naive"
    ));
    for row in &rows {
        let measured = match row.measured {
            Some(value) => bytes(value),
            None => "-".to_string(),
        };
        let reference = row.measured.unwrap_or(row.modelled) as f64;
        out.push_str(&format!(
            "{:<18}{:>14}{:>14}{:>14}{:>11.2}x\n",
            row.name,
            bytes(row.modelled),
            measured,
            row.measured.unwrap_or(row.modelled),
            baseline / reference
        ));
    }
    out.push_str(&kkw_setting);
    out
}

fn main() {
    let parameters = Parameters::new(LAMBDA);
    println!();
    println!("MPC-in-the-Head, proof sizes at {LAMBDA}-bit soundness");
    println!(
        "{} repetitions, soundness error 2/3 per run",
        repetitions(LAMBDA)
    );
    println!();

    let sha = sha256_block_circuit();
    let sha_witness = pad_message(b"a witness for the table");
    let start = Instant::now();
    print!(
        "{}",
        table("SHA-256, one block", &sha, &sha_witness, parameters)
    );
    let sha_elapsed = start.elapsed();
    println!();

    let l1 = LowMcInstance::generate(PICNIC_L1, [0x11; 32]);
    let l1_circuit = l1.owf_circuit(&vec![false; PICNIC_L1.n]);
    let l1_key: Vec<bool> = (0..PICNIC_L1.k).map(|i| i % 3 == 0).collect();
    print!(
        "{}",
        table("LowMC 128/128/10/20", &l1_circuit, &l1_key, parameters)
    );
    println!();

    let l5 = LowMcInstance::generate(PICNIC_L5, [0x55; 32]);
    let l5_circuit = l5.owf_circuit(&vec![false; PICNIC_L5.n]);
    println!(
        "LowMC 256/256/10/38 ({} AND gates): naive {} (not proved here, the circuit is large)",
        l5_circuit.and_gates(),
        bytes(estimate_circuit(&l5_circuit, LAMBDA).total_bytes)
    );
    println!();

    let (_, breakdown) = zkbpp(&sha, &sha_witness, parameters);
    println!("Where a ZKB++ SHA-256 proof's bytes go:");
    print!("{breakdown}");
    println!();

    let (_, _, kkw_breakdown) = kkw(&sha, &sha_witness);
    println!("Where a KKW SHA-256 proof's bytes go:");
    print!("{kkw_breakdown}");
    println!();

    let start = Instant::now();
    let proof = mih_zkbpp::prove::Prover::new(&sha, parameters)
        .prove(&sha_witness, &mut Prg::from_seed([3u8; SEED_LEN]))
        .unwrap();
    let prove_time = start.elapsed();
    let output = sha.evaluate(&sha_witness).unwrap();
    let start = Instant::now();
    mih_zkbpp::verify::verify(&sha, parameters, &output, &proof).unwrap();
    let verify_time = start.elapsed();

    println!("Rough timings (single samples):");
    println!("  ZKB++ prove, SHA-256:  {prove_time:?}");
    println!("  ZKB++ verify, SHA-256: {verify_time:?}");
    println!("  whole SHA-256 table:   {sha_elapsed:?}");
    println!();
    println!("Three phases of work and the AND gates are still the proof. ZKBoo");
    println!("and ZKB++ cut what a repetition costs; KKW cut how many there are,");
    println!("from 219 down to tau, and the sealed broadcasts plus aux still come");
    println!("to four fifths of what is left. Both of those are one bit per AND");
    println!("gate per online run, so the remaining directions are a cheaper");
    println!("circuit or a construction that stops paying per gate at all.");
    println!();
}
