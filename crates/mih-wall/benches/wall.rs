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
//! happened once in Phase 1 when a length prefix was forgotten.

use std::time::Instant;

use mih_circuit::Circuit;
use mih_core::{Prg, SEED_LEN};
use mih_sym::lowmc::{LowMcInstance, PICNIC_L1, PICNIC_L5};
use mih_sym::sha256::{pad_message, sha256_block_circuit};
use mih_wall::{estimate_circuit, repetitions};
use mih_zkboo::params::Parameters;

const LAMBDA: u32 = 128;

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
    println!("The AND outputs are what is left. Phase 3 attacks the repetition");
    println!("count rather than the cost of a repetition, which is the only");
    println!("direction with anything still in it.");
    println!();
}
