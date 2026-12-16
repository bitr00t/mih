//! Signature sizes and sign/verify timings.
//!
//! Run with `cargo bench -p mih-sig`. No criterion harness, for the same
//! reason `mih-wall` has none: the headline figures are sizes, which are exact,
//! and timings here are rough samples that only need to be right to a factor of
//! two to carry the argument they are making.
//!
//! The argument being that this is the first phase where time is part of the
//! answer. Phases 1 to 3 ranked constructions by proof size and reported
//! timings as a footnote; a signature is produced on demand, so a party count
//! that halves the signature and quintuples the signing time is not obviously
//! an improvement. The table is laid out to make that trade visible rather than
//! to crown a winner.
//!
//! Sizes are averaged over several signatures. A KKW proof's length is not
//! fixed by its parameters — `aux` travels in some online runs and not others,
//! and the cut-and-choose cover costs a different number of nodes depending on
//! which instances the challenge picked — so a single measurement carries a few
//! hundred bytes of noise.

use mih_core::{Prg, SEED_LEN};
use mih_kkw::params::{best_for_parties, SizeModel};
use mih_sig::params::{Level, SignatureParams};
use mih_sig::sign::Scheme;
use mih_sym::lowmc::LowMcInstance;
use std::time::{Duration, Instant};

/// Signatures measured per parameter set.
const SAMPLES: u8 = 3;

/// Party counts walked at L1.
const PARTIES: [usize; 4] = [4, 8, 16, 32];

struct Row {
    parties: usize,
    instances: usize,
    online: usize,
    modelled: usize,
    measured: usize,
    sign: Duration,
    verify: Duration,
}

fn measure(level: Level, parties: usize, instance: &LowMcInstance) -> Row {
    let circuit = instance.owf_circuit(&level.plaintext());
    let model = SizeModel::of(&circuit);
    let candidate = best_for_parties(&model, level.lambda(), parties)
        .expect("a parameter set exists at this party count");
    let params = SignatureParams::new(level, candidate.parameters);
    let scheme = Scheme::from_parts(params, instance.clone(), circuit);
    let pair = scheme.keypair_from_seed([0x5a; SEED_LEN]);

    let mut total = 0usize;
    let mut signing = Duration::ZERO;
    let mut verifying = Duration::ZERO;
    for sample in 0..SAMPLES {
        let message = [sample; 32];
        let start = Instant::now();
        let signature = scheme
            .sign(
                &pair.secret,
                &pair.public,
                &message,
                &mut Prg::from_seed([sample; SEED_LEN]),
            )
            .expect("signing succeeds");
        signing += start.elapsed();

        let bytes = signature.to_bytes();
        total += bytes.len();

        let start = Instant::now();
        scheme
            .verify_bytes(&pair.public, &message, &bytes)
            .expect("an honest signature");
        verifying += start.elapsed();
    }

    let k = scheme.params().kkw();
    Row {
        parties,
        instances: k.instances(),
        online: k.online(),
        // The model estimates the proof; a signature is that plus a level tag
        // and a salt.
        modelled: candidate.estimated_bytes + 1 + mih_sig::SALT_LEN,
        measured: total / SAMPLES as usize,
        sign: signing / u32::from(SAMPLES),
        verify: verifying / u32::from(SAMPLES),
    }
}

fn main() {
    let level = Level::L1;
    let instance = LowMcInstance::generate(level.lowmc(), level.instance_seed());
    let circuit = instance.owf_circuit(&level.plaintext());

    println!("Signature sizes and timings");
    println!(
        "LowMC {}/{}/{}/{}: {} AND gates, {} gates total, {} bits\n",
        level.lowmc().n,
        level.lowmc().k,
        level.lowmc().m,
        level.lowmc().r,
        circuit.and_gates(),
        circuit.gates().len(),
        level.lambda()
    );
    println!(
        "{:>5}{:>6}{:>5}{:>12}{:>12}{:>11}{:>11}",
        "N", "M", "tau", "modelled", "measured", "sign", "verify"
    );

    let mut rows = Vec::new();
    for parties in PARTIES {
        let row = measure(level, parties, &instance);
        println!(
            "{:>5}{:>6}{:>5}{:>12}{:>12}{:>10.2}s{:>10.2}s",
            row.parties,
            row.instances,
            row.online,
            row.modelled,
            row.measured,
            row.sign.as_secs_f64(),
            row.verify.as_secs_f64()
        );
        rows.push(row);
    }

    let chosen = rows
        .iter()
        .find(|r| r.parties == level.parties())
        .expect("the chosen party count is in the table");
    let smallest = rows
        .iter()
        .min_by_key(|r| r.measured)
        .expect("the table is not empty");
    println!(
        "\nThis scheme signs at N = {}. The smallest in the table is N = {}, which is\n\
         {:.1}% smaller and {:.1}x slower to sign. That ratio is why the party count is\n\
         a judgement rather than a minimisation.",
        chosen.parties,
        smallest.parties,
        100.0 * (chosen.measured - smallest.measured) as f64 / chosen.measured as f64,
        smallest.sign.as_secs_f64() / chosen.sign.as_secs_f64()
    );

    println!("\nWhere a signature's bytes go, at N = {}:", chosen.parties);
    let scheme = Scheme::from_parts(
        SignatureParams::new(
            level,
            best_for_parties(&SizeModel::of(&circuit), level.lambda(), level.parties())
                .expect("a set exists")
                .parameters,
        ),
        instance.clone(),
        circuit,
    );
    let pair = scheme.keypair_from_seed([0x5a; SEED_LEN]);
    let signature = scheme
        .sign(
            &pair.secret,
            &pair.public,
            b"breakdown",
            &mut Prg::from_seed([1; SEED_LEN]),
        )
        .expect("signing succeeds");
    let proof = signature.proof().size_breakdown();
    let size = signature.size();
    let total = size.total as f64;
    let mut parts = vec![
        ("sealed broadcasts", proof.sealed_broadcasts),
        ("party trees", proof.party_trees),
        ("opened online commits", proof.opened_online_commitments),
        ("aux", proof.aux),
        ("sealed commitments", proof.sealed_commitments),
        ("cut-and-choose tree", proof.cut_and_choose_tree),
        ("challenge", proof.challenge),
        ("masked inputs", proof.masked_inputs),
        ("sealed output shares", proof.sealed_output_shares),
        ("framing", proof.framing),
        ("salt", size.salt),
        ("statement", proof.statement),
        ("level tag", size.level_tag),
    ];
    parts.sort_by_key(|(_, bytes)| std::cmp::Reverse(*bytes));
    for (label, bytes) in &parts {
        println!(
            "{:>24}{:>10}{:>8.1}%",
            label,
            bytes,
            100.0 * *bytes as f64 / total
        );
    }
    println!("{:>24}{:>10}", "total", size.total);
    assert_eq!(
        parts.iter().map(|(_, b)| b).sum::<usize>(),
        size.total,
        "the breakdown must account for every byte"
    );

    println!(
        "\nThe salt and the level tag are {} bytes, {:.2}% of the signature, which is\n\
         what binding a message to a proof costs. The proof is the rest.",
        size.overhead(),
        100.0 * size.overhead() as f64 / total
    );

    println!("\nAgainst the published scheme this follows:");
    println!("  Picnic3-L1          ~12.5 KB    (13802 bytes at its maximum)");
    println!(
        "  this scheme         {:>5.1} KB    ({} bytes measured)",
        size.total as f64 / 1000.0,
        size.total
    );
    println!(
        "  factor              {:>5.2}x",
        size.total as f64 / 12500.0
    );
    println!(
        "\nPicnic3 also settled on a middling party count for the same reason this does,\n\
         N = 16 rather than the N = 64 its predecessor used. It lands at half the size\n\
         from there, and the largest single term this scheme carries that is worth\n\
         looking at first is {} bytes of online commitments for the *opened* instances\n\
         ({:.0}% of the signature), which exist because the verifier cannot recompute\n\
         them without those instances' masked inputs. Whether their transcript avoids\n\
         that term or pays it differently is not established here.",
        proof.opened_online_commitments,
        100.0 * proof.opened_online_commitments as f64 / total
    );
    println!(
        "\nKeys are small either way: {} bytes of public key against Picnic3-L1's 34,\n\
         and the signing key is the LowMC key.",
        pair.public.to_bytes().len()
    );
}
