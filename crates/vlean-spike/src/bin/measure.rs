//! Measurements of the spike circuits with the production parameter presets.
//!
//! `measure [PADS]`: K is padded with PADS padding AIRs (K has 9 AIRs of its own). Prints, per
//! layer, the key statistics that the presets' soundness assumptions bound, then proves one node
//! per layer and prints wall time and peak resident memory of that proving call.
//!
//! Layers: K with `app_params_with_100_bits_security(24)`, link with the leaf preset, joins with
//! the internal preset (as in OpenVM: leaf params for the leaf layer, internal params above).

use std::{sync::Arc, time::Instant};

use openvm_continuations::circuit::inner::VerifierCircuitType;
use openvm_recursion_circuit::system::check_param_compatibility;
use openvm_stark_backend::{keygen::types::MultiStarkVerifyingKey, proof::Proof, StarkEngine};
use openvm_stark_sdk::config::{
    app_params_with_100_bits_security, internal_params_with_100_bits_security,
    leaf_params_with_100_bits_security,
};
use vlean_spike::{
    agg::{AggProver, ChildKind},
    kernel::{circuit, circuit::KernelCircuit, examples},
    Engine, SC,
};

fn reset_peak() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn peak_mib() -> f64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines()
        .find(|l| l.starts_with("VmHWM:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|k| k.parse::<f64>().ok())
        .map(|k| k / 1024.0)
        .unwrap_or(f64::NAN)
}

fn stats(name: &str, vk: &MultiStarkVerifyingKey<SC>, proof: Option<&Proof<SC>>) {
    let per = &vk.inner.per_air;
    let cols: usize = per
        .iter()
        .map(|a| {
            a.params.width.main_widths().iter().sum::<usize>()
                + a.params.width.preprocessed.unwrap_or(0)
        })
        .sum();
    let max_int = per
        .iter()
        .map(|a| a.symbolic_constraints.interactions.len())
        .max()
        .unwrap();
    let sum_int: usize = per
        .iter()
        .map(|a| a.symbolic_constraints.interactions.len())
        .sum();
    let max_cons = per
        .iter()
        .map(|a| a.symbolic_constraints.constraints.constraint_idx.len())
        .max()
        .unwrap();
    let max_log_h = proof.map(|p| {
        p.trace_vdata
            .iter()
            .flatten()
            .map(|v| v.log_height)
            .max()
            .unwrap()
    });
    println!(
        "{name:<14} airs {:>3} | columns {:>5} | interactions/row: max per AIR {:>3}, sum {:>4} | max constraints per AIR {:>4} | max log height {:?}",
        per.len(),
        cols,
        max_int,
        sum_int,
        max_cons,
        max_log_h
    );
}

fn detail(
    name: &str,
    pk: &openvm_stark_backend::keygen::types::MultiStarkProvingKey<SC>,
    proof: &Proof<SC>,
) {
    for (i, a) in pk.per_air.iter().enumerate() {
        let h = proof.trace_vdata[i].as_ref().map(|v| v.log_height);
        let ints = a.vk.symbolic_constraints.interactions.len();
        if h.unwrap_or(0) >= 17 || ints >= 40 {
            println!(
                "    {name} air {i:>2} {:<32} log height {h:?} interactions {ints}",
                a.air_name
            );
        }
    }
}

fn timed<T>(label: &str, f: impl FnOnce() -> T) -> T {
    reset_peak();
    let t = Instant::now();
    let r = f();
    println!(
        "  {label:<34} {:>8.2} s   peak RSS {:>8.0} MiB",
        t.elapsed().as_secs_f64(),
        peak_mib()
    );
    r
}

/// Runs `f` `REPS` times; prints the minimum wall time and the largest peak RSS.
fn timed_rep<T>(label: &str, mut f: impl FnMut() -> T) -> T {
    let reps: usize = std::env::var("REPS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(3);
    let mut best = f64::INFINITY;
    let mut peak = 0f64;
    let mut out = None;
    for _ in 0..reps {
        reset_peak();
        let t = Instant::now();
        out = Some(f());
        best = best.min(t.elapsed().as_secs_f64());
        peak = peak.max(peak_mib());
    }
    println!("  {label:<34} {best:>8.2} s   peak RSS {peak:>8.0} MiB   (min of {reps})");
    out.unwrap()
}

fn main() {
    let pads: usize = std::env::args()
        .nth(1)
        .map(|s| s.parse().unwrap())
        .unwrap_or(0);
    let app = app_params_with_100_bits_security(24);
    let leaf = leaf_params_with_100_bits_security();
    let internal = internal_params_with_100_bits_security();
    check_param_compatibility(&app, &leaf, &internal);

    let kc = KernelCircuit::new(pads);
    let k_engine = Engine::new(app);
    let (kpk, kvk) = timed("kernel keygen", || kc.keygen(&k_engine));
    let b = examples::full();
    let (traces, left) = b.build_traces(&kc, &kvk, |_| {});
    assert!(left.is_empty());
    let kp = timed("kernel prove", || {
        circuit::prove(&k_engine, &kpk, &traces).unwrap()
    });
    k_engine.verify(&kvk, &kp).unwrap();
    let kvk = Arc::new(kvk);

    let link = timed("link keygen", || {
        AggProver::new(kvk.clone(), leaf.clone(), VerifierCircuitType::Leaf)
    });
    let j1 = timed("join-for-link keygen", || {
        AggProver::new(
            link.vk.clone(),
            internal.clone(),
            VerifierCircuitType::InternalForLeaf,
        )
    });
    let j2 = timed("recursive-join keygen", || {
        AggProver::new(
            j1.vk.clone(),
            internal.clone(),
            VerifierCircuitType::InternalRecursive,
        )
    });

    let lp = timed_rep("link prove (1 kernel child)", || {
        link.prove(std::slice::from_ref(&kp), ChildKind::Kernel)
            .unwrap()
    });
    let jp1 = timed_rep("join-for-link prove (2 children)", || {
        j1.prove(&[lp.clone(), lp.clone()], ChildKind::Standard)
            .unwrap()
    });
    let jp2 = timed_rep("recursive join prove (2 children)", || {
        j2.prove(&[jp1.clone(), jp1.clone()], ChildKind::Standard)
            .unwrap()
    });
    let jp3 = timed_rep("recursive join over itself (2)", || {
        j2.prove(&[jp2.clone(), jp2.clone()], ChildKind::RecursiveSelf)
            .unwrap()
    });
    j2.engine.verify(&j2.vk, &jp3).unwrap();

    println!("pads {pads}: kernel has {} AIRs", kc.num_airs());
    stats("kernel", &kvk, Some(&kp));
    stats("link", &link.vk, Some(&lp));
    stats("join-for-link", &j1.vk, Some(&jp1));
    stats("recursive join", &j2.vk, Some(&jp3));
    detail("link", &link.pk, &lp);
    detail("join-for-link", &j1.pk, &jp1);
    detail("recursive join", &j2.pk, &jp3);
    for (name, p) in [
        ("link", &lp),
        ("join-for-link", &jp1),
        ("recursive join", &jp3),
    ] {
        let bytes = openvm_stark_backend::codec::Encode::encode_to_vec(p)
            .map(|v| v.len())
            .unwrap_or(0);
        println!("  {name} proof size {:.0} KiB", bytes as f64 / 1024.0);
    }
}
