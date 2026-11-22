//! Diagnostic (row-anomaly report): kernel-step counters of the port's decision phase only.
//! Usage: port-steps EXPORT.ndjson INDEX... (indices in increasing order). One JSON line each.
use std::io::BufReader;
use vlean_trace::{
    env::{self, Declaration},
    expr::step_counters,
    tc::{Options, TypeChecker},
};
fn members(d: &Declaration) -> Vec<&vlean_trace::env::ConstInfo> {
    match d {
        Declaration::Simple(c) => vec![c],
        Declaration::Inductive { types, ctors, recs } => types.iter().chain(ctors).chain(recs).collect(),
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let t0 = std::time::Instant::now();
    let (mut env, decls) = env::load(BufReader::new(std::fs::File::open(&a[1]).unwrap())).unwrap();
    eprintln!("loaded {} decls in {:.1}s", decls.len(), t0.elapsed().as_secs_f64());
    let mut next = 0;
    for idx in a[2..].iter().map(|s| s.parse::<usize>().unwrap()) {
        for d in &decls[next..idx] {
            for c in members(d) {
                env.add(c.clone());
            }
        }
        next = idx + 1;
        let Declaration::Simple(c) = &decls[idx] else { panic!("not simple") };
        let name = env.name_string(c.name);
        let mut best = None;
        for rep in 0..5 {
            let cp = env.store.checkpoint();
            step_counters::reset();
            let t = std::time::Instant::now();
            let (r, stats) = {
                let mut tc = TypeChecker::new(&mut env, Options { unfold_theorems: false });
                let r = tc.check_simple(c);
                (r, tc.stats)
            };
            let ms = t.elapsed().as_secs_f64() * 1e3;
            let sc = step_counters::snapshot();
            env.store.rollback(cp);
            if rep == 0 || ms < best.as_ref().map(|b: &(f64, _, _, _)| b.0).unwrap() {
                best = Some((ms, r.is_ok(), stats, sc));
            }
        }
        let (ms, ok, stats, sc) = best.unwrap();
        let mut counts: std::collections::BTreeMap<String, u64> =
            stats.counts.iter().map(|(k, v)| (k.to_string(), *v)).collect();
        for (i, n) in step_counters::NAMES.iter().enumerate() {
            counts.insert(n.to_string(), sc[i]);
        }
        let unfolded: Vec<String> = stats.unfolded_constants.iter().map(|n| env.name_string(*n)).collect();
        println!(
            "{}",
            serde_json::json!({"index": idx, "name": name, "ok": ok, "port_min_ms": ms, "counts": counts, "unfolded_constants": unfolded})
        );
        for m in members(&decls[idx]) {
            env.add(m.clone());
        }
    }
}
