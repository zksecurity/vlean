//! The step 3 report.

use std::collections::{BTreeMap, HashMap, HashSet};

use serde_json::{json, Value};

use crate::{Import, Kind};

fn percentiles(mut v: Vec<u64>) -> Value {
    if v.is_empty() {
        return json!(null);
    }
    v.sort_unstable();
    let p = |q: f64| v[((v.len() - 1) as f64 * q).round() as usize];
    json!({"n": v.len(), "p50": p(0.5), "p90": p(0.9), "p99": p(0.99), "max": v[v.len() - 1],
           "sum": v.iter().sum::<u64>()})
}

pub fn report(im: &mut Import) -> Value {
    let mut per_kind = BTreeMap::new();
    for k in Kind::ALL {
        let ds: Vec<_> = im.decls.iter().filter(|d| d.kind == k).collect();
        let distinct: HashSet<_> = ds.iter().map(|d| d.address).collect();
        per_kind.insert(
            format!("{k:?}"),
            json!({"declarations": ds.len(), "distinct_addresses": distinct.len(),
                   "size": percentiles(ds.iter().map(|d| d.size).collect())}),
        );
    }

    // Declarations sharing an address.
    let mut by_addr: HashMap<_, Vec<u32>> = HashMap::new();
    for (i, d) in im.decls.iter().enumerate() {
        by_addr.entry(d.address).or_default().push(i as u32);
    }
    let mut groups: Vec<Vec<u32>> = by_addr.into_values().filter(|g| g.len() > 1).collect();
    groups.sort_by_key(|g| std::cmp::Reverse(g.len()));
    let shared_decls: usize = groups.iter().map(|g| g.len()).sum();
    let examples: Vec<Value> = groups
        .iter()
        .take(25)
        .map(|g| {
            json!({"kind": format!("{:?}", im.decls[g[0] as usize].kind),
                   "names": g.iter().take(6).map(|&i| im.name_string(im.decls[i as usize].name)).collect::<Vec<_>>(),
                   "count": g.len()})
        })
        .collect();

    // Distinct expression digests (normal mode) among the hashed expressions.
    let mut digests: HashSet<[u32; 8]> = HashSet::new();
    for d in im.plain_digest.values().chain(im.ctx_digest.values()) {
        digests.insert(vlean_hash::to_u32s(d));
    }

    // Axiom sets.
    let mut usage: HashMap<u32, u64> = HashMap::new();
    for d in &im.decls {
        *usage.entry(d.axioms).or_default() += 1;
    }
    let mut sets: Vec<(u32, u64)> = usage.into_iter().collect();
    sets.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
    let sets_json: Vec<Value> = sets
        .iter()
        .take(40)
        .map(|&(id, n)| {
            json!({"declarations": n,
                   "axioms": im.axiom_sets[id as usize].iter().map(|&a| im.name_string(im.decls[a as usize].name)).collect::<Vec<_>>()})
        })
        .collect();

    let blocks = &im.blocks;
    let mut types_hist: BTreeMap<usize, u64> = BTreeMap::new();
    for b in blocks {
        *types_hist.entry(b.types).or_default() += 1;
    }
    let unresolved: Vec<Value> = im
        .skipped
        .unresolved
        .iter()
        .take(20)
        .map(|&(d, n)| json!([im.name_string(d), im.name_string(n)]))
        .collect();

    json!({
        "meta": im.meta,
        "export": {"lines": im.lines, "names": im.names.len(), "levels": im.levels.len(), "expressions": im.exprs.len()},
        "declarations": im.decls.len(),
        "per_kind": per_kind,
        "shared_addresses": {"groups": groups.len(), "declarations": shared_decls, "examples": examples},
        "distinct_expression_digests": digests.len(),
        "digest_memo_entries": {"plain": im.plain_digest.len(), "per_context": im.ctx_digest.len(), "contexts": im.contexts.len()},
        "axiom_sets": {"distinct_in_use": sets.len(), "interned": im.axiom_sets.len(), "by_use": sets_json},
        "blocks": {"count": blocks.len(), "nested": blocks.iter().filter(|b| b.nested).count(),
                   "types_per_block": types_hist,
                   "ctors_per_block": percentiles(blocks.iter().map(|b| b.ctors as u64).collect()),
                   "size": percentiles(blocks.iter().map(|b| b.size).collect()),
                   "reordered_recursor_blocks": im.reordered_recursor_blocks,
                   "unrecognised_recursors": im.unrecognised_recursors,
                   "type_order_mismatches": im.type_order_mismatches},
        "skipped": {"unsafe_or_partial": im.skipped.unsafe_or_partial, "unsupported": im.skipped.unsupported,
                    "unresolved (depend on unsupported or unresolved declarations)": im.skipped.unresolved.len(), "unresolved_examples": unresolved},
    })
}
