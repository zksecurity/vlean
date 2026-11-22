//! Lower bound for cuts of this fixed recorded DAG. Every reachable row must
//! be proved somewhere. From any such row, non-judgment premises stay local.
use super::*;

pub fn mandatory_cost(source: &Certificate, costs: &KernelCosts) -> Result<serde_json::Value> {
    let checked = vlean_refcheck::check(source)?;
    let graph = dependencies::replay(source)?;
    let admitted = source
        .rules
        .iter()
        .position(|r| r.rule.starts_with("adm-"))
        .unwrap();
    let mut stack = vec![(admitted, false)];
    let mut seen = vec![false; graph.len()];
    let mut weight = vec![0u64; graph.len()];
    let mut best = admitted;
    while let Some((i, post)) = stack.pop() {
        if post {
            weight[i] = graph[i]
                .premises
                .iter()
                .filter(|e| graph[e.provider].judgment.is_none())
                .fold(1u64, |n, e| n.saturating_add(weight[e.provider]));
            if weight[i] > weight[best] {
                best = i;
            }
        } else if !std::mem::replace(&mut seen[i], true) {
            stack.push((i, true));
            stack.extend(graph[i].premises.iter().map(|e| (e.provider, false)));
        }
    }
    let mut samples = vec![];
    for root in BTreeSet::from([admitted, best]) {
        let mut todo = vec![root];
        let mut forced = BTreeSet::new();
        while let Some(i) = todo.pop() {
            if forced.insert(i) {
                todo.extend(
                    graph[i]
                        .premises
                        .iter()
                        .filter(|e| graph[e.provider].judgment.is_none())
                        .map(|e| e.provider),
                );
            }
        }
        // The rank fields are irrelevant for counting mandatory store nodes.
        // This restricted store is only an inventory; no proof uses it.
        let boundary = MixedBoundary {
            imports: vec![],
            exports: if root == admitted {
                vec![ExportEntry::Declaration(source.exports[0])]
            } else {
                vec![]
            },
        };
        let rows = forced.iter().map(|&i| source.rules[i].clone()).collect();
        let inv = vlean_circuit::repack_stores(stores::restrict(source, rows, boundary))?;
        let mut hist: BTreeMap<String, u64> = BTreeMap::new();
        for row in &inv.rules {
            *hist.entry(row.rule.clone()).or_default() += 1;
        }
        for row in &inv.stores.expressions.rows {
            *hist.entry(format!("expression-{}", row.tag)).or_default() += 1;
        }
        let mut tables = BTreeMap::new();
        for (name, n) in hist {
            let (table, _) = costs
                .circuit
                .locate(&name)
                .ok_or_else(|| eyre::eyre!("unknown K table {name}"))?;
            *tables.entry(table).or_insert(0u64) += n;
        }
        tables.insert(0, 65536);
        let cells = tables
            .into_iter()
            .map(|(t, n)| {
                n.next_power_of_two() * costs.vk.inner.per_air[t].params.width.common_main as u64
            })
            .sum::<u64>();
        samples.push(serde_json::json!({"row":root,"rule":source.rules[root].rule,"forced_rows":forced.len(),
            "expressions":inv.stores.expressions.rows.len(),"mandatory_cells_lower_bound":cells,"modeled_floor_mib":Budget::padded_mib(cells)}));
    }
    let c = checked.exports[0];
    Ok(
        serde_json::json!({"samples":samples,"source_rows":source.rules.len(),"source_imports":checked.imports.len(),
        "source_export_triple":[c.address,c.info,c.axioms]}),
    )
}
