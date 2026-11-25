//! Lower bound for cuts of this fixed recorded DAG. Every reachable row must
//! be proved somewhere. From any such row, non-judgment premises stay local.
use super::*;

/// Use distinct expression descendants as well as structural rows in the
/// shortlist. These estimates have no role in the reported lower bounds.
fn expression_sketches(c: &Certificate) -> HashMap<u64, Sketch> {
    use vlean_cert::ExprNode::*;
    let mut sizes = HashMap::with_capacity(c.stores.expressions.rows.len());
    for r in &c.stores.expressions.rows {
        let id = r.id(c.stores.expressions.providers).unwrap();
        let mut s = Sketch::singleton(id * 2);
        let mut add = |child| {
            if let Some(prior) = sizes.get(&child) {
                s.include(prior);
            }
        };
        match r.node.node {
            Fvar { ty, .. } => add(ty),
            App {
                function: a,
                argument: b,
            }
            | Lam { domain: a, body: b }
            | Pi { domain: a, body: b } => {
                add(a);
                add(b);
            }
            Let { ty, value, body } => {
                add(ty);
                add(value);
                add(body);
            }
            Proj { target, .. } => add(target),
            _ => (),
        }
        sizes.insert(id, s);
    }
    sizes
}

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
    let expressions = expression_sketches(source);
    let mut distinct = vec![Sketch::default(); graph.len()];
    let mut by_rule = BTreeMap::new();
    while let Some((i, post)) = stack.pop() {
        if post {
            let r = &source.rules[i];
            let mut sketch = Sketch::singleton(i as u64 * 2 + 1);
            for (k, t) in &vlean_cert::schema::catalog().rule(&r.rule).unwrap().fields {
                if matches!(t, vlean_cert::schema::FieldType::Expression) {
                    if let Field::Integer(e) = r.fields[k] {
                        sketch.include(&expressions[&e]);
                    }
                }
            }
            for edge in &graph[i].premises {
                if graph[edge.provider].judgment.is_none() {
                    sketch.include(&distinct[edge.provider]);
                }
            }
            // Smaller harmonic denominator means a larger distinct footprint.
            let score: u64 = sketch.0.iter().map(|&r| (1u64 << 40) >> r).sum();
            let old = by_rule.entry(&r.rule).or_insert((score, i));
            *old = (*old).min((score, i));
            distinct[i] = sketch;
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
    drop(distinct);
    drop(expressions);
    let mut ranked: Vec<_> = by_rule.into_values().collect();
    ranked.sort_unstable();
    let mut candidates = BTreeSet::from([admitted, best]);
    candidates.extend(ranked.into_iter().take(8).map(|(_, i)| i));
    let mut samples = vec![];
    for root in candidates {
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
        tables.insert(vlean_circuit::RANGE16_AIR, 1 << 16);
        tables.insert(vlean_circuit::RANGE12_AIR, 1 << 12);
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
