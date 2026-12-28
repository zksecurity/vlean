//! Place expensive judgment providers in dependency order. Small providers and
//! structural operations are copied into the pieces that need them.
use super::*;

struct Group {
    rows: BTreeSet<usize>,
    roots: Vec<usize>,
    exports: BTreeSet<usize>,
}

/// DFS postorder keeps adjacent subderivations together. A capped sum of child
/// weights identifies cheap cones worth duplicating. Overcounting shared rows
/// here can introduce an extra boundary but cannot change a checked premise.
fn order(d: &Derivation<'_>) -> (Vec<usize>, Vec<bool>) {
    let n = d.graph.len();
    let mut stack = vec![(d.admitted, false)];
    let mut seen = vec![false; n];
    let mut weight = vec![0u16; n];
    let mut eligible = vec![false; n];
    let mut roots = vec![];
    while let Some((i, post)) = stack.pop() {
        if post {
            let w = d.graph[i]
                .premises
                .iter()
                .fold(1u16, |w, e| w.saturating_add(weight[e.provider]));
            weight[i] = w;
            if i == d.admitted || (d.graph[i].judgment.is_some() && w >= 512) {
                eligible[i] = true;
                roots.push(i);
            }
        } else if !std::mem::replace(&mut seen[i], true) {
            stack.push((i, true));
            stack.extend(
                d.graph[i]
                    .premises
                    .iter()
                    .rev()
                    .map(|e| (e.provider, false)),
            );
        }
    }
    (roots, eligible)
}

fn pack(
    d: &Derivation<'_>,
    roots: &[usize],
    eligible: &[bool],
    limit: usize,
    outputs: &[usize],
) -> Result<Vec<Group>> {
    let mut groups = vec![];
    let mut included = vec![usize::MAX; d.graph.len()];
    let mut owner = vec![usize::MAX; d.graph.len()];
    let mut rows = Vec::new();
    let mut current = Vec::new();
    let finish = |rows: &mut Vec<usize>, current: &mut Vec<usize>, groups: &mut Vec<Group>| {
        groups.push(Group {
            rows: rows.drain(..).collect(),
            roots: std::mem::take(current),
            exports: Default::default(),
        });
    };
    for &root in roots {
        loop {
            let before = rows.len();
            let mut stack = vec![root];
            while let Some(i) = stack.pop() {
                if included[i] == groups.len() {
                    continue;
                }
                included[i] = groups.len();
                rows.push(i);
                stack.extend(
                    d.graph[i]
                        .premises
                        .iter()
                        .map(|e| e.provider)
                        .filter(|&p| !eligible[p]),
                );
            }
            if rows.len() <= limit || before == 0 {
                current.push(root);
                owner[root] = groups.len();
                break;
            }
            rows.truncate(before);
            finish(&mut rows, &mut current, &mut groups);
        }
    }
    finish(&mut rows, &mut current, &mut groups);
    for i in 0..groups.len() {
        let mut crossings = Vec::new();
        for &row in &groups[i].rows {
            for e in &d.graph[row].premises {
                if eligible[e.provider]
                    && owner[e.provider] != i
                    && !d.published.contains_key(&e.provider)
                {
                    ensure!(
                        owner[e.provider] < i && e.premise.is_some(),
                        "invalid crossing edge"
                    );
                    crossings.push((owner[e.provider], e.provider));
                }
            }
        }
        for (j, p) in crossings {
            groups[j].exports.insert(p);
        }
    }
    for &id in outputs {
        groups[owner[id]].exports.insert(id);
    }
    Ok(groups)
}

/// Select boundaries once from exact successful lookups. Measure and deliver
/// witnesses serially. A failed cost preflight reports the bin to subdivide.
pub fn partition(
    source: &Certificate,
    budget: Budget,
    target_rows: usize,
    target_mib: u64,
    costs: &KernelCosts,
    mut accept: impl FnMut(Piece) -> Result<()>,
) -> Result<CheckedBatch> {
    ensure!(target_rows > 0, "initial piece row target must be positive");
    ensure!(
        target_mib > 0 && target_mib <= budget.memory_mib,
        "preferred memory target must be positive and within the hard budget"
    );
    let expected = vlean_refcheck::check(source)?;
    let graph = dependencies::replay(source)?;
    let admitted = source
        .rules
        .iter()
        .position(|r| r.rule.starts_with("adm-"))
        .unwrap();
    let mut d = Derivation {
        source: Cow::Borrowed(source),
        graph,
        admitted,
        published: BTreeMap::new(),
    };
    let (roots, eligible) = order(&d);
    let groups = pack(
        &d,
        &roots,
        &eligible,
        target_rows.min(budget.rows as usize),
        &[admitted],
    )?;
    eprintln!(
        "partition: {} groups, {} judgment and admission roots",
        groups.len(),
        roots.len()
    );
    let mut pending = std::collections::VecDeque::from(groups);
    let mut i = 0;
    while let Some(g) = pending.pop_front() {
        ensure!(
            g.rows.len() as u64 <= budget.rows,
            "piece atom at row {} exceeds {} rows: {} rows",
            g.roots[0],
            budget.rows,
            g.rows.len()
        );
        let exports: Vec<_> = g.exports.into_iter().collect();
        ensure!(!exports.is_empty(), "disconnected group");
        let (certificate, checked) = d.materialize_batch(&g.rows, &exports)?;
        let cost = costs.measure(&certificate)?;
        eprintln!(
            "group {i}: {} rows, {} cells, {} imports, {} exports",
            cost.rows,
            cost.padded_cells,
            checked.imports.len(),
            exports.len()
        );
        // A preferred target can expose a cheaper complete plan even if one
        // indivisible group misses that target. Every leaf still has to meet
        // the original hard budget before it is accepted.
        let target = Budget {
            memory_mib: target_mib,
            ..budget
        };
        if g.roots.len() > 1 && cost.check_memory_and_interactions(target).is_err() {
            drop(certificate);
            drop(checked);
            let limit = g.rows.len().div_ceil(2);
            let smaller = pack(&d, &g.roots, &eligible, limit, &exports)?;
            ensure!(smaller.len() > 1, "cost refinement did not split group");
            for group in smaller.into_iter().rev() {
                pending.push_front(group);
            }
            continue;
        }
        cost.check_memory_and_interactions(budget)?;
        i += 1;
        for (&id, core) in exports.iter().zip(&checked.exports) {
            if id == admitted {
                ensure!(
                    expected.exports == checked.exports,
                    "changed declaration export"
                );
            } else {
                d.published.insert(id, vlean_hash::to_u32s(&core.digest()));
            }
        }
        accept(Piece {
            certificate,
            checked,
            cost,
        })?;
    }
    Ok(expected)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs::File, io::BufReader, path::Path};

    #[test]
    fn partition_replays_a_recorded_dag_with_shared_providers() -> Result<()> {
        let file =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/bytearray-extract-append.bin");
        let c = Certificate::read(
            BufReader::new(File::open(file)?),
            vlean_cert::Format::Bincode,
            1 << 24,
        )?;
        let costs = KernelCosts::new();
        let mut witnesses = vec![];
        let expected = partition(
            &c,
            Budget {
                rows: 2500,
                memory_mib: 10240,
            },
            600,
            10240,
            &costs,
            |p| {
                ensure!(p.cost.rows <= 2500, "row preflight");
                witnesses.push(p.certificate);
                Ok(())
            },
        )?;
        ensure!(witnesses.len() > 1, "expected split");
        let refs = witnesses.iter().collect::<Vec<_>>();
        ensure!(
            vlean_refcheck::check(&glue(&refs)?)?.exports == expected.exports,
            "reassembled export"
        );
        Ok(())
    }
}
