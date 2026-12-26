//! Count table contributions directly from a registry, without decoding certificates.
use eyre::{ensure, Result};
use serde_json::json;
use std::path::Path;
use std::time::Instant;
use vlean_circuit::KernelCircuit;
use vlean_dag::{Dag, ExpressionTag, StoreKind, Table};
use vlean_record::Registry;

fn histogram(dag: &Dag, c: &KernelCircuit) -> Result<Vec<usize>> {
    let s = dag
        .shapes()
        .iter()
        .map(|s| c.locate(&s.rule).map(|p| p.0).unwrap_or(0))
        .collect::<Vec<_>>();
    let mut a = Vec::new();
    for i in (0..dag.nodes()).step_by(65536) {
        let d = dag.load(Table::Nodes, i..(i + 65536).min(dag.nodes()))?;
        for j in 0..d.len() {
            let id = d.get(j, 0);
            let k = dag.shapes().partition_point(|s| s.rows.end <= id);
            ensure!(k < s.len(), "missing row");
            a.push(s[k]);
        }
    }
    Ok(a)
}
fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let r = Registry::open(Path::new(&args[0]), 4 << 30)?;
    let c = KernelCircuit::new();
    use openvm_stark_backend::StarkEngine;
    let engine = vlean_circuit::Engine::new(
        openvm_stark_sdk::config::app_params_with_100_bits_security(24),
    );
    let (_, vk) = c.keygen(&engine);
    let widths = vk
        .inner
        .per_air
        .iter()
        .map(|a| a.params.width.common_main)
        .collect::<Vec<_>>();
    let index = |k: &str| c.locate(k).unwrap().0;
    let tags = [
        index("expression-0"),
        index("expression-1"),
        index("expression-2"),
        index("expression-3"),
    ];
    let start = Instant::now();
    let mut cuts: Vec<(usize, usize)> = vec![];
    for ln in std::fs::read_to_string(&args[1])?
        .lines()
        .filter(|l| l.starts_with('{'))
    {
        let ev: serde_json::Value = serde_json::from_str(ln)?;
        if ev["event"] == "cut" {
            cuts.push((
                ev["units"][0].as_u64().unwrap() as usize,
                ev["units"][1].as_u64().unwrap() as usize,
            ))
        }
    }
    for (p, g) in r.partitions().iter().enumerate() {
        let base = p * r.partition_size();
        let airs = histogram(g, &c)?;
        let mut rd = g.reader();
        let expr = g.load(Table::Expressions, 0..g.table(Table::Expressions).count)?;
        for &(lo, hi) in cuts
            .iter()
            .filter(|(l, _)| *l >= base && *l < base + g.units() as usize)
        {
            let mut seen = vec![false; airs.len()];
            let mut counts = vec![0usize; widths.len()];
            let mut store_counts = vec![0usize; widths.len()];
            let mut total = 0;
            let mut objects = StoreKind::ALL
                .iter()
                .map(|k| vec![false; g.table(k.table()).count as usize])
                .collect::<Vec<_>>();
            for n in (lo - base)..(hi - base) {
                for id in rd.unit_nodes(n as u64)? {
                    if !std::mem::replace(&mut seen[id as usize], true) {
                        counts[airs[id as usize]] += 1;
                        total += 1;
                    }
                }
                for &k in StoreKind::ALL {
                    use StoreKind::*;
                    let pos = match k {
                        Expressions => 0,
                        Levels => index("level-store"),
                        LevelArrays => index("level-array-store"),
                        ExpressionArrays => index("expression-array-store"),
                        Slots => index("slot-store"),
                        AxiomSets => continue,
                    };
                    for id in rd.store(n as u64, k)?.objects {
                        if !std::mem::replace(&mut objects[k.code() as usize][id as usize], true) {
                            let air = if k == Expressions {
                                use ExpressionTag::*;
                                tags[match ExpressionTag::from_code(expr.get(id as usize, 0))? {
                                    Bvar => 0,
                                    Sort | Nat | Str => 1,
                                    Let | Proj => 3,
                                    _ => 2,
                                }]
                            } else {
                                pos
                            };
                            store_counts[air] += 1;
                        }
                    }
                }
            }
            let sum = |ns: &[usize]| {
                ns.iter()
                    .enumerate()
                    .skip(2)
                    .filter(|(_, n)| **n != 0)
                    .map(|(i, &n)| n.max(2).next_power_of_two() * widths[i])
                    .sum::<usize>()
            };
            let rule = sum(&counts);
            let stores = sum(&store_counts);
            println!(
                "{}",
                json!({"lo":lo,"hi":hi,"nodes":total,"rules":rule,"unmapped":counts[0],"store":stores,"expr":tags.map(|t|store_counts[t]),"elapsed":start.elapsed().as_secs_f64()})
            );
        }
    }
    Ok(())
}
