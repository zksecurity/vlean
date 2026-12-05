//! Opt-in, bounded Init witness QA. Run under a 10 GB systemd scope, without proving.
//! Generate the plan with support/select_init_sample.py COMPARISON_DIRECTORY OUTPUT_JSON.
//! Set INIT_QA_PLAN, INIT_QA_EXPORT and INIT_QA_CHUNK (80 planned units per chunk).
use super::*;
use nested::Mutations;
use std::{fs::File, io::BufReader, time::Instant};

#[test]
#[ignore = "requires the full Init export and an explicit bounded sample plan"]
fn init_sample_satisfies_kernel_constraints_and_buses() {
    let plan: Vec<serde_json::Value> =
        serde_json::from_reader(File::open(std::env::var("INIT_QA_PLAN").unwrap()).unwrap())
            .unwrap();
    let chunk: usize = std::env::var("INIT_QA_CHUNK").unwrap().parse().unwrap();
    let selected: HashMap<usize, _> = plan
        .into_iter()
        .skip(chunk * 80)
        .take(80)
        .map(|p| (p["index"].as_u64().unwrap() as usize, p))
        .collect();
    let (mut env, decls, mut importer) = env::load_with_import(BufReader::new(
        File::open(std::env::var("INIT_QA_EXPORT").unwrap()).unwrap(),
    ))
    .unwrap();
    let mut boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    drop(importer);
    let m = Mutations::new();
    let mut failures = 0;
    for (index, decl) in decls.into_iter().enumerate() {
        let members = match &decl {
            env::Declaration::Simple(c) => vec![c],
            env::Declaration::Inductive { types, ctors, recs } => {
                types.iter().chain(ctors).chain(recs).collect()
            }
        };
        if let Some(p) = selected.get(&index) {
            let start = Instant::now();
            let mut result = serde_json::json!({"index":index,"category":p["category"],"recorded_rows":p["rows"],"unit":env.name_string(members[0].name)});
            if p["rows"].as_u64().unwrap() > 20000 {
                result["status"] = "skip_rows".into();
            } else {
                let cert =
                    vlean_trace::certificate::emit_unit(&mut env, &mut boundary, &decl, 20000)
                        .unwrap();
                vlean_refcheck::check(&cert).unwrap();
                let routes: Vec<_> = cert
                    .rules
                    .iter()
                    .filter(|r| match r.rule.as_str() {
                        "red-iota" | "red-iota-succ" | "red-iota-string" | "red-iota-eta" => {
                            number(r, "certificate") == 1
                        }
                        "red-quot-lift" => number(r, "check_rep") == 1,
                        "projection-guard-fields" | "defeq-eta" | "defeq-struct" | "defeq-unit" => {
                            true
                        }
                        _ => false,
                    })
                    .map(|r| r.rule.clone())
                    .collect::<std::collections::BTreeSet<_>>()
                    .into_iter()
                    .collect();
                let traces = m.circuit.traces(&cert, &m.vk).unwrap();
                let airs = m.failing_airs(&traces);
                let buses = m.unbalanced_buses(&traces);
                result["rows"] = cert.rules.len().into();
                result["routes"] = serde_json::json!(routes);
                result["tables"] = serde_json::json!(airs);
                result["buses"] = serde_json::json!(buses);
                result["status"] = if airs.is_empty() && buses.is_empty() {
                    "passed"
                } else {
                    failures += 1;
                    "failed"
                }
                .into();
                if !airs.is_empty() {
                    // Identify the exact table, trace row and symbolic constraint index.
                    let mut details = vec![];
                    for (air, t) in traces.iter().enumerate() {
                        if let Some(t) = t {
                            let dag = &m.vk.inner.per_air[air].symbolic_constraints.constraints;
                            let width = t.matrix.width;
                            let height = t.matrix.values.len() / width;
                            for i in 0..height {
                                let vals = vlean_prove::kernel::interactions::eval_all(
                                    &dag.nodes,
                                    &t.matrix.values[i * width..(i + 1) * width],
                                    &t.matrix.values[((i + 1) % height) * width
                                        ..(((i + 1) % height) + 1) * width],
                                    &t.public_values,
                                    i == 0,
                                    i + 1 == height,
                                );
                                for (constraint, &node) in dag.constraint_idx.iter().enumerate() {
                                    if vals[node] != F::ZERO {
                                        details.push(serde_json::json!({"table":m.circuit.air_name(air),"row":i,"constraint":constraint}));
                                    }
                                }
                            }
                        }
                    }
                    result["constraints"] = serde_json::json!(details);
                }
            }
            result["ms"] = (start.elapsed().as_millis() as u64).into();
            println!("INIT-QA {result}");
        }
        for c in members {
            env.add(c.clone());
        }
        if selected.keys().max().is_none_or(|&last| index >= last) {
            break;
        }
    }
    assert_eq!(failures, 0);
}
