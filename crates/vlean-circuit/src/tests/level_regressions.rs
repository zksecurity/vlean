//! Kernel universe comparisons and instantiation, including generated recursor admission,
//! normal forms, and single-field AIR mutations.
use super::nested::Mutations;
use super::*;
use vlean_trace::lenient::{
    export::{self, Block},
    Check,
};

/// Accepted by the reference checker and by every AIR constraint and bus.
fn verdict(m: &Mutations, cert: &Certificate) -> Result<(), String> {
    let reference = vlean_refcheck::check(cert).map_err(|e| format!("refcheck: {e}"));
    let traces = match crate::witness::build(&m.circuit, cert, &m.vk) {
        Ok(t) => t.0,
        Err(e) => return Err(format!("witness: {e:#}; {reference:?}")),
    };
    let failing = m.failing_airs(&traces);
    let unbalanced = m.unbalanced_buses(&traces);
    let air = failing.is_empty() && unbalanced.is_empty();
    match (reference.is_ok(), air) {
        (true, true) => Ok(()),
        _ => Err(format!(
            "refcheck {:?}; failing airs {failing:?}; unbalanced buses {unbalanced:?}",
            reference.err()
        )),
    }
}

/// Full acceptance: also the STARK debugger, and the exported cores are the importer's.
fn accept(m: &Mutations, cert: &Certificate, text: &str, names: &[String]) {
    verdict(m, cert).unwrap();
    let traces = m.honest(cert);
    let reference = vlean_refcheck::check(cert).unwrap();
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::from_u32s(reference.export_root).to_vec()
    );
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(text)).unwrap();
    let names = names.iter().map(String::as_str).collect::<Vec<_>>();
    let cores = expected_exports(cert, &mut importer, &names)
        .into_iter()
        .map(|(_, core)| core)
        .collect::<Vec<_>>();
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::export_tree(&cores)
    );
}

/// `inductive I.{u} : Sort (max 1 u) | mk : B.{imax u 1} → I`, with `axiom B.{w} : Sort w`.
/// Lean 4.36.0 rejects the block in `check_recursors`: the recursor type applies
/// `I.mk.{u} : B.{max u 1} → I` (instantiated, so `mk_imax` ran) to `x : B.{imax u 1}`, and
/// `normalize (imax u 1) = max u 1` differs from `normalize (max u 1) = max 1 u`.
#[test]
fn generated_recursor_type_rejects_constructor_with_inequivalent_instantiated_field() {
    let make = |level: &str, skip: &[Check]| {
        let mut export = export::Export::new(INDUCTIVES);
        export.axiom("B", &["w"], "Sort w");
        let field = format!("B.{{{level}}} → I.{{u}}");
        let block = Block {
            universes: &["u"],
            params: 0,
            types: vec![("I", "Sort (max 1 u)", vec![("I.mk", field.as_str())])],
            nested: 0,
        };
        export.block(&block, skip, |_, _| ()).unwrap();
        export.text()
    };
    let text = make("imax u 1", &[Check::RecursorRules]);
    let names = export::last_block_members(&text);
    let port = export::port_verdict(&text).unwrap_err();
    assert!(
        format!("{port:?}").contains("application type mismatch"),
        "{port:?}"
    );
    assert!(export::certify_default(&text, &names).is_err());

    // Force emission of the exact failed argument comparison. Its Check application row looks
    // up a DefEq premise that cannot be provided in the symbolic universe context.
    let cert = export::certify(&text, &names, &[Check::RecursorRules, Check::ForgeDefEq]).unwrap();
    let m = Mutations::new();
    let traces = crate::witness::build(&m.circuit, &cert, &m.vk).unwrap().0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(m.unbalanced_buses(&traces), [Bus::DefEq as u16].into());
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("(check-app)") && error.contains("DefEq("),
        "{error}"
    );

    for level in ["max u 1", "max u u"] {
        let text = make(level, &[]);
        let names = export::last_block_members(&text);
        assert!(export::port_verdict(&text).is_ok());
        let cert = export::certify_default(&text, &names).unwrap();
        accept(&m, &cert, &text, &names);
    }
}

#[test]
fn inductive_publication_requires_recursor_typing_and_computation_checks() {
    let mut export = export::Export::new(INDUCTIVES);
    let block = Block {
        universes: &[],
        params: 0,
        types: vec![("I", "Type", vec![("I.mk", "I")])],
        nested: 0,
    };
    export.block(&block, &[], |_, _| ()).unwrap();
    let text = export.text();
    let names = export::last_block_members(&text);
    let cert = export::certify_default(&text, &names).unwrap();
    let m = Mutations::new();
    accept(&m, &cert, &text, &names);

    let mut missing_computation = cert.clone();
    let count = missing_computation.rules.len();
    missing_computation
        .rules
        .retain(|row| row.rule != "recursor-rule");
    assert!(missing_computation.rules.len() < count);
    let traces = crate::witness::build(&m.circuit, &missing_computation, &m.vk)
        .unwrap()
        .0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(
        m.unbalanced_buses(&traces),
        [Bus::RecursorRuleCheck as u16].into()
    );
    let error = vlean_refcheck::check(&missing_computation)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("missing generated recursor computation check"),
        "{error}"
    );

    let mut missing_type = cert;
    let row = missing_type
        .rules
        .iter()
        .find(|row| matches!(row.rule.as_str(), "adm-direct" | "adm-family"))
        .unwrap();
    let premise = if row.rule == "adm-direct" { 0 } else { 2 };
    let Some(Field::Integer(check_rank)) = row.fields.get(&format!("premise_{premise}_rank"))
    else {
        panic!("admission had no recursor type check");
    };
    let check_rank = *check_rank;
    let count = missing_type.rules.len();
    missing_type
        .rules
        .retain(|row| row.rule != "check-pi" || row.rank != Some(check_rank));
    assert!(missing_type.rules.len() < count);
    let traces = crate::witness::build(&m.circuit, &missing_type, &m.vk)
        .unwrap()
        .0;
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(m.unbalanced_buses(&traces), [Bus::Check as u16].into());
    let error = vlean_refcheck::check(&missing_type)
        .unwrap_err()
        .to_string();
    assert!(error.contains("Check("), "{error}");
}

/// Parameter order: K orders by position, the kernel by name.
#[test]
fn normalization_orders_universe_parameters_by_position() {
    let m = Mutations::new();
    for (universes, expect) in [(["v", "u"], true), (["u", "v"], false)] {
        let mut x = export::Export::new(PHASE);
        x.def(
            "f",
            &universes,
            "Sort (max v (u+1)) → Sort (imax v (u+1))",
            "fun (a : Sort (max v (u+1))) => a",
        );
        let text = x.text();
        let cert = export::certify_default(&text, &["f".to_owned()]);
        println!(
            "f.{{{}}}: recorder {:?}",
            universes.join(","),
            cert.as_ref().map(|_| ())
        );
        assert_eq!(cert.is_ok(), expect);
        if let Ok(cert) = cert {
            accept(&m, &cert, &text, &["f".to_owned()]);
        }
    }
}

/// Sharing: K instantiates with fresh arguments.
#[test]
fn instantiation_uses_fresh_universe_arguments() {
    let m = Mutations::new();
    for (name, ty, expect) in [
        ("d1", "Sort (max u 1)", true),
        ("d2", "Sort (imax u 1)", false),
    ] {
        let mut x = export::Export::new(PHASE);
        x.axiom("A", &["u"], "Sort (imax u 1)");
        x.def(name, &["u"], ty, "A.{u}");
        let text = x.text();
        let cert = export::certify_default(&text, &[name.to_owned()]);
        println!(
            "{name} : {ty} := A.{{u}}: recorder {:?}",
            cert.as_ref().map(|_| ())
        );
        assert_eq!(cert.is_ok(), expect);
        if let Ok(cert) = cert {
            accept(&m, &cert, &text, &[name.to_owned()]);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Single-field mutants of the level rules through the real AIR constraints.
//
// Every honest row of a level rule is copied with one field replaced and appended to the
// certificate. An appended copy has no consumer, so nothing but its own constraints and its own
// lookups can reject it. A copy that survives has locally valid constraints and provided premises.
// ---------------------------------------------------------------------------------------------

use p3_field::PrimeField32;
use std::collections::{BTreeMap, BTreeSet};
use vlean_cert::schema::{catalog, FieldType};

const LEVEL_RULES: &[&str] = &[
    "llt-", "lflat-", "lnorm-", "lnlist-", "ldom-", "ldomn-", "lmax-", "limax-", "loffset-",
    "linstls-", "linstas-", "geq-", "lvleqa-", "lz-", "lp-",
];

fn is_level_rule(rule: &str) -> bool {
    LEVEL_RULES.iter().any(|p| rule.starts_with(p)) || rule == "defeq-sort"
}

/// The honest certificate the sweep mutates: definitions and inductive blocks whose checks use
/// every level rule.
fn sweep_export() -> (String, Vec<String>) {
    let mut x = export::Export::new(INDUCTIVES);
    let mut names = Vec::new();
    // Pairs the kernel accepts as equal (from the exhaustive run), chosen for variety.
    let equal: &[(&str, &str)] = &[
        ("max u v", "max v u"),
        ("max u (max v u)", "max v u"),
        ("max (u+1) u", "u+1"),
        ("max 1 (u+1)", "u+1"),
        ("max 2 (max u 1)", "max u 2"),
        ("imax u (v+1)", "max u (v+1)"),
        ("imax 1 v", "v"),
        ("imax 0 v", "max v v"),
        ("imax u 0", "0"),
        ("imax u u", "u"),
        ("max (imax u v) (imax v u)", "max (imax v u) (imax u v)"),
        ("(max u v)+1", "max (v+1) (u+1)"),
        ("max (max u 1) (max v 2)", "max 2 (max v u)"),
        ("imax (max u v) (max v u)", "max u v"),
        ("max (imax u v) u", "max u (imax u v)"),
        ("imax (u+1) (imax v u)", "imax (u+1) (imax v u)"),
        (
            "max (imax (u+1) v) (imax u v)",
            "max (imax u v) (imax (u+1) v)",
        ),
        ("max 0 u", "u"),
        ("max u 0", "max u u"),
        ("max 3 (max (u+2) (v+4))", "max (v+4) (u+2)"),
    ];
    for (i, (a, b)) in equal.iter().enumerate() {
        let name = format!("eqv{i}");
        x.def(
            &name,
            &["u", "v"],
            &format!("Sort ({a}) → Sort ({b})"),
            &format!("fun (a : Sort ({a})) => a"),
        );
        names.push(name);
    }
    // Instantiation through every `mk_max` branch, argument arrays, and universe congruence
    // of an axiom: `P.{a,b} : Sort (max a b)`, `Q.{a,b} : Sort (imax a b)`, `W.{w} : Sort w`.
    x.axiom("SwP", &["a", "b"], "Sort (max a b)");
    x.axiom("SwQ", &["a", "b"], "Sort (imax a b)");
    x.axiom("SwW", &["w"], "Sort w");
    x.axiom("SwV", &["a", "b"], "SwW.{max a (b+1)}");
    let instances: &[(&str, &str, &str)] = &[
        ("SwP.{1,2}", "Sort 2", "explicit"),
        ("SwP.{u,0}", "Sort u", "zero-r"),
        ("SwP.{0,u}", "Sort u", "zero-l"),
        ("SwP.{u,max u v}", "Sort (max u v)", "absorb-r"),
        ("SwP.{max u v,v}", "Sort (max u v)", "absorb-l"),
        ("SwP.{u+2,u}", "Sort (u+2)", "offset"),
        ("SwQ.{u,v+1}", "Sort (max u (v+1))", "imax-pos"),
        ("SwQ.{1,v}", "Sort v", "imax-one"),
        ("SwQ.{u,imax u v}", "Sort (imax u (imax u v))", "imax-plain"),
    ];
    for (i, (value, ty, _)) in instances.iter().enumerate() {
        let name = format!("ins{i}");
        x.def(&name, &["u", "v"], ty, value);
        names.push(name);
    }
    let congruences: &[(&str, &str)] = &[
        ("SwW.{max u v}", "SwW.{max v u}"),
        ("SwV.{u,v}", "SwW.{max (v+1) u}"),
        ("SwW.{max (imax u (v+1)) v}", "SwW.{max v (max u (v+1))}"),
    ];
    for (i, (a, b)) in congruences.iter().enumerate() {
        let name = format!("cng{i}");
        x.def(
            &name,
            &["u", "v"],
            &format!("{a} → {b}"),
            &format!("fun (a : {a}) => a"),
        );
        names.push(name);
    }
    (x.text(), names)
}

fn sweep_blocks() -> Vec<(String, Vec<String>)> {
    // (result universe, field universe) with `is_geq` true, one per branch of `is_geq_core`.
    let geq: &[(&str, &str)] = &[
        ("max 1 (max u v)", "imax u v"),
        ("max (u+1) (v+1)", "max u v"),
        ("(max u v)+1", "u"),
        ("max (u+1) v", "imax v u"),
        ("u+2", "u+1"),
        ("max 1 (imax u v)", "v"),
        ("max 1 u", "0"),
        ("max 2 (u+1)", "max 1 u"),
        ("(imax u v)+1", "v+1"),
        ("max (v+1) (imax (u+1) v)", "v"),
    ];
    let mut out = Vec::new();
    for (i, (result, field)) in geq.iter().enumerate() {
        let mut x = export::Export::new(INDUCTIVES);
        let (a, ind, ctor) = (format!("FA{i}"), format!("FI{i}"), format!("FI{i}.mk"));
        x.axiom(&a, &["u", "v"], &format!("Sort ({field})"));
        let ty = format!("Sort ({result})");
        let cty = format!("{a}.{{u,v}} → {ind}.{{u,v}}");
        let block = Block {
            universes: &["u", "v"],
            params: 0,
            types: vec![(
                ind.as_str(),
                ty.as_str(),
                vec![(ctor.as_str(), cty.as_str())],
            )],
            nested: 0,
        };
        match x.block(&block, &[], |_, _| ()) {
            Ok(_) => {
                let text = x.text();
                let names = export::last_block_members(&text);
                out.push((text, names));
            }
            Err(e) => println!("block {i} ({result} >= {field}) not generated: {e}"),
        }
    }
    out
}

fn field_value(row: &RuleInstance, key: &str) -> Option<u64> {
    match row.fields.get(key) {
        Some(Field::Integer(n)) => Some(*n),
        _ => None,
    }
}

struct Sweep {
    accepted: usize,
    tried: usize,
    by_rule: BTreeMap<String, (usize, usize)>,
}

/// Append `mutants` to `cert`, build the traces and return the indices of the mutants whose row
/// satisfies every constraint and whose lookups are all provided.
fn surviving(
    m: &Mutations,
    cert: &Certificate,
    mutants: &[RuleInstance],
) -> Result<Vec<usize>, String> {
    fixpoint(m, cert, mutants).map(|(survivors, _)| survivors)
}

type RowKey = (String, Vec<(String, u64)>);

/// The surviving mutants, and every rule row of the extended certificate that is not in the
/// greatest consistent set (a constraint fails or a lookup has no surviving provider).
fn fixpoint(
    m: &Mutations,
    cert: &Certificate,
    mutants: &[RuleInstance],
) -> Result<(Vec<usize>, BTreeSet<RowKey>), String> {
    let mut extended = cert.clone();
    extended.rules.extend(mutants.iter().cloned());
    let traces = std::panic::catch_unwind(AssertUnwindSafe(|| {
        crate::witness::build(&m.circuit, &extended, &m.vk)
    }))
    .map_err(|p| format!("panic: {}", panic_message(&*p)))?
    .map_err(|e| format!("{e:#}"))?
    .0;
    // Per row: constraint failure, lookups (positive count) and provisions (negative count).
    type Key = (u16, Vec<F>);
    let half = F::ORDER_U32 / 2;
    let mut per_air: Vec<Vec<usize>> = Vec::new();
    let mut fails_of: Vec<bool> = Vec::new();
    let mut lookups_of: Vec<Vec<Key>> = Vec::new();
    let mut providers: HashMap<Key, Vec<usize>> = HashMap::new();
    for (air, trace) in traces.iter().enumerate() {
        let mut ids = Vec::new();
        if let Some(trace) = trace {
            let dag = &m.vk.inner.per_air[air].symbolic_constraints;
            let width = trace.matrix.width;
            let height = trace.matrix.values.len() / width;
            let rows = &trace.matrix.values;
            for i in 0..height {
                let next = (i + 1) % height;
                let values = vlean_spike::interactions::eval_all(
                    &dag.constraints.nodes,
                    &rows[i * width..(i + 1) * width],
                    &rows[next * width..(next + 1) * width],
                    &trace.public_values,
                    i == 0,
                    i + 1 == height,
                );
                let fails = dag
                    .constraints
                    .constraint_idx
                    .iter()
                    .any(|&node| values[node] != F::ZERO);
                let id = fails_of.len();
                let mut lookups = Vec::new();
                for interaction in &dag.interactions {
                    let count = values[interaction.count];
                    if count == F::ZERO {
                        continue;
                    }
                    let message: Vec<F> = interaction.message.iter().map(|&x| values[x]).collect();
                    let key = (interaction.bus_index, message);
                    if count.as_canonical_u32() > half {
                        providers.entry(key).or_default().push(id);
                    } else {
                        lookups.push(key);
                    }
                }
                fails_of.push(fails);
                lookups_of.push(lookups);
                ids.push(id);
            }
        }
        per_air.push(ids);
    }
    // Greatest set of rows that satisfy their constraints and whose lookups are provided by
    // rows of the set (provider multiplicities are free).
    let mut alive: Vec<bool> = fails_of.iter().map(|f| !f).collect();
    loop {
        let mut changed = false;
        for id in 0..alive.len() {
            if alive[id]
                && lookups_of[id].iter().any(|key| {
                    !providers
                        .get(key)
                        .is_some_and(|rows| rows.iter().any(|&r| alive[r]))
                })
            {
                alive[id] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // Locate each mutant's row by its input columns.
    let mut index: HashMap<RowKey, Vec<usize>> = HashMap::new();
    for (i, row) in mutants.iter().enumerate() {
        index.entry(key_of(row)).or_default().push(i);
    }
    let rules: BTreeSet<&str> = mutants.iter().map(|r| r.rule.as_str()).collect();
    let mut survivors = Vec::new();
    for rule in rules {
        let schema = catalog().rules.iter().find(|s| s.rule == rule).unwrap();
        let (air, rows) = rule_rows(&m.circuit, &traces, rule);
        let columns: Vec<(String, usize)> = schema
            .fields
            .iter()
            .filter(|(_, kind)| !matches!(kind, FieldType::Digest | FieldType::Digests))
            .map(|(name, _)| (name.clone(), witness_column(&m.circuit, rule, name)))
            .collect();
        let matrix = &traces[air].as_ref().unwrap().matrix;
        for r in rows {
            let values: Vec<(String, u64)> = columns
                .iter()
                .map(|(name, col)| {
                    (
                        name.clone(),
                        u64::from(matrix.values[r * matrix.width + col].as_canonical_u32()),
                    )
                })
                .collect();
            let Some(ids) = index.get(&(rule.to_owned(), values)) else {
                continue;
            };
            if alive[per_air[air][r]] {
                survivors.extend(ids.iter().copied());
            }
        }
    }
    survivors.sort_unstable();
    survivors.dedup();
    let mut dead = BTreeSet::new();
    let all: BTreeSet<&str> = extended.rules.iter().map(|r| r.rule.as_str()).collect();
    for rule in all {
        let Some(schema) = catalog().rules.iter().find(|s| s.rule == rule) else {
            continue;
        };
        let Some((air, _)) = m.circuit.locate(rule) else {
            continue;
        };
        if traces[air].is_none() {
            continue;
        }
        let (air, rows) = rule_rows(&m.circuit, &traces, rule);
        let columns: Option<Vec<(String, usize)>> = schema
            .fields
            .iter()
            .filter(|(_, kind)| !matches!(kind, FieldType::Digest | FieldType::Digests))
            .map(|(name, _)| try_column(&m.circuit, rule, name).map(|c| (name.clone(), c)))
            .collect();
        let columns = columns.unwrap_or_default();
        let matrix = &traces[air].as_ref().unwrap().matrix;
        for r in rows {
            if !alive[per_air[air][r]] {
                let values = columns
                    .iter()
                    .map(|(name, col)| {
                        (
                            name.clone(),
                            u64::from(matrix.values[r * matrix.width + col].as_canonical_u32()),
                        )
                    })
                    .collect();
                dead.insert((rule.to_owned(), values));
            }
        }
    }
    Ok((survivors, dead))
}

fn key_of(row: &RuleInstance) -> (String, Vec<(String, u64)>) {
    let schema = catalog().rules.iter().find(|s| s.rule == row.rule).unwrap();
    (
        row.rule.clone(),
        schema
            .fields
            .iter()
            .filter(|(_, kind)| !matches!(kind, FieldType::Digest | FieldType::Digests))
            .map(|(name, _)| (name.clone(), field_value(row, name).unwrap()))
            .collect(),
    )
}

fn sweep_certificate(m: &Mutations, cert: &Certificate, sweep: &mut Sweep, label: &str) {
    let honest: BTreeSet<_> = cert
        .rules
        .iter()
        .filter(|r| is_level_rule(&r.rule))
        .map(key_of)
        .collect();
    let nlevels = cert.stores.levels.rows.len() as u64;
    let narrays = cert.stores.level_arrays.rows.len() as u64;
    assert_eq!(cert.stores.levels.providers, 1);
    assert_eq!(cert.stores.level_arrays.providers, 1);
    let mut mutants: Vec<RuleInstance> = Vec::new();
    let mut seen = BTreeSet::new();
    for row in cert.rules.iter().filter(|r| is_level_rule(&r.rule)) {
        let schema = catalog().rules.iter().find(|s| s.rule == row.rule).unwrap();
        for (name, kind) in &schema.fields {
            let Some(current) = field_value(row, name) else {
                continue;
            };
            let candidates: Vec<u64> = match kind {
                FieldType::Level => (0..nlevels).collect(),
                FieldType::LevelArray => (0..narrays).collect(),
                FieldType::Natural => vec![0, 1, 2, 3, current + 1, current.saturating_sub(1)],
                _ => continue,
            };
            for value in candidates {
                if value == current {
                    continue;
                }
                let mut mutant = row.clone();
                mutant.fields.insert(name.clone(), Field::Integer(value));
                let key = key_of(&mutant);
                if honest.contains(&key) || !seen.insert(key) {
                    continue;
                }
                mutants.push(mutant);
            }
        }
    }
    println!(
        "{label}: {} level rows, {nlevels} levels, {narrays} level arrays, {} mutants",
        cert.rules.iter().filter(|r| is_level_rule(&r.rule)).count(),
        mutants.len()
    );
    for (chunk_index, chunk) in mutants.chunks(4000).enumerate() {
        let survivors = match surviving(m, cert, chunk) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{label}: chunk {chunk_index} failed to build ({e}); retrying smaller chunks"
                );
                // Fall back to smaller chunks.
                let mut all = Vec::new();
                for (j, small) in chunk.chunks(100).enumerate() {
                    match surviving(m, cert, small) {
                        Ok(s) => all.extend(s.into_iter().map(|i| j * 100 + i)),
                        Err(_) => {
                            for (k, one) in small.iter().enumerate() {
                                if let Ok(s) = surviving(m, cert, std::slice::from_ref(one)) {
                                    all.extend(s.into_iter().map(|_| j * 100 + k));
                                }
                            }
                        }
                    }
                }
                all
            }
        };
        for row in chunk {
            sweep.by_rule.entry(row.rule.clone()).or_default().0 += 1;
        }
        sweep.tried += chunk.len();
        for i in survivors {
            let row = &chunk[i];
            sweep.by_rule.entry(row.rule.clone()).or_default().1 += 1;
            sweep.accepted += 1;
        }
    }
}

/// Every honest certificate of the sweep is accepted, and its single-field level mutants are run
/// through the constraints and lookups.
#[test]
fn honest_level_rows_and_their_unconsumed_mutants() {
    let m = Mutations::new();
    let mut sweep = Sweep {
        accepted: 0,
        tried: 0,
        by_rule: BTreeMap::new(),
    };
    let mut rules_seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut certs: Vec<(String, Certificate)> = Vec::new();
    let (text, names) = sweep_export();
    for name in &names {
        match export::certify_default(&text, std::slice::from_ref(name)) {
            Ok(cert) => certs.push((name.clone(), cert)),
            Err(e) => println!("{name}: recorder refuses: {e}"),
        }
    }
    for (i, (text, names)) in sweep_blocks().into_iter().enumerate() {
        match export::certify_default(&text, &names) {
            Ok(cert) => certs.push((format!("block{i}"), cert)),
            Err(e) => println!("block {i}: recorder refuses: {e}"),
        }
    }
    for (label, cert) in &certs {
        verdict(&m, cert).unwrap_or_else(|e| panic!("{label}: honest certificate rejected: {e}"));
        for row in cert.rules.iter().filter(|r| is_level_rule(&r.rule)) {
            *rules_seen.entry(row.rule.clone()).or_default() += 1;
        }
        sweep_certificate(&m, cert, &mut sweep, label);
    }
    println!("honest level rows by rule: {rules_seen:?}");
    let missing: Vec<&str> = catalog()
        .rules
        .iter()
        .map(|s| s.rule.as_str())
        .filter(|r| is_level_rule(r) && !rules_seen.contains_key(*r))
        .collect();
    println!("level rules with no honest row in the sweep: {missing:?}");
    println!(
        "mutants tried {}, surviving {}",
        sweep.tried, sweep.accepted
    );
    println!("by rule (tried, surviving): {:?}", sweep.by_rule);
    assert!(!rules_seen.is_empty());
    assert!(sweep.tried > sweep.accepted);
}

/// All single-field mutants of the level rows of `cert` (as in the sweep).
fn level_mutants(cert: &Certificate) -> Vec<RuleInstance> {
    let honest: BTreeSet<_> = cert
        .rules
        .iter()
        .filter(|r| is_level_rule(&r.rule))
        .map(key_of)
        .collect();
    let nlevels = cert.stores.levels.rows.len() as u64;
    let narrays = cert.stores.level_arrays.rows.len() as u64;
    let mut mutants = Vec::new();
    let mut seen = BTreeSet::new();
    for row in cert.rules.iter().filter(|r| is_level_rule(&r.rule)) {
        let schema = catalog().rules.iter().find(|s| s.rule == row.rule).unwrap();
        for (name, kind) in &schema.fields {
            let Some(current) = field_value(row, name) else {
                continue;
            };
            let candidates: Vec<u64> = match kind {
                FieldType::Level => (0..nlevels).collect(),
                FieldType::LevelArray => (0..narrays).collect(),
                FieldType::Natural => vec![0, 1, 2, 3, current + 1, current.saturating_sub(1)],
                _ => continue,
            };
            for value in candidates {
                let mut mutant = row.clone();
                mutant.fields.insert(name.clone(), Field::Integer(value));
                let key = key_of(&mutant);
                if value != current && !honest.contains(&key) && seen.insert(key) {
                    mutants.push(mutant);
                }
            }
        }
    }
    mutants
}

/// Two derivations that need a false level fact: the certificate a prover writes by asserting it
/// (recorded with lenient switches), and whether any single-field variant of its level rows,
/// together with the others, repairs it.
#[test]
fn forged_level_rows_cannot_repair_rejected_derivations() {
    use vlean_trace::lenient::cases::{forgeries, forgery_export, forgery_skip};
    let m = Mutations::new();
    let mut x = export::Export::new(PHASE);
    x.def(
        "f",
        &["u", "v"],
        "Sort (max u (imax u v)) → Sort (max u v)",
        "fun (a : Sort (max u (imax u v))) => a",
    );
    let text = x.text();
    println!(
        "f, honest recorder: {:?}",
        export::certify_default(&text, &["f".to_owned()]).map(|_| ())
    );
    let f = export::certify(
        &text,
        &["f".to_owned()],
        &[Check::LevelEquivalence, Check::ForgeLevelLeq],
    )
    .unwrap();
    let forgery = forgeries()
        .into_iter()
        .find(|f| f.name == "imax_field_universe_forged_leq")
        .unwrap();
    let built = forgery_export(&forgery);
    built.generation.as_ref().unwrap();
    let names = export::last_block_members(&built.text);
    println!("I, port verdict: {:?}", export::port_verdict(&built.text));
    let i = export::certify(&built.text, &names, &forgery_skip(&forgery)).unwrap();
    for (label, cert) in [("f", &f), ("I", &i)] {
        println!(
            "{label}: K verdict on the forged certificate: {:?}",
            verdict(&m, cert)
        );
        let (_, dead) = fixpoint(&m, cert, &[]).unwrap();
        println!(
            "{label}: rows outside the consistent set: {:?}",
            dead.iter().map(|d| d.0.clone()).collect::<Vec<_>>()
        );
        let mutants = level_mutants(cert);
        let mut repaired = BTreeSet::new();
        let mut survivors = 0;
        for chunk in mutants.chunks(4000) {
            let (alive, still_dead) = fixpoint(&m, cert, chunk).unwrap();
            survivors += alive.len();
            for d in &dead {
                if !still_dead.contains(d) {
                    repaired.insert(d.clone());
                }
            }
        }
        println!("{label}: {} mutants of {} level rows, {survivors} survive, repaired rows: {repaired:?}",
            mutants.len(), cert.rules.iter().filter(|r| is_level_rule(&r.rule)).count());
        assert!(!dead.is_empty());
        assert!(repaired.is_empty());
    }
}

fn try_column(circuit: &KernelCircuit, rule: &str, name: &str) -> Option<usize> {
    let (air, member) = circuit.locate(rule)?;
    match &circuit.tables[air - 2] {
        crate::Table::Single(spec) => spec.input_column(name),
        crate::Table::Group(group) => {
            let member = member?;
            Some(group.member_columns(member)[group.members()[member].input_column(name)?])
        }
    }
}
