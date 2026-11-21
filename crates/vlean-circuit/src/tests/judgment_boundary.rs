use super::*;
use std::sync::{Mutex, OnceLock};
use vlean_cert::{ArrayNode, ExpressionArray, Fields, Format};
use vlean_refcheck::{CheckedBatch, Error};

#[path = "../../../vlean-refcheck/tests/replay/judgment_boundary.rs"]
mod judgment_boundary;
#[path = "../../../vlean-refcheck/tests/replay/judgment_boundary_projection.rs"]
mod judgment_boundary_projection;

fn check(cert: &Certificate) -> Result<CheckedBatch, Error> {
    let native = vlean_refcheck::check(cert);
    static CIRCUIT: OnceLock<
        Mutex<(
            KernelCircuit,
            openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<vlean_spike::SC>,
        )>,
    > = OnceLock::new();
    let guard = CIRCUIT
        .get_or_init(|| {
            let circuit = KernelCircuit::new();
            let (_, vk) = circuit.keygen(&engine());
            Mutex::new((circuit, vk))
        })
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let (circuit, vk) = &*guard;
    if let Err(error) = &native {
        match cert.validate_widths() {
            Err(width) => eprintln!("boundary width refusal: {error} ({width})"),
            Ok(()) => match crate::witness::build(circuit, cert, vk) {
                Ok((traces, _)) => {
                    // The debugger sees even traces with unbalanced lookup counts.
                    reject_trace(&engine(), circuit, &traces, &error.to_string());
                    eprintln!("boundary debugger refusal: {error}");
                }
                Err(witness) => eprintln!("boundary witness refusal: {error} ({witness})"),
            },
        }
        return native;
    }
    let batch = native.as_ref().unwrap();
    let traces = circuit
        .traces(cert, vk)
        .expect("kernel trace for positive replay case");
    engine().debug(&circuit.airs(), &proving_ctx(&traces));
    for (index, digest) in [
        (IMPORTS_AIR, batch.import_chain),
        (EXPORTS_AIR, batch.export_root),
    ] {
        assert_eq!(
            traces[index].as_ref().unwrap().public_values,
            hash::from_u32s(digest)
        );
    }
    native
}

fn emit(text: &str, names: &[&str]) -> (Certificate, vlean_import::Import) {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(text)).unwrap();
    let (env, ds) = env::load(Cursor::new(text)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let names = names.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let cert = emit_selected(env, ds, boundary, &names).unwrap();
    (cert, source)
}

fn n(row: &RuleInstance, name: &str) -> u64 {
    let Field::Integer(value) = row.fields[name] else {
        panic!("expected integer {name}")
    };
    value
}

fn row_mut<'a>(cert: &'a mut Certificate, rule: &str) -> &'a mut RuleInstance {
    cert.rules.iter_mut().find(|row| row.rule == rule).unwrap()
}

fn set(row: &mut RuleInstance, field: &str, value: u64) {
    *row.fields.get_mut(field).unwrap() = Field::Integer(value);
}

fn reject(cert: &Certificate, reason: &str) {
    let error = check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}
fn zero_row(rule: &str, rank: u64) -> RuleInstance {
    use vlean_cert::schema::{catalog, FieldType};
    let schema = catalog().rule(rule).unwrap();
    let mut fields: Fields = schema
        .fields
        .iter()
        .map(|(name, kind)| {
            let value = match kind {
                FieldType::Digest => Field::Digest([0; 8]),
                FieldType::Digests => Field::Digests(vec![]),
                _ => Field::Integer(0),
            };
            (name.clone(), value)
        })
        .collect();
    for (index, premise) in schema.premises.iter().enumerate() {
        if premise.optional_equal.is_none() {
            fields.insert(format!("premise_{index}_rank"), Field::Integer(0));
        }
    }
    let row = RuleInstance {
        rule: rule.into(),
        fields,
        rank: Some(rank),
    };
    catalog().validate_rule_shape(&row).unwrap();
    row
}

#[test]
#[ignore = "production kernel proofs"]
fn judgment_piece_proof() {
    use openvm_stark_sdk::config::app_params_with_100_bits_security;
    use p3_matrix::Matrix;
    use std::time::Instant;
    use vlean_spike::kernel::circuit::prove;

    let (p, c) = judgment_boundary::sort_split();
    let mut mixed = emit(PHASE, &["baseP"]).0;
    let opening = p.boundary.as_ref().unwrap().exports[0].clone();
    judgment_boundary::mixed(&mut mixed).exports.push(opening);
    let circuit = KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = circuit.keygen(&engine);
    let (open, _) = judgment_boundary::local_piece(false, false, true, 0);
    for (label, cert) in [
        ("producer", p),
        ("consumer", c),
        ("mixed", mixed),
        ("open", open),
    ] {
        // Linux resets this process's VmHWM on 5, permitting a per-piece
        // observation even when the allocator retains pages across proofs.
        let measured = std::fs::write("/proc/self/clear_refs", "5").is_ok();
        let reference = vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        let mut cells = 0;
        for (i, t) in traces.iter().enumerate() {
            if let Some(t) = t {
                let air = circuit.air_name(i).unwrap();
                let rows = t.matrix.height();
                cells += rows * t.matrix.width;
                if air.starts_with("judgment-")
                    || air.starts_with("open-expression")
                    || air.starts_with("digest-")
                    || air.starts_with("axiom-")
                    || air == "poseidon2"
                {
                    let live = t
                        .matrix
                        .values
                        .chunks(t.matrix.width)
                        .filter(|row| row[0] == F::ONE)
                        .count();
                    eprintln!(
                        "{label} {air} live={live} padded_rows={rows} cells={}",
                        rows * t.matrix.width
                    );
                }
            }
        }
        let start = Instant::now();
        let proof = prove(&engine, &pk, &traces).unwrap();
        eprintln!("{label} cells={cells} prove_time={:?}", start.elapsed());
        engine.verify(&vk, &proof).unwrap();
        if measured {
            let status = std::fs::read_to_string("/proc/self/status").unwrap();
            eprintln!(
                "{label} {}",
                status.lines().find(|s| s.starts_with("VmHWM:")).unwrap()
            );
        }
        assert_eq!(
            proof.public_values[IMPORTS_AIR],
            hash::from_u32s(reference.import_chain)
        );
        assert_eq!(
            proof.public_values[EXPORTS_AIR],
            hash::from_u32s(reference.export_root)
        );
    }
}

#[test]
fn judgment_boundary_rebuilt_openings() {
    use crate::air::Bus;
    let (producer, consumer) = judgment_boundary::sort_split();
    let circuit = KernelCircuit::new();
    let e = engine();
    let (_, vk) = circuit.keygen(&e);
    for mutation in [
        "unlisted assumption",
        "unused occurrence",
        "position",
        "scope rank",
        "mode",
        "unselected fact",
        "expression offset",
        "open digest",
        "closed digest",
        "wrong export rank",
        "wrong export position",
        "leaf selects slot",
    ] {
        let cert = if matches!(
            mutation,
            "wrong export rank" | "wrong export position" | "leaf selects slot"
        ) {
            &producer
        } else {
            &consumer
        };
        let (traces, _) =
            crate::witness::build_with(&circuit, cert, &vk, |rows, records, public| {
                let input =
                    |rows: &mut std::collections::BTreeMap<String, Vec<crate::air::Inputs>>,
                     air: &str,
                     col: &str,
                     v: F| {
                        rows.get_mut(air).unwrap()[0].insert(col.into(), v);
                    };
                match mutation {
                    "unlisted assumption" => {
                        let empty = hash::import_fold(&[]).unwrap();
                        rows.insert(
                            "imports".into(),
                            vec![crate::boundary::empty_import_row(empty); 2],
                        );
                        public.insert("imports".into(), empty.to_vec());
                    }
                    "unused occurrence" => {
                        rows.remove("judgment-import-1");
                    }
                    "position" => input(rows, "judgment-import-1", "position", F::ZERO),
                    "scope rank" => input(rows, "open-expression-2", "bound", F::ONE),
                    "mode" => input(rows, "exports", "judgment-mode", F::ZERO),
                    "unselected fact" => {
                        let import = rows.remove("judgment-import-1").unwrap();
                        rows.insert("judgment-import-2".into(), import);
                    }
                    "expression offset" | "open digest" | "closed digest" => {
                        // Commit the altered core all the way through the public import fold.
                        // Leave one inner lookup without the claimed preimage.
                        let opening = &rows["judgment-import-1"][0];
                        let id = opening["left"];
                        let right = records[&(Bus::OpenExprHash, opening["right"])][2..]
                            .try_into()
                            .unwrap();
                        let (left, offset) = if mutation == "expression offset" {
                            (
                                records[&(Bus::OpenExprHash, id)][2..].try_into().unwrap(),
                                1,
                            )
                        } else {
                            let left = [F::ONE; 8];
                            records.get_mut(&(Bus::OpenExprHash, id)).unwrap()[2..]
                                .copy_from_slice(&left);
                            if mutation == "closed digest" {
                                records.insert((Bus::ExprHash, id), left.to_vec());
                            }
                            (left, 0)
                        };
                        // Construct the header directly: the public hash API also refuses
                        // an expression judgment with a nonzero offset.
                        let fact =
                            hash::hash_tagged(hash::tag::FACT, &[1, offset, 0], &[left, right])
                                .unwrap();
                        let address =
                            hash::hash_tagged(hash::tag::ADDR_FACT, &[], &[fact]).unwrap();
                        let info = hash::hash_tagged(hash::tag::INFO_FACT, &[], &[]).unwrap();
                        let core = hash::core(&address, &info, &crate::axiom::empty());
                        let fold = hash::import_fold(&[core]).unwrap();
                        for i in 0..8 {
                            input(rows, "imports", &format!("core.{i}"), core[i]);
                            for row in rows.get_mut("imports").unwrap() {
                                row.insert(format!("accumulator.{i}"), fold[i]);
                            }
                            for row in rows.get_mut("imports").unwrap().iter_mut().skip(1) {
                                row.insert(format!("previous.{i}"), fold[i]);
                            }
                        }
                        public.insert("imports".into(), fold.to_vec());
                    }
                    "wrong export rank" => input(rows, "judgment-export-1", "rank", F::ZERO),
                    "wrong export position" => input(rows, "judgment-export-1", "position", F::ONE),
                    "leaf selects slot" => input(rows, "export-leaf", "judgment", F::ZERO),
                    _ => unreachable!(),
                }
            })
            .unwrap();
        reject_trace(&e, &circuit, &traces, mutation);
    }
}

/// Probe every emitted polynomial and signed interaction of the affected AIRs on
/// first, interior and last windows. Removing a root leaves the DAG's other values
/// unchanged. Each individual deletion must change the recorded field sum.
#[test]
fn judgment_boundary_single_deletions() {
    use p3_field::PrimeField32;
    use vlean_spike::interactions::eval_all;
    let circuit = KernelCircuit::new();
    let (_, mut vk) = circuit.keygen(&engine());
    let mut expected = include_str!("judgment-field-probes.txt").lines();
    let mut state = 13_u64;
    let mut words = |n| -> Vec<F> {
        (0..n)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                F::from_u64(state)
            })
            .collect()
    };
    for (i, air) in vk.inner.per_air.iter_mut().enumerate() {
        let name = circuit.air_name(i).unwrap();
        if !name.starts_with("open-expression-")
            && !name.starts_with("judgment-")
            && !matches!(
                name,
                "imports"
                    | "exports"
                    | "export-leaf"
                    | "slot-store"
                    | "group-admission"
                    | "group-nested-seal"
            )
        {
            continue;
        }
        let dag = &mut air.symbolic_constraints;
        let w = air.params.width.total_width();
        let windows = [(true, false), (false, false), (false, true)].map(|(first, last)| {
            eval_all(
                &dag.constraints.nodes,
                &words(w),
                &words(w),
                &words(air.params.num_public_values),
                first,
                last,
            )
        });
        let line = expected.next().expect("missing AIR expectation");
        let mut fields = line.split_ascii_whitespace();
        assert_eq!(fields.next(), Some(name));
        let [neq, nmsg, equations, messages] =
            std::array::from_fn(|_| fields.next().unwrap().parse::<u32>().unwrap());
        assert!(fields.next().is_none());
        let residuals = |indices: &[usize]| {
            let sum: F = indices
                .iter()
                .map(|&j| windows.iter().map(|row| row[j]).sum::<F>())
                .sum();
            (indices.len() as u32, sum.as_canonical_u32())
        };
        let roots = &mut dag.constraints.constraint_idx;
        let all_equations = (neq, equations);
        assert_eq!(residuals(roots), all_equations, "{name}");
        for i in 0..roots.len() {
            let old = roots.remove(i);
            let reduced = residuals(roots);
            if matches!(dag.constraints.nodes[old], openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode::Constant(x) if x == F::ZERO)
            {
                // An identically zero equation is observable only in the inventory.
                assert_ne!(reduced, all_equations, "{name} zero equation {i}");
            } else {
                assert_ne!(reduced.1, equations, "{name} scalar equation {i}");
            }
            roots.insert(i, old);
        }
        let packets =
            |key: &openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag<F>| {
                let sum = key
                    .interactions
                    .iter()
                    .map(|x| {
                        let seed = F::from_u32(1 + u32::from(x.bus_index)) * F::from_u32(31)
                            + F::from_u32(x.count_weight);
                        windows
                            .iter()
                            .map(|row| {
                                let packed = x
                                    .message
                                    .iter()
                                    .fold(seed, |acc, &j| acc * F::from_u32(65537) + row[j]);
                                packed * row[x.count]
                            })
                            .sum::<F>()
                    })
                    .sum::<F>();
                (key.interactions.len() as u32, sum.as_canonical_u32())
            };
        assert_eq!(packets(dag), (nmsg, messages), "{name}");
        for i in 0..dag.interactions.len() {
            let old = dag.interactions.remove(i);
            assert_ne!(packets(dag).1, messages, "{name} interaction {i}");
            dag.interactions.insert(i, old);
        }
    }
    assert!(expected.next().is_none());
}

#[test]
fn judgment_boundary_open_digest_at_closed_consumers() {
    use crate::air::{Bus, Inputs};
    use crate::Table;
    let (open, j) = judgment_boundary::local_piece(false, false, true, 0);
    let result = vlean_refcheck::check(&open).unwrap();
    let vlean_refcheck::CheckedOpening::Judgment { left_digest, .. } = result.export_openings[0]
    else {
        panic!()
    };
    let circuit = KernelCircuit::new();
    let e = engine();
    let (_, vk) = circuit.keygen(&e);
    // Each entry describes the actual number of closed lookup ports in that
    // member, including both type and value and both matched template operands.
    for (rule, bus, count) in [
        ("import-opening-1", Bus::ExprHash, 2),
        ("adm-def", Bus::ExprHash, 2),
        ("bldigest", Bus::BlockHash, 1),
        ("red-iota", Bus::ExprHash, 1),
        ("nested-expand-reuse", Bus::ExprHash, 2),
        ("nested-expand-new", Bus::ExprHash, 2),
        ("template-absent-step", Bus::ExprHash, 1),
    ] {
        let (i, member) = circuit.locate(rule).unwrap();
        let spec = match &circuit.tables[i - 2] {
            Table::Single(s) => s,
            Table::Group(g) => &g.members()[member.unwrap()],
        };
        assert_eq!(
            spec.bus_roles().filter(|r| *r == (bus, false)).count(),
            count,
            "{rule}"
        );
        assert!(
            spec.bus_roles().all(|(b, _)| b != Bus::OpenExprHash),
            "{rule}"
        );
    }
    for (name, operand) in [
        ("digest", "id"),
        ("bldigest", "e"),
        ("import-opening-1", "type"),
        ("import-opening-1", "value"),
        ("adm-def", "type"),
        ("adm-def", "value"),
        ("red-iota", "rhs"),
        ("nested-expand-reuse", "abstracted"),
        ("nested-expand-reuse", "matched"),
        ("nested-expand-new", "abstracted"),
        ("nested-expand-new", "matched"),
        ("template-absent-step", "tail"),
    ] {
        let bus = if name == "bldigest" {
            Bus::BlockHash
        } else {
            Bus::ExprHash
        };
        let digest = hash::from_u32s(left_digest);
        let mut expected = vec![];
        let (traces, missing) =
            crate::witness::build_with(&circuit, &open, &vk, |rows, records, _| {
                let id = rows["judgment-export-1"][0]["left"];
                expected = vec![id];
                if bus == Bus::BlockHash {
                    expected.insert(0, F::ZERO);
                }
                expected.extend(digest);
                let mut claim =
                    Inputs::from_iter([("valid".into(), F::ONE), ("rank".into(), F::ONE)]);
                // Supply the actual open digest to every field the consumer uses.
                // Assert the missing exact tuple in addition to running the debugger:
                // an unrelated constraint failure cannot satisfy this test.
                if matches!(operand, "type" | "value") {
                    let mut slot = vec![F::ZERO; 23];
                    slot[if operand == "type" { 2 } else { 3 }] = id;
                    slot[4] = F::ONE;
                    records.insert((Bus::Slot, F::ZERO), slot);
                    claim.insert(format!("bind-{operand}"), F::ONE);
                } else {
                    claim.insert(operand.into(), id);
                }
                records.insert((Bus::ExprHash, id), digest.to_vec());
                for field in ["D", "entry-digest", "type", "value-digest"] {
                    for (i, limb) in digest.iter().enumerate() {
                        claim.insert(format!("{field}.{i}"), *limb);
                    }
                }
                rows.entry(name.into()).or_default().push(claim);
            })
            .unwrap();
        assert!(
            missing.contains_key(&(bus.index(), expected)),
            "{name} {operand} lost its closed lookup"
        );
        reject_trace(&e, &circuit, &traces, name);
    }
    assert_eq!(j.kind, vlean_cert::JudgmentKind::Check);
}

#[test]
fn judgment_boundary_duplicate_declaration_occurrences() {
    use crate::air::Inputs;
    let e = engine();
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&e);
    let (cert, _) = emit(PHASE, &["throughDelta"]);
    let live = || Inputs::from_iter([("valid".into(), F::ONE)]);
    let digest = |row: &mut Inputs, name: &str, d: hash::Digest| {
        for (i, limb) in d.into_iter().enumerate() {
            row.insert(format!("{name}.{i}"), limb);
        }
    };
    for duplicate_import in [true, false] {
        let (traces, missing) =
            crate::witness::build_with(&circuit, &cert, &vk, |rows, _, public| {
                if duplicate_import {
                    let mut items = cert.imports.clone();
                    items.push(items[0].clone());
                    let mut chain =
                        hash::header(hash::tag::IMPORTS, &[items.len() as u64]).unwrap();
                    let mut table = Vec::new();
                    for (i, item) in items.iter().enumerate() {
                        let core = hash::core(
                            &hash::from_u32s(item.address),
                            &hash::from_u32s(item.info),
                            &hash::from_u32s(item.axioms),
                        );
                        let mut row = live();
                        row.insert(
                            "slot".into(),
                            rows["imports"][i % cert.imports.len()]["slot"],
                        );
                        row.insert("remaining".into(), F::from_usize(items.len() - i));
                        digest(&mut row, "core", core);
                        digest(&mut row, "previous", chain);
                        chain = hash::compress(&chain, &core);
                        digest(&mut row, "accumulator", chain);
                        table.push(row);
                    }
                    table.resize(
                        table.len().next_power_of_two(),
                        crate::boundary::empty_import_row(chain),
                    );
                    rows.insert("imports".into(), table);
                    public.insert("imports".into(), chain.to_vec());
                } else {
                    let leaves = rows.get_mut("export-leaf").unwrap();
                    let mut copy = leaves[0].clone();
                    let core = std::array::from_fn(|i| copy[&format!("core.{i}")]);
                    copy.insert("index".into(), F::ONE);
                    leaves.push(copy);
                    let mut parent = live();
                    parent.insert("count".into(), F::TWO);
                    parent.insert("left-count".into(), F::ONE);
                    digest(&mut parent, "left", core);
                    digest(&mut parent, "right", core);
                    rows.insert("export-node".into(), vec![parent]);
                    let mut power = live();
                    power.insert("power".into(), F::ONE);
                    rows.insert("powers-of-two".into(), vec![power]);
                    rows.get_mut("exports").unwrap()[0].insert("count".into(), F::TWO);
                    public.insert("exports".into(), hash::export_node(&core, &core).to_vec());
                }
            })
            .unwrap();
        let bus = if duplicate_import {
            crate::Bus::DeclarationImportOccurrence
        } else {
            crate::Bus::DeclarationExportOccurrence
        };
        assert!(missing.keys().any(|(b, _)| *b == bus.index()));
        reject_trace(&e, &circuit, &traces, "repeated declaration slot");
    }
    // Change only the slot selector. Keep the actual export tree intact.
    for has_leaf in [true, false] {
        let mut c = cert.clone();
        if !has_leaf {
            c.exports.clear();
        }
        let (traces, _) = crate::witness::build_with(&circuit, &c, &vk, |rows, _, _| {
            let admitted = rows
                .get_mut("slot-store")
                .unwrap()
                .iter_mut()
                .find(|r| r["rank"] != F::ZERO)
                .unwrap();
            admitted.insert("exported".into(), F::from_bool(!has_leaf));
        })
        .unwrap();
        reject_trace(&e, &circuit, &traces, "declaration export selection");
    }
}

#[test]
fn judgment_boundary_support_cost() {
    use judgment_boundary::{add_expr, fact, mixed, row};
    use p3_matrix::Matrix;
    use vlean_cert::{ExportEntry, JudgmentKind};
    let e = engine();
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&e);
    for count in [1, 8, 16, 32] {
        let (mut c, _) = emit(PHASE, &["baseP"]);
        let sort = row_mut(&mut c, "check-sort").clone();
        let universe = n(&sort, "T");
        let mut ty = n(&sort, "e");
        let ax = c.stores.expressions.rows[ty as usize].node.ax;
        c.rules.clear();
        c.exports.clear();
        c.slots.rows.clear();
        for i in 0..count {
            let x = add_expr(
                &mut c,
                ExprNode::Fvar {
                    level: i,
                    ty: universe,
                },
                0,
                i + 1,
                0,
                ax,
            );
            ty = add_expr(
                &mut c,
                ExprNode::Pi {
                    domain: x,
                    body: ty,
                },
                0,
                i + 1,
                0,
                ax,
            );
        }
        let subject = add_expr(
            &mut c,
            ExprNode::Fvar { level: count, ty },
            0,
            count + 1,
            0,
            ax,
        );
        c.rules.push(row(
            "check-fvar",
            &[("e", subject), ("A", ty), ("d", count)],
            1,
        ));
        mixed(&mut c).exports.push(ExportEntry::Judgment {
            opening: fact(JudgmentKind::Check, subject, ty),
            provider_rank: 1,
        });
        vlean_refcheck::check(&c).unwrap();
        let traces = circuit.traces(&c, &vk).unwrap();
        e.debug(&circuit.airs(), &proving_ctx(&traces));
        let mut cells = [0usize; 5];
        let mut live = [0usize; 5];
        for (i, t) in traces.iter().enumerate() {
            let Some(t) = t else { continue };
            let name = circuit.air_name(i).unwrap();
            let bin = if name.starts_with("open-expression") {
                0
            } else if name.starts_with("axiom-") {
                1
            } else if name.starts_with("judgment-") {
                2
            } else if name.starts_with("digest-") {
                3
            } else {
                4
            };
            cells[bin] += t.matrix.height() * t.matrix.width;
            if bin != 4 {
                live[bin] += t
                    .matrix
                    .values
                    .chunks(t.matrix.width)
                    .filter(|r| r[0] == F::ONE)
                    .count();
            }
        }
        eprintln!("locals={count} open/set/opening/closed/other padded cells={cells:?}, live rows in first four={:?}",&live[..4]);
    }
}
