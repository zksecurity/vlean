//! The inductive interface AIRs: a sweep of their trace cells, agreement of K's published cores
//! with the importer, and interface folds altered by a prover.
use super::{emit, nested::Mutations, nested::NESTED, F, INDUCTIVES};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use std::collections::{BTreeMap, HashMap};
use vlean_prove::kernel::interactions::{eval_all, Traces};

const INTERFACE_AIRS: &[&str] = &[
    "inductive-interfaces",
    "interface-step",
    "interface-rec-rule",
    "interface-member-0",
    "interface-member-1",
    "interface-member-2",
    "interface-expression-0",
    "interface-expression-2",
    "interface-expression-3",
    "interface-expression-4",
    "interface-expression-5",
    "interface-expression-6",
    "interface-expression-7",
    "interface-expression-8",
    "interface-expression-9",
    "interface-expression-10",
];

/// Cells of row `r` whose replacement keeps every local constraint and every bus message.
fn undetected(m: &Mutations, traces: &Traces, air: usize, r: usize) -> Vec<(usize, u32)> {
    let trace = traces[air].as_ref().unwrap();
    let width = trace.matrix.width;
    let height = trace.matrix.values.len() / width;
    let row = |i: usize| &trace.matrix.values[i * width..(i + 1) * width];
    let dag = &m.vk.inner.per_air[air].symbolic_constraints;
    let eval = |i: usize, local: &[F], next: &[F]| {
        eval_all(
            &dag.constraints.nodes,
            local,
            next,
            &trace.public_values,
            i == 0,
            i + 1 == height,
        )
    };
    let prev = (r + height - 1) % height;
    let next = (r + 1) % height;
    let before = [eval(prev, row(prev), row(r)), eval(r, row(r), row(next))];
    let mut out = Vec::new();
    for col in 0..width {
        for (which, value) in [
            row(r)[col] + F::ONE,
            F::ZERO,
            F::ONE,
            F::from_u32((1 << 30) + 7),
        ]
        .into_iter()
        .enumerate()
        {
            if value == row(r)[col] {
                continue;
            }
            let mut mutated = row(r).to_vec();
            mutated[col] = value;
            let after = [
                eval(prev, row(prev), &mutated),
                eval(r, &mutated, row(next)),
            ];
            let local_ok = after.iter().all(|v| {
                dag.constraints
                    .constraint_idx
                    .iter()
                    .all(|&k| v[k] == F::ZERO)
            });
            if !local_ok {
                continue;
            }
            let mut delta = HashMap::new();
            for (windows, sign) in [(&before, -F::ONE), (&after, F::ONE)] {
                for v in windows {
                    for ix in &dag.interactions {
                        if v[ix.count] != F::ZERO {
                            let msg: Vec<_> = ix.message.iter().map(|&k| v[k]).collect();
                            *delta.entry((ix.bus_index, msg)).or_insert(F::ZERO) +=
                                sign * v[ix.count];
                        }
                    }
                }
            }
            if delta.values().all(|&count| count == F::ZERO) {
                out.push((col, which as u32));
            }
        }
    }
    out
}

fn fixtures() -> Vec<(String, vlean_cert::Certificate)> {
    vec![
        (
            "direct".into(),
            emit(
                INDUCTIVES,
                &[
                    "Nat",
                    "Nat.zero",
                    "Nat.succ",
                    "Nat.rec",
                    "True",
                    "True.intro",
                    "True.rec",
                    "Empty",
                    "Empty.rec",
                    "NatBox",
                    "NatBox.mk",
                    "NatBox.rec",
                ],
            ),
        ),
        (
            "mutual".into(),
            emit(
                INDUCTIVES,
                &[
                    "LeftTree",
                    "RightTree",
                    "LeftTree.leaf",
                    "LeftTree.branch",
                    "RightTree.branch",
                    "LeftTree.rec",
                    "RightTree.rec",
                    "VecLike",
                    "VecLike.rec",
                ],
            ),
        ),
        (
            "nested".into(),
            emit(
                NESTED,
                &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"],
            ),
        ),
    ]
}

/// Every cell of the first live rows and of one padding row of each interface AIR is changed in
/// turn; a change that keeps every local constraint and every bus message is reported.
#[test]
fn interface_cells_are_bound_by_constraints_and_buses() {
    sweep_report(fixtures());
}

/// `VLEAN_INTERFACE_EXPORT=<ndjson> VLEAN_INTERFACE_ROOTS=A,B` sweeps the blocks of another export.
#[test]
fn external_interface_cells_are_bound_by_constraints_and_buses() {
    let (Ok(path), Ok(roots)) = (
        std::env::var("VLEAN_INTERFACE_EXPORT"),
        std::env::var("VLEAN_INTERFACE_ROOTS"),
    ) else {
        return;
    };
    let source = std::fs::read_to_string(path).unwrap();
    let mut probe = vlean_import::Import::new();
    probe.read(std::io::Cursor::new(source.as_str())).unwrap();
    let mut certs = Vec::new();
    for root in roots.split(',') {
        let names = block_members(&probe, root);
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        certs.push((root.to_owned(), emit(&source, &refs)));
    }
    sweep_report(certs);
}

fn sweep_report(certs: Vec<(String, vlean_cert::Certificate)>) {
    let m = Mutations::new();
    let mut report: BTreeMap<(String, String, usize, bool), usize> = BTreeMap::new();
    let mut rows_swept: BTreeMap<String, usize> = BTreeMap::new();
    for (label, cert) in certs {
        let traces = m.honest(&cert);
        for &name in INTERFACE_AIRS {
            let (air, member) = m.circuit.locate(name).unwrap();
            assert!(member.is_none(), "{name} is grouped");
            let vlean_circuit::Table::Single(spec) = &m.circuit.tables()[air - 2] else {
                unreachable!()
            };
            let labels = spec.column_labels();
            let Some(trace) = traces[air].as_ref() else {
                continue;
            };
            let width = trace.matrix.width;
            let height = trace.matrix.values.len() / width;
            let live: Vec<usize> = (0..height)
                .filter(|&i| trace.matrix.values[i * width] == F::ONE)
                .collect();
            let pad: Vec<usize> = (0..height)
                .filter(|&i| trace.matrix.values[i * width] != F::ONE)
                .take(1)
                .collect();
            for (&r, is_live) in live
                .iter()
                .take(24)
                .map(|r| (r, true))
                .chain(pad.iter().map(|r| (r, false)))
            {
                *rows_swept.entry(format!("{label}/{name}")).or_default() += 1;
                for (col, _) in undetected(&m, &traces, air, r) {
                    *report
                        .entry((name.to_string(), labels[col].clone(), col, is_live))
                        .or_default() += 1;
                }
            }
        }
    }
    for (key, n) in &rows_swept {
        println!("swept {key}: {n} rows");
    }
    for ((air, label, col, live), n) in &report {
        println!(
            "UNDETECTED {air} col {col} [{label}] {} x{n}",
            if *live { "live" } else { "pad" }
        );
    }
}

/// Names of every member of the block that contains `root`, in importer order.
fn block_members(importer: &vlean_import::Import, root: &str) -> Vec<String> {
    let decl = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == root)
        .unwrap_or_else(|| panic!("{root} is not addressed by the importer"));
    let block = decl
        .block
        .unwrap_or_else(|| panic!("{root} is not a block member"));
    importer
        .decls
        .iter()
        .filter(|d| d.block == Some(block))
        .map(|d| importer.name_string(d.name))
        .collect()
}

/// For each root type: admit its whole block honestly (everything else imported), check every
/// constraint and bus, and compare each exported core with the importer's core for that name.
fn agreement(source: &str, roots: &[&str]) {
    use super::{expected_exports, EXPORTS_AIR};
    let m = Mutations::new();
    for &root in roots {
        let mut probe = vlean_import::Import::new();
        probe.read(std::io::Cursor::new(source)).unwrap();
        let names = block_members(&probe, root);
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let (cert, mut importer) = super::emit_with_importer(source, &refs);
        let reference = vlean_refcheck::check(&cert).unwrap_or_else(|e| panic!("{root}: {e}"));
        let expected = expected_exports(&cert, &mut importer, &refs);
        for (export, (name, core)) in reference.exports.iter().zip(&expected) {
            let replayed = super::hash::core(
                &super::hash::from_u32s(export.address),
                &super::hash::from_u32s(export.info),
                &super::hash::from_u32s(export.axioms),
            );
            assert_eq!(replayed, *core, "{root}: {name}");
        }
        let traces = m.honest(&cert);
        let cores: Vec<_> = expected.iter().map(|(_, core)| *core).collect();
        assert_eq!(
            traces[EXPORTS_AIR].as_ref().unwrap().public_values,
            super::hash::export_tree(&cores),
            "{root}"
        );
    }
}

#[test]
fn published_cores_equal_the_importer_cores() {
    agreement(
        INDUCTIVES,
        &[
            "Nat",
            "Bool",
            "Eq",
            "Prod",
            "Empty",
            "False",
            "True",
            "LeftTree",
            "SmallChoice",
            "Chain",
            "NatBox",
            "And",
            "Exists",
            "Acc",
            "List",
            "Or",
            "VecLike",
            "LeftIndex",
            "LeftProp",
            "MaxLeft",
            "ConvLeft",
            "ReducedShape",
            "ReducedField",
            "AnnotatedIndex",
            "ComputedIndex",
            "Ticket",
            "Package",
        ],
    );
    agreement(NESTED, super::nested::NESTED_ROOTS);
}

/// `VLEAN_INTERFACE_EXPORT=<ndjson> VLEAN_INTERFACE_ROOTS=A,B` checks blocks of another export.
#[test]
fn external_published_cores_equal_the_importer_cores() {
    let (Ok(path), Ok(roots)) = (
        std::env::var("VLEAN_INTERFACE_EXPORT"),
        std::env::var("VLEAN_INTERFACE_ROOTS"),
    ) else {
        return;
    };
    let source = std::fs::read_to_string(path).unwrap();
    let roots: Vec<&str> = roots.split(',').collect();
    agreement(&source, &roots);
}

fn bus_name(index: u16) -> String {
    use vlean_circuit::air::Bus::*;
    for bus in [
        Range,
        Compress,
        Slot,
        Address,
        ExprHash,
        ExportCore,
        Admitted,
        Range12,
        InterfaceAdmission,
        InterfaceCoordinate,
        InterfaceFields,
        InterfaceRule,
        InterfaceRecFold,
        InterfaceExpr,
        InterfaceItem,
        InterfaceFold,
        InterfaceRoot,
    ] {
        if bus.index() == index {
            return format!("{bus:?}");
        }
    }
    format!("bus{index}")
}

/// Rebuild the whole fold for the member list `keep`, with every member address re-derived
/// from that fold. Returns the unbalanced buses and the failing AIRs.
fn forged_fold(
    m: &Mutations,
    label: &str,
    keep: &[usize],
) -> (
    std::collections::BTreeSet<String>,
    std::collections::BTreeSet<String>,
) {
    use super::hash;
    use vlean_cert::inductive::interfaces::CLAIM;
    use vlean_cert::Field;
    use vlean_prove::kernel::hash_witness::Hashes;
    let cert = emit(INDUCTIVES, &["True", "True.intro", "True.rec"]);
    let cert = vlean_prove::repack_stores(cert).unwrap();
    // The honest relative interface of each member, in fold order.
    let mut steps = Vec::new();
    vlean_prove::kernel::witness::build_with(&m.circuit, &cert, &m.vk, |rows, _, _| {
        steps = rows["interface-step"].clone();
    })
    .unwrap();
    assert_eq!(steps.len(), 3);
    let digest = |row: &vlean_prove::kernel::Inputs, key: &str| -> hash::Digest {
        std::array::from_fn(|i| row[&format!("{key}.{i}")])
    };
    let coordinate = |row: &vlean_prove::kernel::Inputs| {
        ["role", "i", "j"].map(|k| row.get(k).copied().unwrap_or(F::ZERO))
    };
    let total = keep.len() as u64;
    let mut chain = hash::hash_tagged(hash::tag::MEMBER_INTERFACES, &[total], &[]).unwrap();
    let mut forged = Vec::new();
    let mut old = [F::ZERO; 3];
    for (position, &k) in keep.iter().enumerate() {
        let mut row = steps[k].clone();
        row.insert("total".into(), F::from_u64(total));
        row.insert("position".into(), F::from_u64(position as u64));
        for (key, value) in ["old-role", "old-i", "old-j"].into_iter().zip(old) {
            row.insert(key.into(), value);
        }
        for (i, x) in chain.into_iter().enumerate() {
            row.insert(format!("previous.{i}"), x);
        }
        let [role, i, j] = coordinate(&row);
        let item = hash::hash_tagged(
            hash::tag::MEMBER_INTERFACE,
            &[role, i, j].map(|x| x.as_canonical_u64()),
            &[digest(&row, "info")],
        )
        .unwrap();
        chain = hash::compress(&chain, &item);
        old = [role, i, j];
        forged.push(row);
    }
    let mut mismatched = cert.clone();
    mismatched.rules.retain(|row| row.rule != "digest");
    mismatched
        .rules
        .iter_mut()
        .find(|row| row.rule == CLAIM)
        .unwrap()
        .fields
        .insert("interfaces".into(), Field::Digest(hash::to_u32s(&chain)));
    // The member addresses now follow the forged commitment.
    let hashes = Hashes::build(&mismatched).unwrap();
    assert_eq!(
        hashes.interfaces.values().next().unwrap().commitment,
        Some(chain)
    );
    let dropped: Vec<[F; 3]> = (0..3)
        .filter(|k| !keep.contains(k))
        .map(|k| coordinate(&steps[k]))
        .collect();
    let (traces, _) =
        vlean_prove::kernel::witness::build_with(&m.circuit, &mismatched, &m.vk, |rows, _, _| {
            rows.insert("interface-step".into(), forged.clone());
            let claim = &mut rows.get_mut(CLAIM).unwrap()[0];
            claim.insert("total".into(), F::from_u64(total));
            for (key, value) in ["role", "i", "j"].into_iter().zip(old) {
                claim.insert(key.into(), value);
            }
            // Drop the member and rule rows of every member left out of the fold.
            for role in 0..3u32 {
                let name = format!("interface-member-{role}");
                if dropped.iter().any(|c| c[0] == F::from_u32(role)) {
                    rows.remove(&name);
                    if role == 2 {
                        rows.remove("interface-rec-rule");
                    }
                }
            }
        })
        .unwrap();
    let buses = m
        .unbalanced_buses(&traces)
        .into_iter()
        .map(bus_name)
        .collect::<std::collections::BTreeSet<_>>();
    let airs = m.failing_airs(&traces);
    println!("{label}: unbalanced {buses:?}; failing constraints {airs:?}");
    super::reject_trace(&m.engine, &m.circuit, &traces, label);
    (buses, airs)
}

/// A prover who rebuilds the interface fold over another member list, with every member address
/// following the altered commitment, is stopped only by the buses that bind the fold to the
/// members.
#[test]
fn altered_interface_folds_are_rejected_by_the_member_binding() {
    let m = Mutations::new();
    // Control: the honest witness satisfies every constraint and bus.
    let traces = m.honest(&emit(INDUCTIVES, &["True", "True.intro", "True.rec"]));
    let (buses, airs) = (m.unbalanced_buses(&traces), m.failing_airs(&traces));
    assert!(buses.is_empty() && airs.is_empty());
    // The recursor is left out of the fold: its type and rules would be free.
    let (buses, airs) = forged_fold(&m, "recursor skipped", &[0, 1]);
    assert!(airs.is_empty(), "{airs:?}");
    assert_eq!(
        buses.into_iter().collect::<Vec<_>>(),
        ["InterfaceFields", "InterfaceRule"]
    );
    // The constructor is left out.
    let (buses, airs) = forged_fold(&m, "constructor skipped", &[0, 2]);
    assert!(airs.is_empty(), "{airs:?}");
    assert_eq!(buses.into_iter().collect::<Vec<_>>(), ["InterfaceFields"]);
    // Members folded out of coordinate order.
    let (buses, airs) = forged_fold(&m, "reordered", &[1, 0, 2]);
    println!("reordered: {buses:?} {airs:?}");
    // One member folded twice.
    let (buses, airs) = forged_fold(&m, "repeated", &[0, 1, 1, 2]);
    println!("repeated: {buses:?} {airs:?}");
}

/// A recursor typed for another inductive fails a lookup in the proving test; the admission
/// constraint of the group AIR fails as well.
#[test]
fn wrong_recursor_type_violates_the_admission_constraint() {
    let m = Mutations::new();
    let mut cert = emit(INDUCTIVES, &["Empty.rec", "False.rec"]);
    let rec = cert.exports[0] as usize;
    let other = cert.exports[1] as usize;
    cert.slots.rows[rec].node.ty = cert.slots.rows[other].node.ty;
    let traces = m.traces(&cert);
    let airs = m.failing_airs(&traces);
    let buses: Vec<_> = m
        .unbalanced_buses(&traces)
        .into_iter()
        .map(bus_name)
        .collect();
    println!("failing constraints {airs:?}; unbalanced {buses:?}");
    assert!(airs.contains("group-admission"), "{airs:?}");
}
