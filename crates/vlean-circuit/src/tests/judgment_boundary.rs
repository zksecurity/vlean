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
    match circuit.traces(cert, vk) {
        Ok(traces) => match &native {
            Ok(batch) => {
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
            }
            Err(e) => reject_trace(&engine(), circuit, &traces, &e.to_string()),
        },
        Err(e) => assert!(
            native.is_err(),
            "native accepted, kernel witness failed: {e}"
        ),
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
                    "open digest" | "closed digest" => {
                        // Commit the altered core all the way through the public import fold.
                        // Leave one inner lookup without the claimed preimage.
                        let opening = &rows["judgment-import-1"][0];
                        let id = opening["left"];
                        let left = [F::ONE; 8];
                        let right: hash::Digest = records[&(Bus::OpenExprHash, opening["right"])]
                            [2..]
                            .try_into()
                            .unwrap();
                        let bad = hash::judgment(1, 0, 0, &left, &right).unwrap();
                        let core = hash::core(&bad.address, &bad.info, &crate::axiom::empty());
                        let fold = hash::import_fold(&[core]).unwrap();
                        records.get_mut(&(Bus::OpenExprHash, id)).unwrap()[2..]
                            .copy_from_slice(&left);
                        if mutation == "closed digest" {
                            records.insert((Bus::ExprHash, id), left.to_vec());
                        }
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
    use std::fmt::Write;
    use vlean_spike::interactions::eval_all;
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let mut observed = String::new();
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
    for (i, air) in vk.inner.per_air.iter().enumerate() {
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
        let dag = &air.symbolic_constraints;
        let eq = &dag.constraints.constraint_idx;
        let mut residuals = vec![F::ZERO; eq.len()];
        let mut packets = vec![F::ZERO; dag.interactions.len()];
        for (first, last) in [(true, false), (false, false), (false, true)] {
            let w = air.params.width.total_width();
            let vals = eval_all(
                &dag.constraints.nodes,
                &words(w),
                &words(w),
                &words(air.params.num_public_values),
                first,
                last,
            );
            for (out, idx) in residuals.iter_mut().zip(eq) {
                *out += vals[*idx];
            }
            for (out, x) in packets.iter_mut().zip(&dag.interactions) {
                let seed = F::from_u32(1 + u32::from(x.bus_index)) * F::from_u32(31)
                    + F::from_u32(x.count_weight);
                let packed = x
                    .message
                    .iter()
                    .fold(seed, |acc, idx| acc * F::from_u32(65537) + vals[*idx]);
                *out += packed * vals[x.count];
            }
        }
        let total = |xs: &[F]| -> F { xs.iter().copied().sum() };
        let e = total(&residuals);
        let m = total(&packets);
        for (kind, values, baseline) in
            [("constraint", &residuals, e), ("interaction", &packets, m)]
        {
            for (j, contribution) in values.iter().enumerate() {
                if kind == "constraint" && *contribution == F::ZERO {
                    // Keygen may retain the zero polynomial (e.g. boolean(1)).
                    assert!(
                        matches!(dag.constraints.nodes[eq[j]],openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode::Constant(x) if x==F::ZERO),
                        "{name} {kind} {j} has an unobserved residual"
                    );
                    continue;
                }
                assert_ne!(
                    baseline - *contribution,
                    baseline,
                    "{name} {kind} {j} deletion"
                );
            }
        }
        writeln!(
            observed,
            "{name} {} {} {} {}",
            eq.len(),
            packets.len(),
            e.as_canonical_u32(),
            m.as_canonical_u32()
        )
        .unwrap();
    }
    assert_eq!(observed, include_str!("judgment-field-probes.txt"));
}
