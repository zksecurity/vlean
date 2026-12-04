//! Concrete rows evaluated against the polynomial and interaction programs from
//! production keygen. Local probes check a specified equation or lookup.
//! The unsealed-stage case additionally submits a full trace to the debugger.
use super::*;
use openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag;
use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use vlean_circuit::air::{Bus, Spec};
use vlean_prove::kernel::SpecWitness;
use vlean_prove::kernel::{Inputs, Records};
use vlean_spike::interactions::eval_all;

type Dag = SymbolicConstraintsDag<F>;

fn program<'a>(
    circuit: &KernelCircuit,
    vk: &'a MultiStarkVerifyingKey<vlean_spike::SC>,
    spec: &Spec,
) -> &'a Dag {
    let index = (0..vk.inner.per_air.len())
        .find(|&i| circuit.air_name(i) == Some(&spec.name))
        .unwrap();
    &vk.inner.per_air[index].symbolic_constraints
}

fn inputs(values: &[(&str, u32)]) -> Inputs {
    values
        .iter()
        .map(|&(k, v)| (k.to_owned(), F::from_u32(v)))
        .collect()
}

fn row(spec: &Spec, inputs: &Inputs, records: &Records) -> Vec<F> {
    spec.witness(inputs, &Inputs::default(), records, &[], true)
}

fn failed_lookups(dag: &Dag, values: &[F], bus: Bus, accepts: impl Fn(&[F]) -> bool) -> Vec<usize> {
    dag.interactions
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            if p.bus_index != bus.index() || values[p.count] == F::ZERO {
                return None;
            }
            let message = p.message.iter().map(|&m| values[m]).collect::<Vec<_>>();
            (!accepts(&message)).then_some(i)
        })
        .collect()
}

// Select the mutation from an honest independent probe, before examining
// the negative row. A different failed port must not satisfy the negative.
fn lookup_port(dag: &Dag, values: &[F], bus: Bus, matches: impl Fn(&[F]) -> bool) -> usize {
    let found = failed_lookups(dag, values, bus, |m| !matches(m));
    assert_eq!(found.len(), 1, "expected one reference packet on {bus:?}");
    found[0]
}

fn assert_lookup_rejects(
    dag: &Dag,
    values: &[F],
    bus: Bus,
    port: usize,
    accepts: impl Fn(&[F]) -> bool,
) {
    assert!(dag
        .constraints
        .constraint_idx
        .iter()
        .all(|&i| values[i] == F::ZERO));
    assert_eq!(
        failed_lookups(dag, values, bus, &accepts),
        [port],
        "{bus:?} negative"
    );
    let mut mutant = dag.clone();
    mutant.interactions.remove(port);
    assert!(failed_lookups(&mutant, values, bus, accepts).is_empty());
}

#[test]
fn judgment_boundary_opening_hash_steps_reject_invalid_outputs() {
    use hash::{compress, hash_tagged, tag};
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for import in [true, false] {
        for kind in 1..=5 {
            let spec = vlean_circuit::judgment::opening(import, kind);
            let dag = program(&circuit, &vk, &spec);
            let input = inputs(&[("valid", 1), ("left", 1), ("right", 2), ("rank", 1)]);
            let operand = |value| {
                let mut records = Records::default();
                if kind == 5 {
                    records.insert((Bus::LevelHash, F::ONE), vec![value; 8]);
                } else {
                    let mut digest = vec![F::ZERO];
                    digest.extend([value; 8]);
                    records.insert((Bus::OpenExprHash, F::ONE), digest);
                }
                row(&spec, &input, &records)
            };
            let original = operand(F::ONE);
            let alternate = operand(F::TWO);
            let zero = [F::ZERO; 8];
            let fact1 = compress(
                &hash_tagged(tag::FACT, &[u64::from(kind), 0, 0], &[]).unwrap(),
                &[F::ONE; 8],
            );
            let fact = compress(&fact1, &zero);
            let address = compress(&hash_tagged(tag::ADDR_FACT, &[], &[]).unwrap(), &fact);
            let core1 = compress(&hash_tagged(tag::CORE, &[], &[]).unwrap(), &address);
            let info = hash::hash_tagged(tag::INFO_FACT, &[], &[]).unwrap();
            let core2 = compress(&core1, &info);
            let core = compress(&core2, &vlean_circuit::axiom::empty());
            let accepts = |m: &[F]| hash::permute(m[..16].try_into().unwrap())[..8] == m[16..];
            let evaluate = |r: &[F]| eval_all(&dag.constraints.nodes, r, r, &[], true, true);
            assert!(failed_lookups(dag, &evaluate(&original), Bus::Compress, accepts).is_empty());
            for digest in [fact1, fact, address, core1, core2, core] {
                // Join two individually consistent hash chains at this output.
                // The suffix still satisfies every subsequent compression.
                let col = original.windows(8).position(|w| w == digest).unwrap();
                let mut invalid = original.clone();
                invalid[col..].copy_from_slice(&alternate[col..]);
                let port = lookup_port(dag, &evaluate(&original), Bus::Compress, |m| {
                    m[16..]
                        .iter()
                        .zip(m)
                        .zip(digest)
                        .all(|((&raw, &left), out)| raw + left == out)
                });
                assert_lookup_rejects(dag, &evaluate(&invalid), Bus::Compress, port, accepts);
            }
        }
    }
}

#[test]
fn kernel_compression_lookup_rejects_raw_poseidon_output() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let spec = vlean_circuit::judgment::opening(true, 5);
    let dag = program(&circuit, &vk, &spec);
    let inputs = inputs(&[("valid", 1), ("left", 1), ("right", 2)]);
    let start = hash::hash_tagged(hash::tag::FACT, &[5, 0, 0], &[]).unwrap();
    let honest = row(&spec, &inputs, &Records::default());
    let expected = hash::compress(&start, &hash::ZERO);
    let mut legacy = honest.clone();
    let col = legacy.windows(8).position(|w| w == expected).unwrap();
    for (out, left) in legacy[col..col + 8].iter_mut().zip(start) {
        *out -= left;
    }
    let accepts = |m: &[F]| hash::permute(m[..16].try_into().unwrap())[..8] == m[16..];
    let evaluate = |r: &[F]| eval_all(&dag.constraints.nodes, r, r, &[], true, true);
    assert!(failed_lookups(dag, &evaluate(&honest), Bus::Compress, accepts).is_empty());
    let port = lookup_port(dag, &evaluate(&honest), Bus::Compress, |m| m[..8] == start);
    assert!(failed_lookups(dag, &evaluate(&legacy), Bus::Compress, accepts).contains(&port));
}

fn assert_equation_rejects(dag: &Dag, probe: &[F], values: &[F]) {
    let roots = &dag.constraints.constraint_idx;
    let selected: Vec<_> = roots
        .iter()
        .copied()
        .filter(|&i| probe[i] != F::ZERO)
        .collect();
    assert_eq!(selected.len(), 1);
    let mut mutant = dag.clone();
    mutant
        .constraints
        .constraint_idx
        .retain(|&i| i != selected[0]);
    assert!(mutant
        .constraints
        .constraint_idx
        .iter()
        .all(|&i| values[i] == F::ZERO));
    assert_ne!(values[selected[0]], F::ZERO);
}

#[test]
fn judgment_boundary_open_hash_checks_constructor_and_digest_records() {
    use vlean_circuit::store::{APP, BVAR, CONST, FVAR, LAM, LET, NAT, PI, PROJ, SORT, STR};
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for kind in [APP, BVAR, CONST, FVAR, LAM, LET, NAT, PI, PROJ, SORT, STR] {
        let spec = vlean_circuit::judgment::open_hash(kind);
        let dag = program(&circuit, &vk, &spec);
        let input = inputs(&[("valid", 1), ("id", 1)]);
        let mut records = Records::default();
        let mut node = vec![F::ZERO; 8];
        let evaluate = |records: &Records| {
            let r = row(&spec, &input, records);
            eval_all(&dag.constraints.nodes, &r, &r, &[], true, true)
        };
        node[0] = F::from_u32(kind);
        records.insert((Bus::Expr, F::ONE), node.clone());
        let valid = evaluate(&records);
        assert!(dag
            .constraints
            .constraint_idx
            .iter()
            .all(|&i| valid[i] == F::ZERO));
        if kind == CONST || kind == PROJ {
            for bus in if kind == CONST {
                &[Bus::Address, Bus::LevelsHash][..]
            } else {
                &[Bus::Address][..]
            } {
                let committed = if *bus == Bus::LevelsHash {
                    hash::level_list(&[]).unwrap()
                } else {
                    hash::axiom(
                        0,
                        &hash::name_str(&hash::name_anon(), "Owner").unwrap(),
                        &hash::expr_sort(&hash::level_zero()),
                    )
                    .unwrap()
                    .address
                };
                records.insert((*bus, F::ZERO), committed.to_vec());
                let table_accepts = |m: &[F]| m[0] == F::ZERO && m[1..] == committed;
                let honest = evaluate(&records);
                let port = lookup_port(dag, &honest, *bus, table_accepts);
                assert!(failed_lookups(dag, &honest, *bus, table_accepts).is_empty());
                records.insert((*bus, F::ZERO), vec![F::ONE; 8]);
                assert_lookup_rejects(dag, &evaluate(&records), *bus, port, table_accepts);
                records.remove(&(*bus, F::ZERO));
            }
        }
        node[0] = F::from_u32(17);
        records.insert((Bus::Expr, F::ONE), node.clone());
        let probe = evaluate(&records);
        node[0] = F::from_u32(if kind == APP { FVAR } else { APP });
        records.insert((Bus::Expr, F::ONE), node);
        assert_equation_rejects(dag, &probe, &evaluate(&records));
    }
}

#[test]
fn judgment_boundary_exports_rejects_two_valid_mode_rows() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let spec = vlean_circuit::boundary::exports_air();
    let dag = program(&circuit, &vk, &spec);
    let public = hash::export_empty();
    let ordinary = inputs(&[("valid", 1)]);
    let judgment = inputs(&[("valid", 1), ("judgment-mode", 1)]);
    let empty = Inputs::default();
    let first = spec.witness(&ordinary, &judgment, &Records::default(), &public, false);
    let next = spec.witness(&judgment, &empty, &Records::default(), &public, true);
    let padding = spec.witness(&empty, &empty, &Records::default(), &public, true);
    let evaluate = |r: &[F]| eval_all(&dag.constraints.nodes, &first, r, &public, true, false);
    assert!(dag
        .constraints
        .constraint_idx
        .iter()
        .all(|&i| evaluate(&padding)[i] == F::ZERO));
    let ordinary_next = spec.witness(&ordinary, &empty, &Records::default(), &public, true);
    assert_equation_rejects(dag, &evaluate(&ordinary_next), &evaluate(&next));
}

#[test]
fn judgment_boundary_level_offsets_reach_the_range_table() {
    use p3_field::PrimeField32;
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for import in [true, false] {
        let spec = vlean_circuit::judgment::opening(import, 5);
        let dag = program(&circuit, &vk, &spec);
        for offset in ["kl", "kr"] {
            let accepts = |m: &[F]| m[0].as_canonical_u32() < 4096;
            let evaluate = |x| {
                let r = row(
                    &spec,
                    &inputs(&[("valid", 1), ("rank", 1), (offset, x)]),
                    &Records::default(),
                );
                eval_all(&dag.constraints.nodes, &r, &r, &[], true, true)
            };
            assert!(
                failed_lookups(dag, &evaluate((1 << 28) - 1), Bus::Range12, accepts).is_empty()
            );
            let port = lookup_port(dag, &evaluate(3 << 16), Bus::Range12, |m| {
                m == [F::from_u32(3)]
            });
            assert_lookup_rejects(dag, &evaluate(1 << 28), Bus::Range12, port, accepts);
        }
    }
}

#[test]
fn judgment_boundary_open_expression_bound_reaches_the_range_table() {
    use p3_field::PrimeField32;
    use vlean_circuit::store::BVAR;
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let spec = vlean_circuit::judgment::open_hash(BVAR);
    let dag = program(&circuit, &vk, &spec);
    let mut records = Records::default();
    let mut node = vec![F::ZERO; 8];
    node[0] = F::from_u32(BVAR);
    records.insert((Bus::Expr, F::ONE), node);
    let evaluate = |bound| {
        let input = inputs(&[("valid", 1), ("id", 1), ("bound", bound)]);
        let r = row(&spec, &input, &records);
        eval_all(&dag.constraints.nodes, &r, &r, &[], true, true)
    };
    let accepts = |m: &[F]| m[0].as_canonical_u32() < 4096;
    assert!(failed_lookups(dag, &evaluate((1 << 28) - 1), Bus::Range12, accepts).is_empty());
    let port = lookup_port(dag, &evaluate(3 << 16), Bus::Range12, |m| {
        m == [F::from_u32(3)]
    });
    assert_lookup_rejects(dag, &evaluate(1 << 28), Bus::Range12, port, accepts);
}

#[test]
fn judgment_boundary_unsealed_family_stage_has_a_missing_completion_lookup() {
    use judgment_boundary::{fact, mixed};
    use vlean_cert::{ImportEntry, JudgmentKind};
    let (mut cert, _) = emit(INDUCTIVES, &["eliminateEmpty"]);
    let zero = cert
        .stores
        .levels
        .rows
        .iter()
        .find(|r| r.node.node == LevelNode::Zero)
        .unwrap()
        .seq;
    let z = hash::level_zero();
    mixed(&mut cert).imports.push(ImportEntry::Judgment {
        opening: fact(JudgmentKind::LvlLeq, zero, zero),
        core: conditional_core(5, z, z),
    });
    check(&cert).unwrap();
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let (traces, missing) =
        vlean_prove::kernel::witness::build_with(&circuit, &cert, &vk, |rows, records, _| {
            let (_, id) = records
                .iter()
                .find_map(|(key, data)| {
                    (key.0 == Bus::Slot
                        && data[0] == F::from_u32(vlean_circuit::store::IND)
                        && data[6] == F::ZERO)
                        .then_some(*key)
                })
                .expect("imported inductive");
            let mut stage = inputs(&[("valid", 1), ("rank", 1), ("last", 0)]);
            stage.insert("c".into(), id);
            rows.insert("adm-family-type".into(), vec![stage]);
        })
        .unwrap();
    assert!(!missing.keys().any(|(b, _)| *b == Bus::BatchMode.index()));
    assert!(missing.keys().any(|(b, _)| *b == Bus::BlockDone.index()));
    reject_trace(
        &circuit,
        &vk,
        &traces,
        Failure::Bus(Bus::BlockDone),
        "unsealed family stage",
    );
}

#[test]
fn nested_constructor_suffixes_keep_generated_types_distinct() {
    use p3_field::PrimeField32;
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for tail in [false, true] {
        let spec = vlean_circuit::names::component(tail, true);
        let dag = program(&circuit, &vk, &spec);
        for (suffix, plain, allowed) in [
            ("Bar_2", false, false),
            ("Bar_2", true, false),
            ("Bar2", true, true),
            ("Bar_x", false, true),
        ] {
            let mut input = inputs(&[
                ("valid", 1),
                ("depth", 1),
                ("remaining", suffix.len() as u32),
                ("no-underscore", u32::from(plain)),
            ]);
            for (i, b) in suffix.bytes().enumerate() {
                input.insert(format!("word{i}"), F::from_u8(b));
            }
            let row = row(&spec, &input, &Records::default());
            let values = eval_all(&dag.constraints.nodes, &row, &row, &[], false, false);
            let equations = dag
                .constraints
                .constraint_idx
                .iter()
                .all(|&i| values[i] == F::ZERO);
            let low = failed_lookups(dag, &values, Bus::Range, |m| {
                m[0].as_canonical_u32() <= u16::MAX.into()
            });
            let high = failed_lookups(dag, &values, Bus::Range12, |m| {
                m[0].as_canonical_u32() < 1 << 12
            });
            assert_eq!(
                equations && low.is_empty() && high.is_empty(),
                allowed,
                "{} {suffix} plain={plain}",
                spec.name
            );
        }
    }
}

#[test]
fn anonymous_slot_openings_require_the_anonymous_digest_and_an_allowed_kind() {
    use vlean_circuit::store::{slot_air, AXIOM, IND};
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let spec = slot_air();
    let dag = program(&circuit, &vk, &spec);
    for (kind, name, allowed) in [
        (AXIOM, hash::name_anon(), true),
        (IND, hash::name_anon(), false),
        (AXIOM, hash::ZERO, false),
    ] {
        let mut input = inputs(&[("valid", 1), ("rank", 1), ("kind", kind)]);
        for (i, x) in name.into_iter().enumerate() {
            input.insert(format!("name.{i}"), x);
        }
        let row = row(&spec, &input, &Records::default());
        let values = eval_all(&dag.constraints.nodes, &row, &row, &[], true, true);
        assert_eq!(
            dag.constraints
                .constraint_idx
                .iter()
                .all(|&i| values[i] == F::ZERO),
            allowed
        );
    }
}

#[test]
fn name_components_bind_macro_scopes_to_the_last_string() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let spec = vlean_circuit::names::component(false, false);
    let dag = program(&circuit, &vk, &spec);
    for (numeric, words, parent_scoped, expected) in [
        (false, b"_hyg".as_slice(), false, true),
        (false, b"_hygX".as_slice(), true, false),
        (true, &[1][..], true, true),
        (true, &[1][..], false, false),
    ] {
        for claimed in [false, true] {
            let mut input = inputs(&[
                ("valid", 1),
                ("depth", 2),
                ("remaining", words.len() as u32),
                ("numeric", u32::from(numeric)),
                ("parent-scoped", u32::from(parent_scoped)),
                ("macro-scoped", u32::from(claimed)),
            ]);
            for (i, x) in words.iter().enumerate() {
                input.insert(format!("word{i}"), F::from_u8(*x));
            }
            let row = row(&spec, &input, &Records::default());
            let values = eval_all(&dag.constraints.nodes, &row, &row, &[], false, false);
            assert_eq!(
                dag.constraints
                    .constraint_idx
                    .iter()
                    .all(|&i| values[i] == F::ZERO),
                claimed == expected
            );
        }
    }
}
