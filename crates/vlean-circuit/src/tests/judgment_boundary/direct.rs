//! Concrete rows evaluated against the polynomial and interaction programs from
//! production keygen. Each negative has a single targeted failed relation.
use super::*;
use crate::air::{Bus, Inputs, Records, Spec};
use openvm_stark_backend::air_builders::symbolic::SymbolicConstraintsDag;
use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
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

fn assert_lookup_rejects(dag: &Dag, values: &[F], bus: Bus, accepts: impl Fn(&[F]) -> bool) {
    let failures = failed_lookups(dag, values, bus, &accepts);
    assert_eq!(failures.len(), 1, "{bus:?} negative");
    let mut mutant = dag.clone();
    mutant.interactions.remove(failures[0]);
    assert!(failed_lookups(&mutant, values, bus, accepts).is_empty());
}

#[test]
fn judgment_boundary_opening_hash_steps_reject_invalid_outputs() {
    use hash::{compress, header, tag};
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for import in [true, false] {
        for kind in 1..=5 {
            let spec = crate::judgment::opening(import, kind);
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
                &header(tag::FACT, &[u64::from(kind), 0, 0]).unwrap(),
                &[F::ONE; 8],
            );
            let fact = compress(&fact1, &zero);
            let address = compress(&header(tag::ADDR_FACT, &[]).unwrap(), &fact);
            let core1 = compress(&header(tag::CORE, &[]).unwrap(), &address);
            let info = hash::hash_tagged(tag::INFO_FACT, &[], &[]).unwrap();
            let core2 = compress(&core1, &info);
            let core = compress(&core2, &crate::axiom::empty());
            let accepts = |m: &[F]| {
                compress(m[..8].try_into().unwrap(), m[8..16].try_into().unwrap()) == m[16..]
            };
            let evaluate = |r: &[F]| eval_all(&dag.constraints.nodes, r, r, &[], true, true);
            assert!(failed_lookups(dag, &evaluate(&original), Bus::Compress, accepts).is_empty());
            for digest in [fact1, fact, address, core1, core2, core] {
                // Join two individually consistent hash chains at this output.
                // The suffix still satisfies every subsequent compression.
                let col = original.windows(8).position(|w| w == digest).unwrap();
                let mut invalid = original.clone();
                invalid[col..].copy_from_slice(&alternate[col..]);
                assert_lookup_rejects(dag, &evaluate(&invalid), Bus::Compress, accepts);
            }
        }
    }
}

fn assert_equation_rejects(dag: &Dag, values: &[F]) {
    let fails = |d: &Dag| {
        d.constraints
            .constraint_idx
            .iter()
            .filter(|&&i| values[i] != F::ZERO)
            .count()
    };
    assert_eq!(fails(dag), 1);
    let mut mutant = dag.clone();
    mutant
        .constraints
        .constraint_idx
        .retain(|&i| values[i] == F::ZERO);
    assert_eq!(fails(&mutant), 0);
}

#[test]
fn judgment_boundary_open_hash_checks_constructor_and_digest_records() {
    use crate::store::{APP, BVAR, CONST, FVAR, LAM, LET, NAT, PI, PROJ, SORT, STR};
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for kind in [APP, BVAR, CONST, FVAR, LAM, LET, NAT, PI, PROJ, SORT, STR] {
        let spec = crate::judgment::open_hash(kind);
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
                let table_accepts = |m: &[F]| m == [F::ZERO; 9];
                assert!(failed_lookups(dag, &valid, *bus, table_accepts).is_empty());
                records.insert((*bus, F::ZERO), vec![F::ONE; 8]);
                assert_lookup_rejects(dag, &evaluate(&records), *bus, table_accepts);
                records.remove(&(*bus, F::ZERO));
            }
        }
        node[0] = F::from_u32(if kind == APP { FVAR } else { APP });
        records.insert((Bus::Expr, F::ONE), node);
        assert_equation_rejects(dag, &evaluate(&records));
    }
}

#[test]
fn judgment_boundary_exports_rejects_two_valid_mode_rows() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let spec = crate::boundary::exports_air();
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
    assert_equation_rejects(dag, &evaluate(&next));
}

#[test]
fn judgment_boundary_level_offsets_reach_the_range_table() {
    use p3_field::PrimeField32;
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for import in [true, false] {
        let spec = crate::judgment::opening(import, 5);
        let dag = program(&circuit, &vk, &spec);
        for offset in ["kl", "kr"] {
            let accepts = |m: &[F]| m[0].as_canonical_u32() < 65536;
            let evaluate = |x| {
                let r = row(
                    &spec,
                    &inputs(&[("valid", 1), ("rank", 1), (offset, x)]),
                    &Records::default(),
                );
                eval_all(&dag.constraints.nodes, &r, &r, &[], true, true)
            };
            assert!(failed_lookups(dag, &evaluate((1 << 28) - 1), Bus::Range, accepts).is_empty());
            assert_lookup_rejects(dag, &evaluate(1 << 28), Bus::Range, accepts);
        }
    }
}

#[test]
fn judgment_boundary_unsealed_family_stage_needs_completion_with_an_imported_slot() {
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
    let (traces, missing) = crate::witness::build_with(&circuit, &cert, &vk, |rows, records, _| {
        let (_, id) = records
            .iter()
            .find_map(|(key, data)| {
                (key.0 == Bus::Slot
                    && data[0] == F::from_u32(crate::store::IND)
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
