//! Run the actual symbolic gadget on one row, with the fixed range table's
//! exact membership predicate. Mutations never ask the witness to repair a cell.
use openvm_stark_backend::{
    air_builders::symbolic::{get_symbolic_builder, SymbolicConstraintsDag},
    keygen::types::TraceWidth,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_circuit::air::{Bus, Spec};
use vlean_prove::kernel::SpecWitness;
use vlean_prove::kernel::{Inputs, Records};
use vlean_spike::{interactions::eval_all, F};

fn program(spec: &Spec) -> SymbolicConstraintsDag<F> {
    let width = TraceWidth {
        preprocessed: None,
        cached_mains: vec![],
        common_main: spec.width(),
    };
    let symbolic = get_symbolic_builder::<F, _>(spec, &width).constraints();
    assert!(symbolic.max_constraint_degree() <= 3);
    symbolic.into()
}

fn accepts(dag: &SymbolicConstraintsDag<F>, row: &[F]) -> bool {
    let v = eval_all(&dag.constraints.nodes, row, row, &[], true, true);
    dag.constraints
        .constraint_idx
        .iter()
        .all(|&i| v[i] == F::ZERO)
        && dag.interactions.iter().all(|i| {
            let bits = if i.bus_index == Bus::Range.index() {
                16
            } else {
                assert_eq!(i.bus_index, Bus::Range12.index());
                12
            };
            assert_eq!(i.message.len(), 1);
            v[i.count] == F::ZERO
                || (v[i.count] == F::ONE && v[i.message[0]].as_canonical_u32() < (1 << bits))
        })
}

#[test]
fn bounded_maximum_rejects_wrong_selection_product_and_limbs() {
    let limit = 1 << 28;
    for by_key in [false, true] {
        let mut spec = Spec::new("maximum-probe", 0);
        let g = spec.valid.clone();
        let [a, b, out] = ["a", "b", "out"].map(|k| spec.input(k));
        if by_key {
            let [ka, kb] = ["ka", "kb"].map(|k| spec.input(k));
            spec.max_by(&g, ka, kb, a, b, out);
        } else {
            spec.max(&g, a, b, out);
        }
        let dag = program(&spec);
        let choose = spec.width() - 4;
        let product = choose + 1;
        let lo = choose + 2;
        let hi = choose + 3;
        for (ka, kb) in [(0, limit - 1), (limit - 1, 0), (30, 31), (32, 31), (31, 31)] {
            let (a, b) = if by_key { (91, 62) } else { (ka, kb) };
            let left = ka >= kb;
            let input: Inputs = [
                ("valid", 1),
                ("a", a),
                ("b", b),
                ("ka", ka),
                ("kb", kb),
                ("out", if left { a } else { b }),
            ]
            .into_iter()
            .map(|(k, n)| (k.into(), F::from_u32(n)))
            .collect();
            let row = spec.witness(&input, &Inputs::default(), &Records::default(), &[], true);
            assert!(accepts(&dag, &row));
            let mut padding = row.clone();
            padding[0] = F::ZERO;
            padding[choose] = F::TWO;
            padding[product] = F::TWO * (F::from_u32(ka) - F::from_u32(kb));
            assert!(accepts(&dag, &padding));
            if by_key {
                let mut other = row.clone();
                other[spec.input_column(if left { "b" } else { "a" }).unwrap()] += F::ONE;
                assert!(accepts(&dag, &other));
            }
            let mut cells = vec![
                0,
                choose,
                product,
                lo,
                hi,
                spec.input_column("out").unwrap(),
            ];
            let constrained_inputs: &[&str] = if !by_key {
                &["a", "b"]
            } else if left {
                &["ka", "kb", "a"]
            } else {
                &["ka", "kb", "b"]
            };
            cells.extend(
                constrained_inputs
                    .iter()
                    .map(|name| spec.input_column(name).unwrap()),
            );
            for index in cells {
                let mut bad = row.clone();
                // An ordinary maximum permits either selector at equality.
                bad[index] = if index == choose {
                    F::TWO
                } else {
                    bad[index] + F::ONE
                };
                assert!(
                    !accepts(&dag, &bad),
                    "by_key={by_key}, keys=({ka},{kb}), cell={index}"
                );
            }

            // Recompute every dependent cell for the opposite branch. Only
            // range membership can distinguish this row from the honest one.
            let q = F::from_bool(!left);
            let diff = F::from_u32(ka) - F::from_u32(kb);
            let p = q * diff;
            let gap = (p + p - diff - if by_key { F::ONE - q } else { F::ZERO }).as_canonical_u32();
            let mut opposite = row;
            opposite[choose] = q;
            opposite[product] = p;
            opposite[lo] = F::from_u32(gap & 0xffff);
            opposite[hi] = F::from_u32(gap >> 16);
            opposite[spec.input_column("out").unwrap()] = F::from_u32(if left { b } else { a });
            assert_eq!(accepts(&dag, &opposite), !by_key && ka == kb);
        }
    }
}

#[test]
fn range_limbs_reject_out_of_table_values_even_with_a_consistent_split() {
    let mut spec = Spec::new("range-probe", 0);
    let g = spec.valid.clone();
    let x = spec.input("x");
    spec.range(&g, x);
    let dag = program(&spec);
    let inputs = [
        ("valid".into(), F::ONE),
        ("x".into(), F::from_u32((1 << 28) - 1)),
    ]
    .into_iter()
    .collect();
    let row = spec.witness(&inputs, &Inputs::default(), &Records::default(), &[], true);
    assert!(accepts(&dag, &row));
    assert_eq!(dag.interactions.len(), 2);
    for (cell, replacement) in [(2, 65536), (3, 4096), (3, 65535)] {
        let mut bad = row.clone();
        bad[cell] = F::from_u32(replacement);
        assert!(!accepts(&dag, &bad));
        bad[1] = bad[2] + F::from_u32(65536) * bad[3];
        let values = eval_all(&dag.constraints.nodes, &bad, &bad, &[], true, true);
        assert!(dag
            .constraints
            .constraint_idx
            .iter()
            .all(|&i| values[i] == F::ZERO));
        assert!(!accepts(&dag, &bad));
    }
}

#[test]
fn range12_provider_rejects_changed_values_and_multiplicity() {
    use super::{
        emit,
        nested::{Expect, Mutations},
        PHASE,
    };
    let m = Mutations::new();
    let honest = m.honest(&emit(PHASE, &["idProof"]));
    let air = vlean_circuit::RANGE12_AIR;
    let table = &honest[air].as_ref().unwrap().matrix;
    assert_eq!((table.width, table.values.len()), (2, 8192));
    for (cell, reason) in [
        (0, Expect::Air("range12")),
        (2, Expect::Air("range12")),
        (8190, Expect::Air("range12")),
        (1, Expect::Bus(Bus::Range12)),
    ] {
        let mut bad = honest.clone();
        bad[air].as_mut().unwrap().matrix.values[cell] += F::ONE;
        m.reject(&bad, reason, "changed range12 provider cell");
    }
}
