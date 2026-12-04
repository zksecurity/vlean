//! Single-cell mutations on the actual expression store in a verified-by-debugger trace.
use super::{
    emit,
    nested::{Expect, Mutations},
    reject_trace, string, F,
};
use openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_circuit::{
    air::Bus,
    store::{APP, LAM, PI},
};
use vlean_prove::kernel::interactions::eval_all;

#[test]
fn shared_binary_store_gadgets_reject_bad_cells_for_each_kind() {
    let m = Mutations::new();
    let mut traces = m.honest(&emit(string::SOURCE, &["stringRightAlias", "stringIota"]));
    let (air, _) = m.circuit.locate("expression-2").unwrap();
    let vlean_circuit::Table::Single(spec) = &m.circuit.tables()[air - 2] else {
        unreachable!()
    };
    let kind_col = spec.input_column("kind").unwrap();
    let dag = &m.vk.inner.per_air[air].symbolic_constraints;
    assert_eq!(
        (
            spec.width(),
            dag.interactions.len(),
            dag.constraints.constraint_idx.len()
        ),
        (166, 44, 86)
    );
    let union = dag
        .interactions
        .iter()
        .find(|i| i.bus_index == Bus::AxiomUnion.index())
        .unwrap();
    assert_eq!(
        dag.interactions
            .iter()
            .filter(|i| i.bus_index == Bus::AxiomUnion.index())
            .count(),
        1
    );
    let children: Vec<_> = dag
        .interactions
        .iter()
        .filter(|i| {
            i.bus_index == Bus::Expr.index() && i.count_weight == 1 && i.count == union.count
        })
        .collect();
    assert_eq!(children.len(), 2);
    let column = |node| match &dag.constraints.nodes[node] {
        SymbolicExpressionNode::Variable(var) => var.index,
        _ => panic!("expected a local record column"),
    };
    let a = column(children[0].message[1]);
    let b = column(children[1].message[1]);
    assert_eq!(b, a + 8);
    // The shared column block comprises two lt splits, the two records, the
    // binder zero test and decrement, then three four-column bounded maxima.
    let zero = b + 8;
    let decrement = zero + 2;
    let width = spec.width();
    let column_of = |key| spec.input_column(key).unwrap();
    for (kind, open_body) in [
        (APP, None),
        (LAM, Some(true)),
        (LAM, Some(false)),
        (PI, Some(true)),
        (PI, Some(false)),
    ] {
        let original = &traces[air].as_ref().unwrap().matrix.values;
        let (r, row) = original
            .chunks_exact(width)
            .enumerate()
            .filter(|(_, row)| row[0] == F::ONE && row[kind_col] == F::from_u32(kind))
            .find(|(_, row)| open_body.is_none_or(|open| open == (row[b + 4] != F::ZERO)))
            .unwrap_or_else(|| panic!("fixture needs kind {kind} with open body {open_body:?}"));
        let row = row.to_vec();
        let eval = |row: &[F]| eval_all(&dag.constraints.nodes, row, row, &[], false, false);
        let values = eval(&row);
        assert_eq!(values[union.count], F::ONE);
        let binder = kind != APP;
        let body_bound = row[b + 4].as_canonical_u32();
        assert_eq!(row[decrement], F::from_bool(binder && body_bound != 0));
        for (index, name) in ["lbr", "fvb", "lpb"].into_iter().enumerate() {
            let rhs = row[b + 4 + index]
                .as_canonical_u32()
                .saturating_sub(u32::from(index == 0 && binder));
            let lhs = row[a + 4 + index].as_canonical_u32();
            assert_eq!(row[column_of(name)].as_canonical_u32(), lhs.max(rhs));
        }
        assert_eq!(
            union.message.iter().map(|&i| values[i]).collect::<Vec<_>>(),
            [row[column_of("ax")], row[a + 7], row[b + 7], F::ZERO]
        );

        // G is affine in three selector columns. Activate a second kind while
        // preserving the honest row's first selector.
        let selectors: Vec<_> = (0..width)
            .filter(|&i| {
                let mut probe = row.clone();
                probe[i] += F::ONE;
                eval(&probe)[union.count] == F::TWO
            })
            .collect();
        assert_eq!(selectors.len(), 3);
        for i in selectors {
            let offset = r * width + i;
            traces[air].as_mut().unwrap().matrix.values[offset] += F::ONE;
            m.reject(
                &traces,
                Expect::Air("expression-2"),
                "inconsistent binary selector",
            );
            traces[air].as_mut().unwrap().matrix.values[offset] = row[i];
        }

        for i in (a - 4..=decrement + 12).chain(["lbr", "fvb", "lpb"].map(column_of)) {
            // x*z=0 and x*inv=1-z leave inv free at x=0. APP disables both equations.
            if (i == zero && !binder) || (i == zero + 1 && (!binder || body_bound == 0)) {
                continue;
            }
            let offset = r * width + i;
            traces[air].as_mut().unwrap().matrix.values[offset] += F::ONE;
            reject_trace(
                &m.engine,
                &m.circuit,
                &traces,
                &format!("kind {kind}, shared column {i}"),
            );
            traces[air].as_mut().unwrap().matrix.values[offset] = row[i];
        }
        let ax = r * width + column_of("ax");
        traces[air].as_mut().unwrap().matrix.values[ax] += F::ONE;
        m.reject(
            &traces,
            Expect::Bus(Bus::AxiomUnion),
            "incorrect binary axiom union",
        );
        traces[air].as_mut().unwrap().matrix.values[ax] -= F::ONE;
        let id = row[column_of("seq")] * F::from_u32(4) + F::TWO;
        for (child, lo) in [("x", a - 4), ("y", a - 2)] {
            let i = column_of(child);
            let offset = r * width + i;
            traces[air].as_mut().unwrap().matrix.values[offset] = id;
            m.reject(
                &traces,
                Expect::Air("expression-2"),
                "child has the row's own id",
            );
            // Also rebuild the difference split for -1. The range provider must
            // reject even though the child-order split equation is now satisfied.
            let base = r * width + lo;
            let wrapped = (-F::ONE).as_canonical_u32();
            traces[air].as_mut().unwrap().matrix.values[base] = F::from_u32(wrapped & 65535);
            traces[air].as_mut().unwrap().matrix.values[base + 1] = F::from_u32(wrapped >> 16);
            m.reject(
                &traces,
                Expect::Bus(Bus::Range12),
                "wrapped child-order difference",
            );
            traces[air].as_mut().unwrap().matrix.values[base..base + 2]
                .copy_from_slice(&row[lo..lo + 2]);
            traces[air].as_mut().unwrap().matrix.values[offset] = row[i];
        }
    }
}
