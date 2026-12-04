use super::{
    emit,
    nested::{Expect, Mutations},
    rule_rows, string, F,
};
use openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode;
use p3_field::PrimeCharacteristicRing;
use vlean_circuit::air::{c, Bus, Spec};

#[test]
fn rule_store_records_require_same_id_bus_gate_and_width() {
    let mut s = Spec::new_rule("record-probe");
    let g = s.valid.clone();
    let id = s.input("id");
    let other = s.input("other");
    let first = s.record::<8>(Bus::Expr, id.clone(), &g);
    let width = s.width();
    let normalized = other.clone() + id.clone() - other.clone();
    assert_eq!(s.record::<8>(Bus::Expr, normalized, &g), first);
    assert_eq!(s.width(), width);
    assert_ne!(s.record::<8>(Bus::Expr, id.clone() + c(1), &g), first);
    let next = s.record::<8>(Bus::Expr, id.next(), &g);
    assert_ne!(next, first);
    s.public = 2;
    let public = s.record::<8>(Bus::Expr, s.pv(s.input_column("id").unwrap()), &g);
    assert_ne!(public, first);
    assert_ne!(public, next);
    assert_ne!(s.record::<8>(Bus::Expr, other.clone(), &g), first);
    assert_ne!(s.record::<8>(Bus::Expr, id.clone(), &other), first);
    assert_ne!(
        s.record::<8>(
            Bus::Expr,
            id.clone(),
            &(g.clone() + c(0) + other.clone() - other)
        ),
        first
    );
    assert_ne!(s.record::<6>(Bus::Level, id.clone(), &g)[0], first[0]);
    assert_ne!(s.record::<6>(Bus::Expr, id.clone(), &g)[0], first[0]);
    assert_ne!(
        s.record::<8>(Bus::ExprHash, id.clone(), &g),
        s.record::<8>(Bus::ExprHash, id, &g)
    );
}

#[test]
fn beta_record_rejects_mutations_to_each_authenticated_field() {
    let m = Mutations::new();
    let mut traces = m.honest(&emit(string::SOURCE, &["stringRightAlias"]));
    let (air, rows) = rule_rows(&m.circuit, &traces, "red-beta");
    let dag = &m.vk.inner.per_air[air].symbolic_constraints;
    let start = rows[0] * traces[air].as_ref().unwrap().matrix.width;
    for (bus, expected) in [(Bus::Expr, 6), (Bus::ExprArray, 2)] {
        let records: Vec<_> = dag
            .interactions
            .iter()
            .filter(|i| i.bus_index == bus.index())
            .collect();
        assert_eq!(records.len(), expected);
        let mut ids = std::collections::HashSet::new();
        for record in records {
            assert!(ids.insert(record.message[0]), "duplicate id on {bus:?}");
            for &field in &record.message {
                let SymbolicExpressionNode::Variable(var) = &dag.constraints.nodes[field] else {
                    panic!("expected an authenticated record column")
                };
                let cell = start + var.index;
                traces[air].as_mut().unwrap().matrix.values[cell] += F::ONE;
                m.reject(
                    &traces,
                    Expect::Bus(bus),
                    "changed authenticated rule field",
                );
                traces[air].as_mut().unwrap().matrix.values[cell] -= F::ONE;
            }
        }
    }
}
