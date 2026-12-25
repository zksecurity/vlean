//! Test plain equalities at the consuming AIR boundary. A changed store answer alone
//! would unbalance its authentication bus even if the rule omitted the equality.
//! Require a nonzero polynomial in the selected production AIR row itself.
use super::*;
use vlean_circuit::{air::Spec, Table};
use vlean_prove::kernel::{interactions::eval_all, GroupWitness};

struct Control<'a> {
    m: &'a Mutations,
    cert: Certificate,
    traces: Traces,
}

impl<'a> Control<'a> {
    fn new(m: &'a Mutations, cert: Certificate) -> Self {
        vlean_refcheck::check(&cert).unwrap();
        let traces = m.honest(&cert);
        let cert = vlean_prove::kernel::normalize::certificate(cert).unwrap();
        Self { m, cert, traces }
    }

    fn local_failure(
        &self,
        rule: &str,
        label: &str,
        mutate: impl FnOnce(&Spec, &mut [F]) -> Vec<F>,
    ) {
        let (air, rows) = rule_rows(&self.m.circuit, &self.traces, rule);
        let mut bad = self.traces.clone();
        let matrix = &mut bad[air].as_mut().unwrap().matrix;
        let row = matrix
            .values
            .chunks_exact_mut(matrix.width)
            .nth(rows[0])
            .unwrap();
        let instance = self.cert.rules.iter().find(|r| r.rule == rule).unwrap();
        assert_rule_inputs(&self.m.circuit, instance, row);
        let table = &self.m.circuit.tables()[air - IMPORTS_AIR];
        let mut expected = match table {
            Table::Single(spec) => mutate(spec, row),
            Table::Group(group) => {
                let member = self.m.circuit.locate(rule).unwrap().1.unwrap();
                let mut local = group
                    .member_columns(member)
                    .iter()
                    .map(|&i| row[i])
                    .collect::<Vec<_>>();
                let expected = mutate(&group.members()[member], &mut local);
                row.copy_from_slice(&group.place(member, &local));
                expected
            }
        };
        let dag = &self.m.vk.inner.per_air[air]
            .symbolic_constraints
            .constraints;
        let values = eval_all(&dag.nodes, row, row, &[], false, false);
        use p3_field::PrimeField32;
        let mut failed: Vec<_> = dag
            .constraint_idx
            .iter()
            .map(|&i| values[i])
            .filter(|&v| v != F::ZERO)
            .collect();
        failed.sort_by_key(F::as_canonical_u32);
        expected.retain(|&v| v != F::ZERO);
        expected.sort_by_key(F::as_canonical_u32);
        assert!(!expected.is_empty(), "{rule} {label}: degenerate mutation");
        assert_eq!(
            failed.len(),
            expected.len(),
            "{rule} {label}: failing constraint count"
        );
        assert_eq!(failed, expected, "{rule} {label}: consuming AIR residuals");
        assert_eq!(
            self.m.failing_airs(&bad),
            [self.m.circuit.air_name(air).unwrap().to_owned()].into(),
            "{rule} {label}: failing tables"
        );
        // Changing authenticated record answers can also unbalance their buses.
        // The exact residuals and table set isolate the local equality being tested.
        reject_trace(
            &self.m.engine,
            &self.m.circuit,
            &bad,
            &format!("{rule} {label}"),
        );
    }

    fn record(&self, rule: &str, bus: Bus, id: &str, offset: usize, label: &str, sign: i32) {
        self.local_failure(rule, label, |spec, row| {
            let key = spec.clone().input(id);
            let col = spec
                .columns()
                .iter()
                .position(|c| matches!(c,Column::Record(b,e,i) if *b==bus && *e==key && *i==offset))
                .unwrap_or_else(|| panic!("{rule} {label}: no {bus:?} record for {id}"));
            let old = row[col];
            // A level predicate stays boolean in the negative witness.
            row[col] = if bus == Bus::Level {
                F::ONE - row[col]
            } else {
                row[col] + F::ONE
            };
            vec![F::from_i32(sign) * (row[col] - old)]
        });
    }

    fn pin(&self, rule: &str, slot_name: &str, nonempty: &vlean_cert::AxiomSet) {
        let slot = F::from_usize(nested::slot_named(&self.cert, slot_name));
        let (air, rows) = rule_rows(&self.m.circuit, &self.traces, rule);
        let matrix = &self.traces[air].as_ref().unwrap().matrix;
        let cells = &matrix.values[rows[0] * matrix.width..(rows[0] + 1) * matrix.width];
        let dag = &self.m.vk.inner.per_air[air].symbolic_constraints;
        let values = eval_all(&dag.constraints.nodes, cells, cells, &[], false, false);
        let mut addresses = 0;
        for it in dag.interactions.iter().filter(|it| {
            it.bus_index == Bus::Address.index()
                && it.count_weight == 1
                && values[it.count] == F::ONE
        }) {
            addresses += 1;
            // Every address limb is a compile-time constant, so a matching
            // alternative provider cannot turn a changed limb into a valid row.
            for &node in &it.message[1..] {
                assert!(matches!(dag.constraints.nodes[node],
                    openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode::Constant(_)),
                    "{rule}: pinned address must have no witness cell");
            }
        }
        assert!(addresses > 0, "{rule}: expected a pinned-address read");
        let new_id = self
            .cert
            .stores
            .axiom_sets
            .iter()
            .map(|s| s.id)
            .max()
            .unwrap()
            + 1;
        self.local_failure(
            rule,
            &format!("{slot_name} empty axiom set"),
            |spec, row| {
                // Find the Slot.ax response for this specific pin, even when the slot is
                // selected through an expression and several slots carry the same empty set.
                let ax = spec
                    .columns()
                    .iter()
                    .position(|c| matches!(c,Column::Record(Bus::Slot,e,5) if local(row,e)==slot))
                    .unwrap_or_else(|| panic!("{rule} does not read {slot_name}"));
                row[ax] = F::from_u64(new_id);
                let mut changed = Vec::new();
                let mut fields = 0;
                for (col, desc) in spec.columns().iter().enumerate() {
                    if let Column::Record(Bus::AxiomSet, id, i) = desc {
                        if local(row, id) != F::from_u64(new_id) {
                            continue;
                        }
                        fields += 1;
                        match i {
                            0 => row[col] = F::ONE, // length of the singleton
                            1 => row[col] = F::ONE, // opened
                            _ => {
                                let old = row[col];
                                let limb = i - 2;
                                assert_eq!(
                                    old,
                                    vlean_circuit::axiom::empty()[limb],
                                    "{rule} {slot_name}"
                                );
                                row[col] = F::from_u32(nonempty.digest[limb]);
                                changed.push(row[col] - old);
                            }
                        }
                    }
                }
                assert_eq!(
                    fields, 10,
                    "{rule} must open the set selected by {slot_name}"
                );
                changed
            },
        );
    }
}

#[test]
fn arities_projection_indices_and_sort_flags_are_constrained_on_the_use_row() {
    let m = Mutations::new();
    for (source, name, rule, bus, id, offset, label, sign) in [
        (
            CONVERSIONS,
            "indexConversion",
            "iota-certificate-indexed",
            Bus::ExprArray,
            "residual_params",
            3,
            "result parameter count equals constructor prefix length",
            -1,
        ),
        (
            CONVERSIONS,
            "universeEta",
            "defeq-struct",
            Bus::Slot,
            "c",
            1,
            "family universe arity",
            -1,
        ),
        (
            INDUCTIVES,
            "computedFromPackage",
            "eta-major",
            Bus::Slot,
            "c",
            1,
            "family universe arity",
            -1,
        ),
        (
            string::SOURCE,
            "String.toByteArray_empty",
            "red-proj-string",
            Bus::Slot,
            "c",
            1,
            "family universe arity",
            -1,
        ),
        (
            string::SOURCE,
            "String.toByteArray_empty",
            "red-proj-string",
            Bus::ExprArray,
            "args",
            3,
            "argument count equals parameters plus fields",
            1,
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "infer-proj",
            Bus::ExprArray,
            "indices",
            3,
            "zero indices",
            1,
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "infer-proj",
            Bus::Slot,
            "c",
            1,
            "family universe arity",
            1,
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "check-proj",
            Bus::ExprArray,
            "indices",
            3,
            "zero indices",
            1,
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "check-proj",
            Bus::Slot,
            "c",
            1,
            "family universe arity",
            1,
        ),
        (
            INDUCTIVES,
            "computedProjection",
            "red-proj",
            Bus::Slot,
            "c",
            1,
            "family universe arity",
            -1,
        ),
        (
            CONVERSIONS,
            "literalK",
            "red-iota-k",
            Bus::Level,
            "major_level",
            4,
            "major sort zero flag",
            1,
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "projection-guard-fields",
            Bus::Level,
            "l",
            4,
            "selected field sort zero flag",
            1,
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "field-prefix-proof",
            Bus::Level,
            "l",
            4,
            "dependent field sort zero flag",
            1,
        ),
        (
            INDUCTIVES,
            "Package.carrier",
            "projection-guard-former",
            Bus::Level,
            "l",
            4,
            "declared sort zero flag",
            1,
        ),
    ] {
        Control::new(&m, emit(source, &[name])).record(rule, bus, id, offset, label, sign);
    }
    let control = Control::new(&m, emit(string::SOURCE, &["String.toByteArray_empty"]));
    control.local_failure(
        "red-proj-string",
        "constructor ordinal zero",
        |spec, row| {
            let j = spec.input_column("j").unwrap();
            assert_eq!(row[j], F::ZERO);
            row[j] = F::ONE;
            // Keep the 28-bit wire range witness consistent with the new ordinal.
            let ordinal = spec.clone().input("j");
            for (i, column) in spec.columns().iter().enumerate() {
                if matches!(column, Column::Low(e) if e == &ordinal) {
                    row[i] = F::ONE;
                }
            }
            vec![F::ONE]
        },
    );
}

#[test]
fn the_empty_parameter_pair_requires_both_empty_arrays() {
    let m = Mutations::new();
    let cert = control(&m, CONVERSIONS, "parameterConversion");
    let nonempty = cert
        .stores
        .expression_arrays
        .rows
        .iter()
        .find(|r| r.node.len == 1)
        .unwrap()
        .id(cert.stores.expression_arrays.providers)
        .unwrap();
    for field in ["xs", "ys"] {
        let mut bad = cert.clone();
        // Keep the nil provider used by the rest of the certificate. The extra row
        // reads a real snoc array, so all of its store lookups are satisfied.
        let mut extra = with_field(&mut bad, "parameter-pairs-nil", field).clone();
        set(&mut extra, field, nonempty);
        bad.rules.push(extra);
        let error = vlean_refcheck::check(&bad).unwrap_err().to_string();
        assert!(
            error.contains("parameter pair array differs"),
            "{field}: {error}"
        );
        let (traces, missing) =
            vlean_prove::kernel::witness::build(&m.circuit, &bad, &m.vk).unwrap();
        assert!(missing.is_empty(), "{field}: {missing:?}");
        reject_exact(
            &m,
            &traces,
            &["parameter-pairs-nil"],
            &[],
            &format!("parameter-pairs-nil {field}"),
        );
    }
}

#[test]
fn each_implicit_literal_read_checks_the_selected_slots_axiom_set() {
    let m = Mutations::new();
    let source = string_axiom::string_export_with_axiom(string::SOURCE);
    let admitted = emit(
        &source,
        &["charProofAxiom", "Char.ofNat._proof_1", "Char.ofNat"],
    );
    let ax = admitted.slots.rows[nested::slot_named(&admitted, "Char.ofNat")]
        .node
        .ax;
    let singleton = admitted
        .stores
        .axiom_sets
        .iter()
        .find(|s| s.id == ax)
        .unwrap();
    assert_eq!(singleton.addresses.as_ref().unwrap().len(), 1);

    let nested = Control::new(&m, nested_public::with_literal_rows());
    for slot in ["Nat", "Nat.zero", "Nat.succ"] {
        nested.pin("np-view-lit-nat", slot, singleton);
    }
    for slot in [
        "String",
        "Nat.zero",
        "Nat.succ",
        "String.ofList",
        "List.nil",
        "List.cons",
        "Char.ofNat",
    ] {
        nested.pin("np-view-lit-str", slot, singleton);
    }

    let nat = Control::new(
        &m,
        corpus::with_literal_inference(literal_successor_certificate(), "nat"),
    );
    for (rule, slots) in [
        ("red-nat-zero", &["Nat.zero"][..]),
        ("red-nat-succ", &["Nat.succ"]),
        ("red-nat-succ-lit", &["Nat.zero"]),
        ("check-nat", &["Nat", "Nat.zero", "Nat.succ"]),
        ("infer-nat", &["Nat", "Nat.zero", "Nat.succ"]),
    ] {
        for slot in slots {
            nat.pin(rule, slot, singleton);
        }
    }
    let beq = Control::new(
        &m,
        emit(
            NAT_ARITHMETIC,
            &["literalBeqTrue", "literalBeqFalse", "pinBeqGreater"],
        ),
    );
    for (rule, slot) in [
        ("red-nat-beq-true", "Bool.true"),
        ("red-nat-beq-less", "Bool.false"),
        ("red-nat-beq-greater", "Bool.false"),
    ] {
        beq.pin(rule, slot, singleton);
    }
    let ble = Control::new(&m, emit(LITERALS, &["literalBleTrue", "literalBleFalse"]));
    ble.pin("red-nat-ble-true", "Bool.true", singleton);
    ble.pin("red-nat-ble-false", "Bool.false", singleton);
    let string = Control::new(
        &m,
        corpus::with_literal_inference(emit(string::SOURCE, &["stringScalarsEq"]), "string"),
    );
    for rule in ["check-string", "infer-string"] {
        for slot in [
            "String",
            "Nat.zero",
            "Nat.succ",
            "String.ofList",
            "List.nil",
            "List.cons",
            "Char.ofNat",
        ] {
            string.pin(rule, slot, singleton);
        }
    }
    for (rule, slots) in [
        ("string-expand", &["String.ofList"][..]),
        ("string-list-nil", &["List.nil", "Char"]),
        ("string-list-cons", &["List.cons", "Char", "Char.ofNat"]),
    ] {
        for slot in slots {
            string.pin(rule, slot, singleton);
        }
    }
}
