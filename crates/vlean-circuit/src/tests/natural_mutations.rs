use super::*;
use p3_field::PrimeField32;

#[test]
fn primitive_rows_reject_other_slots_results_and_malformed_digits() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let (air, _) = circuit.locate("literal-hash").unwrap();
    let crate::Table::Single(header) = &circuit.tables[air - 2] else {
        unreachable!()
    };
    for (name, form) in [
        ("literalSuccessorIndex", "succ-lit"),
        ("pinBeqGreater", "beq-greater"),
        ("literalSub", "sub"),
        ("literalMul", "mul"),
        ("pinDivZero", "div-zero"),
        ("pinModZero", "mod-zero"),
        ("pinGcdLeft", "gcd-left"),
        ("literalPow", "pow"),
        ("literalShiftL", "shift-left"),
        ("literalShiftR", "shift-right"),
        ("literalLand", "land"),
        ("literalLor", "lor"),
        ("literalXor", "xor"),
    ] {
        let succ = form == "succ-lit";
        let cert = emit(if succ { LITERALS } else { NAT_ARITHMETIC }, &[name]);
        let rule = format!("red-nat-{form}");
        let reduction = cert.rules.iter().find(|r| r.rule == rule).unwrap();
        let operand = number(reduction, if succ { "pred" } else { "A" });
        let normalized = crate::normalize::certificate(cert.clone()).unwrap();
        let normalized_reduction = normalized.rules.iter().find(|r| r.rule == rule).unwrap();
        let trace_operand = number(normalized_reduction, if succ { "pred" } else { "A" });
        let result = number(reduction, "e_prime");
        let other = cert
            .stores
            .expressions
            .rows
            .iter()
            .find(|r| {
                matches!(&r.node.node, ExprNode::Nat { .. })
                    && r.id(cert.stores.expressions.providers) != Some(result)
            })
            .unwrap()
            .id(cert.stores.expressions.providers)
            .unwrap();
        let wrong_slot = cert
            .slots
            .rows
            .iter()
            .filter_map(|r| r.id(cert.slots.providers))
            .find(|&c| c != number(reduction, "c"))
            .unwrap();
        for (key, value) in [("c", wrong_slot), ("e_prime", other)] {
            let mut extra = reduction.clone();
            extra.fields.insert(key.into(), Field::Integer(value));
            let mut bad = cert.clone();
            bad.rules.push(extra);
            assert!(vlean_refcheck::check(&bad).is_err(), "{rule} {key}");
            let (traces, _) = crate::witness::build(&circuit, &bad, &vk).unwrap();
            reject_trace(&engine, &circuit, &traces, &rule);
        }
        for bad_digit in [0, 1 << 24] {
            let mut bad = cert.clone();
            let store = &mut bad.stores.expressions;
            let expression = store
                .rows
                .iter_mut()
                .find(|r| r.id(store.providers) == Some(operand))
                .unwrap();
            let ExprNode::Nat { digits } = &mut expression.node.node else {
                unreachable!()
            };
            let last = digits.len() - 1;
            assert!(last < hash::INLINE);
            digits[last] = bad_digit;
            assert!(vlean_refcheck::check(&bad).is_err(), "{rule}");
            // Honest trace generation refuses noncanonical literals before hashing.
            // Apply the identical digit substitution directly to that literal's AIR row.
            let mut traces = circuit.traces(&cert, &vk).unwrap();
            let matrix = &mut traces[air].as_mut().unwrap().matrix;
            let row = matrix
                .values
                .chunks_mut(matrix.width)
                .find(|row| {
                    row[0] == F::ONE
                        && row[header.input_column("id").unwrap()] == F::from_u64(trace_operand)
                })
                .unwrap();
            row[header.input_column(&format!("digit{last}")).unwrap()] = F::from_u32(bad_digit);
            reject_trace(&engine, &circuit, &traces, &rule);
        }
    }
}

#[test]
fn product_chains_require_exact_endpoints_and_range_checked_witnesses() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (theorem, rule, key, replacement) in [
        ("literalMul", "nat-product-start", "i", 0),
        ("literalMul", "nat-product-complete", "swap", 2),
        ("literalMul", "nat-product-inner-step", "j", 7),
        (
            "literalMul",
            "nat-product-inner-step",
            "bridge",
            u64::from(F::ORDER_U32) - 119,
        ),
        ("pinDiv", "nat-product-small", "bridge", 1),
        (
            "literalShiftR",
            "nat-shift-right",
            "al",
            u64::from(F::ORDER_U32) - 4,
        ),
    ] {
        let mut bad = emit(NAT_ARITHMETIC, &[theorem]);
        let row = bad.rules.iter_mut().find(|r| r.rule == rule).unwrap();
        assert_ne!(number(row, key), replacement);
        row.fields.insert(key.into(), Field::Integer(replacement));
        assert!(vlean_refcheck::check(&bad).is_err(), "{rule} {key}");
        let (traces, _) = crate::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, rule);
    }
    // Re-use the low digit of a genuine two-limb product as a single-limb proof.
    let cert = emit(NAT_ARITHMETIC, &["literalMul", "pinDiv"]);
    let root = cert.rules.iter().find(|r| r.rule == "red-nat-mul").unwrap();
    let mut fake = cert
        .rules
        .iter()
        .find(|r| r.rule == "nat-product-small")
        .unwrap()
        .clone();
    for (to, from) in [("a", "A"), ("b", "B"), ("v", "e_prime")] {
        fake.fields.insert(to.into(), root.fields[from].clone());
    }
    let mut bad = cert;
    bad.rules.push(fake);
    assert!(vlean_refcheck::check(&bad).is_err());
    let (traces, _) = crate::witness::build(&circuit, &bad, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "two-limb product in the small rule",
    );
}

#[test]
fn both_literal_typing_airs_consume_the_bounded_natural_fact() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for rule in ["infer-nat", "check-nat"] {
        let (air, member) = circuit.locate(rule).unwrap();
        assert!(member.is_none());
        let interactions = &vk.inner.per_air[air].symbolic_constraints.interactions;
        assert!(
            interactions
                .iter()
                .any(|i| i.bus_index == crate::air::Bus::NatBounded.index()),
            "{rule}"
        );
    }
}
