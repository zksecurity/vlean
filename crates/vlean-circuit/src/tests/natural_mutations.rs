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

/// Exercise the producer with an actual typing lookup. Only the header is needed
/// here: the length and top digit determine the word count without materializing
/// the 128 MiB tail. All header constraints and active range lookups are checked.
#[test]
fn literal_typing_at_the_word_boundary() {
    use crate::air::{Bus, Inputs, Records};
    use p3_matrix::dense::RowMajorMatrix;
    use vlean_spike::interactions::{assign_multiplicities, collect_lookups, eval_all, Trace};
    let m = nested::Mutations::new();
    let mut cert = emit(NAT_ARITHMETIC, &["pinDiv"]);
    let typing = cert
        .rules
        .iter()
        .find(|r| matches!(r.rule.as_str(), "infer-nat" | "check-nat"))
        .unwrap()
        .clone();
    let (air, _) = m.circuit.locate("literal-hash").unwrap();
    let crate::Table::Single(header) = &m.circuit.tables[air - 2] else {
        unreachable!()
    };
    let bits = u64::from(hash::NAT_MAX_WORDS) * 64;
    cert.rules.push(typing);
    for mode in ["check-nat", "infer-nat"] {
        cert.rules.last_mut().unwrap().rule = mode.into();
        let normalized = crate::normalize::certificate(cert.clone()).unwrap();
        let id = F::from_u64(number(normalized.rules.last().unwrap(), "e"));
        let (consumer, _) = m.circuit.locate(mode).unwrap();
        let mut honest = m.traces(&cert);
        let mut traces = vec![None; honest.len()];
        traces[consumer] = honest[consumer].take();
        let key = (Bus::NatBounded.index(), vec![id]);
        let demand = collect_lookups(&m.vk, &traces)[&key];
        assert_ne!(demand, F::ZERO);
        for extra in [0, 1] {
            let length = (bits + extra).div_ceil(24);
            let top = 1 << ((bits + extra - 1) % 24);
            let mut inputs = Inputs::from_iter([
                ("valid".into(), F::ONE),
                ("id".into(), id),
                ("has-tail".into(), F::ONE),
                ("nat-top".into(), F::from_u64(top)),
                (
                    "nat-words".into(),
                    F::from_u64(u64::from(hash::NAT_MAX_WORDS) + extra),
                ),
            ]);
            for i in 0..hash::INLINE {
                inputs.insert(format!("used{i}"), F::ONE);
            }
            let mut expr = vec![F::ZERO; 8];
            expr[0] = F::from_u32(crate::store::NAT);
            expr[1] = F::from_u64(length);
            let records = Records::from_iter([((Bus::Expr, id), expr)]);
            let row = header.witness(&inputs, &inputs, &records, &[], true);
            traces[air] = Some(Trace {
                matrix: RowMajorMatrix::new(row, header.width()),
                public_values: vec![],
            });
            let mut counts = HashMap::from([(key.clone(), demand)]);
            assign_multiplicities(&m.vk, &mut traces, &mut counts);
            assert!(counts.is_empty());
            let row = &traces[air].as_ref().unwrap().matrix.values;
            let dag = &m.vk.inner.per_air[air].symbolic_constraints;
            let values = eval_all(&dag.constraints.nodes, row, row, &[], true, true);
            let failed = dag
                .constraints
                .constraint_idx
                .iter()
                .filter(|&&i| values[i] != F::ZERO)
                .count();
            assert_eq!(failed, extra as usize, "{mode}, {length} digits, top {top}");
            for lookup in &dag.interactions {
                if lookup.bus_index == Bus::Range.index() && values[lookup.count] != F::ZERO {
                    assert!(values[lookup.message[0]].as_canonical_u32() < 1 << 16);
                }
            }
        }
    }
}
