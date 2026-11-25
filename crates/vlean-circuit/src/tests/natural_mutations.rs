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

fn binary_literal_certificate() -> Certificate {
    emit(
        NAT_ARITHMETIC,
        &[
            "literalSub",
            "literalSubTrunc",
            "literalMul",
            "literalDiv",
            "literalMod",
            "literalGcd",
            "literalLand",
            "literalLor",
            "literalXor",
            "literalPow",
            "literalShiftL",
            "literalShiftR",
            "pinDiv",
            "pinDivZero",
            "pinModZero",
            "pinGcdLeft",
            "pinGcdRight",
            "pinShiftLeftZero",
            "pinShiftRightZero",
            "pinPowBase",
        ],
    )
}

/// Exercise the producer with an actual rule lookup. Only the header is needed
/// here: the length and top digit determine the word count without materializing
/// the 128 MiB tail. All header constraints and active range lookups are checked.
#[test]
fn literal_typing_and_reductions_at_the_word_boundary() {
    use crate::air::{Bus, Inputs, Records};
    use p3_matrix::dense::RowMajorMatrix;
    use vlean_spike::interactions::{assign_multiplicities, collect_lookups, eval_all, Trace};
    let m = nested::Mutations::new();
    let (air, _) = m.circuit.locate("literal-hash").unwrap();
    let crate::Table::Single(header) = &m.circuit.tables[air - 2] else {
        unreachable!()
    };
    let bits = u64::from(hash::NAT_MAX_WORDS) * 64;
    let successors = literal_successor_certificate();
    let add = emit(LITERALS, &["computedLiteralIndex"]);
    let binary = binary_literal_certificate();
    let cases = [
        (&successors, "infer-nat", "e"),
        (&successors, "check-nat", "e"),
        (&successors, "red-nat-succ", "e"),
        (&successors, "red-nat-succ-lit", "e_prime"),
        (&add, "red-nat-add", "e_prime"),
        (&binary, "red-nat-sub", "e_prime"),
        (&binary, "red-nat-sub-trunc", "e_prime"),
        (&binary, "red-nat-mul", "e_prime"),
        (&binary, "red-nat-div", "e_prime"),
        (&binary, "red-nat-div-zero", "e_prime"),
        (&binary, "red-nat-mod", "e_prime"),
        (&binary, "red-nat-mod-zero", "e_prime"),
        (&binary, "red-nat-gcd-left", "e_prime"),
        (&binary, "red-nat-gcd-right", "e_prime"),
        (&binary, "red-nat-land", "e_prime"),
        (&binary, "red-nat-lor", "e_prime"),
        (&binary, "red-nat-xor", "e_prime"),
        (&binary, "red-nat-pow", "e_prime"),
        (&binary, "red-nat-pow-base", "e_prime"),
        (&binary, "red-nat-shift-left", "e_prime"),
        (&binary, "red-nat-shift-left-zero", "e_prime"),
        (&binary, "red-nat-shift-right", "e_prime"),
        (&binary, "red-nat-shift-right-zero", "e_prime"),
    ];
    for (cert, mode, field) in cases {
        let mut cert = cert.clone();
        let mut row = cert
            .rules
            .iter()
            .find(|r| {
                r.rule == mode
                    || (mode.ends_with("-nat")
                        && matches!(r.rule.as_str(), "check-nat" | "infer-nat"))
            })
            .unwrap()
            .clone();
        row.rule = mode.into();
        let (consumer, _) = m.circuit.locate(mode).unwrap();
        // Keep one consumer in this grouped AIR, so another row cannot supply its demand.
        cert.rules.retain(|r| {
            m.circuit
                .locate(&r.rule)
                .is_none_or(|(air, _)| air != consumer)
        });
        cert.rules.push(row);
        let normalized = crate::normalize::certificate(cert.clone()).unwrap();
        let id = F::from_u64(number(normalized.rules.last().unwrap(), field));
        let mut honest = m.traces(&cert);
        let mut traces = vec![None; honest.len()];
        traces[consumer] = honest[consumer].take();
        let key = (Bus::NatBounded.index(), vec![id]);
        let demand = *collect_lookups(&m.vk, &traces)
            .get(&key)
            .unwrap_or_else(|| panic!("{mode} omits the bounded-literal lookup"));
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

#[test]
fn reverse_successor_replay_checks_the_word_limit_before_the_carry_chain() {
    let mut cert = literal_successor_certificate();
    let mut row = cert.rules.last().unwrap().clone();
    assert_eq!(row.rule, "red-nat-succ");
    let store = &mut cert.stores.expressions;
    let mut literal = store
        .rows
        .iter()
        .find(|r| r.id(store.providers) == Some(number(&row, "e")))
        .unwrap()
        .clone();
    literal.seq = store
        .rows
        .iter()
        .filter(|r| r.tag == literal.tag)
        .map(|r| r.seq)
        .max()
        .unwrap()
        + 1;
    row.fields.insert(
        "e".into(),
        Field::Integer(literal.id(store.providers).unwrap()),
    );
    let bits = u64::from(hash::NAT_MAX_WORDS) * 64;
    let mut digits = vec![0; bits.div_ceil(24) as usize];
    let top = 1 << ((bits - 1) % 24);
    *digits.last_mut().unwrap() = top;
    literal.node.node = ExprNode::Nat { digits };
    store.rows.push(literal);
    cert.rules.push(row);
    // At the limit replay proceeds to the omitted 45-million-row addition chain.
    for (digit, expected) in [
        (top, "missing structural premise NatAdd"),
        (top * 2, "successor exceeds numeral limit"),
    ] {
        let ExprNode::Nat { digits } =
            &mut cert.stores.expressions.rows.last_mut().unwrap().node.node
        else {
            unreachable!()
        };
        *digits.last_mut().unwrap() = digit;
        let err = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn binary_result_replay_checks_the_word_limit_before_arithmetic() {
    let mut cert = binary_literal_certificate();
    let mut rows = std::collections::BTreeMap::new();
    for r in &cert.rules {
        if r.rule.starts_with("red-nat-")
            && r.fields.contains_key("B")
            && !r.rule.starts_with("red-nat-beq")
            && !r.rule.starts_with("red-nat-ble")
        {
            rows.insert(r.rule.clone(), r.clone());
        }
    }
    assert!(
        rows.len() >= 18,
        "missing arithmetic cases: {:?}",
        rows.keys()
    );
    let store = &mut cert.stores.expressions;
    let mut literal = store
        .rows
        .iter()
        .find(|r| matches!(r.node.node, ExprNode::Nat { .. }))
        .unwrap()
        .clone();
    literal.seq = store
        .rows
        .iter()
        .filter(|r| r.tag == literal.tag)
        .map(|r| r.seq)
        .max()
        .unwrap()
        + 1;
    let id = literal.id(store.providers).unwrap();
    let bits = u64::from(hash::NAT_MAX_WORDS) * 64;
    let mut digits = vec![0; (bits / 24 + 1) as usize];
    *digits.last_mut().unwrap() = 1 << (bits % 24);
    literal.node.node = ExprNode::Nat { digits };
    store.rows.push(literal);
    for (mode, mut row) in rows {
        row.fields.insert("e_prime".into(), Field::Integer(id));
        cert.rules.push(row);
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(
            error.contains("result exceeds numeral limit"),
            "{mode}: {error}"
        );
        cert.rules.pop();
    }
}
