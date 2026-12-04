use super::*;
use nested::{Expect, Mutations};
use quotient::{app, rejected, set, shape};
use vlean_circuit::air::Bus;
use vlean_prove::kernel::SpecWitness;
use vlean_prove::KernelTraces;

pub(super) const SOURCE: &str = include_str!("../../../../../tests/lean/Step6String.ndjson");
pub(super) const EXPORTS: &[&str] = &[
    "stringScalarsEq",
    "stringEmptyEq",
    "stringIota",
    "String.toByteArray_empty",
];

#[test]
fn string_certificates_cover_the_three_kernel_sites() {
    let (cert, mut importer) = emit_with_importer(SOURCE, EXPORTS);
    let m = Mutations::new();
    let replay = vlean_refcheck::check(&cert).unwrap();
    let traces = m.honest(&cert);
    assert_eq!(
        hash::from_u32s(replay.export_root).as_slice(),
        &traces[EXPORTS_AIR].as_ref().unwrap().public_values
    );
    for (e, (_, expected)) in
        replay
            .exports
            .iter()
            .zip(expected_exports(&cert, &mut importer, EXPORTS))
    {
        assert_eq!(
            hash::core(
                &hash::from_u32s(e.address),
                &hash::from_u32s(e.info),
                &hash::from_u32s(e.axioms)
            ),
            expected
        );
    }
    for name in [
        "defeq-string",
        "red-iota-string",
        "red-proj-string",
        "string-expand",
        "string-list-nil",
        "string-list-cons",
    ] {
        assert!(cert.rules.iter().any(|r| r.rule == name), "{name}");
    }
    let mut cells: Vec<_> = cert
        .rules
        .iter()
        .filter(|r| r.rule == "string-list-cons")
        .map(|r| (number(r, "i"), number(r, "scalar")))
        .collect();
    cells.sort();
    assert_eq!(
        cells.iter().map(|p| p.1).collect::<Vec<_>>(),
        [0, 233, 128578, 233, 97, 98, 99, 128578]
    );
}

#[test]
fn string_equality_accepts_a_separately_stored_right_head() {
    let mut cert = emit(SOURCE, &["stringEmptyEq"]);
    let mut eq = cert
        .rules
        .iter()
        .find(|r| r.rule == "defeq-string")
        .unwrap()
        .clone();
    let expanded = number(&eq, "expanded");
    let ExprNode::App {
        function: head,
        argument: list,
    } = cert.stores.expressions.rows[expanded as usize].node.node
    else {
        unreachable!()
    };
    let mut duplicate = cert.stores.expressions.rows[head as usize].clone();
    let ExprNode::Const { slot, levels } = duplicate.node.node else {
        unreachable!()
    };
    let other = cert.stores.expressions.rows.len() as u64;
    duplicate.seq = other;
    cert.stores.expressions.rows.push(duplicate);
    let b = app(&mut cert, other, list);
    let mut add = |name, rank, fields: &[(&str, u64)]| {
        let mut r = quotient::rule(name, fields);
        r.rank = Some(rank);
        cert.rules.push(r);
    };
    add("lvleqa-nil", 1, &[("us", levels), ("vs", levels)]);
    add(
        "defeq-const",
        2,
        &[
            ("a", head),
            ("b", other),
            ("c", slot),
            ("us", levels),
            ("vs", levels),
            ("premise_0_rank", 1),
        ],
    );
    add(
        "defeq-app",
        3,
        &[
            ("a", expanded),
            ("b", b),
            ("f", head),
            ("g", other),
            ("x", list),
            ("y", list),
            ("premise_0_rank", 2),
        ],
    );
    set(&mut eq, "b", b);
    set(&mut eq, "normalized", expanded);
    set(&mut eq, "premise_2_rank", 3);
    eq.fields.remove("premise_1_rank");
    eq.rank = Some(eq.rank.unwrap().max(4));
    cert.rules.push(eq);
    // Congruence relates terms the kernel's `whnf_core` leaves unchanged.
    shape(&mut cert, expanded);
    shape(&mut cert, b);
    vlean_refcheck::check(&cert).unwrap();
    Mutations::new().honest(&cert);
}

#[derive(Clone, Copy)]
enum Side {
    Function,
    Argument,
}
use Side::{Argument, Function};

fn replace(c: &mut Certificate, id: u64, path: &[Side], leaf: u64) -> u64 {
    let Some((side, rest)) = path.split_first() else {
        return leaf;
    };
    let ExprNode::App { function, argument } = c.stores.expressions.rows[id as usize].node.node
    else {
        panic!("expected an application")
    };
    let (f, x) = match side {
        Function => (replace(c, function, rest, leaf), argument),
        Argument => (function, replace(c, argument, rest, leaf)),
    };
    app(c, f, x)
}

#[test]
fn string_primitives_require_their_own_imported_addresses() {
    let m = Mutations::new();
    let cert = emit(SOURCE, &["stringScalarsEq"]);
    for (rule, field, path, donor) in [
        (
            "string-list-nil",
            "xs",
            &[Function][..],
            hash::list_cons_address(),
        ),
        (
            "string-list-nil",
            "xs",
            &[Argument][..],
            hash::char_of_nat_address(),
        ),
        (
            "string-list-cons",
            "xs",
            &[Function, Function, Function][..],
            hash::list_nil_address(),
        ),
        (
            "string-list-cons",
            "xs",
            &[Function, Function, Argument][..],
            hash::char_of_nat_address(),
        ),
        (
            "string-list-cons",
            "xs",
            &[Function, Argument, Function][..],
            hash::string_of_list_address(),
        ),
        (
            "string-expand",
            "expanded",
            &[Function][..],
            hash::char_address(),
        ),
    ] {
        let mut c = cert.clone();
        let mut r = c.rules.iter().find(|r| r.rule == rule).unwrap().clone();
        // Preserve the target occurrence's empty or singleton-zero universe list.
        let mut id = number(&r, field);
        for side in path {
            let ExprNode::App { function, argument } =
                c.stores.expressions.rows[id as usize].node.node
            else {
                unreachable!()
            };
            id = match side {
                Function => function,
                Argument => argument,
            };
        }
        let ExprNode::Const { levels, .. } = c.stores.expressions.rows[id as usize].node.node
        else {
            unreachable!()
        };
        let slot = c
            .imports
            .iter()
            .find(|i| i.address == hash::to_u32s(&donor))
            .unwrap()
            .slot;
        let other = c
            .stores
            .expressions
            .rows
            .iter()
            .find(|r| r.node.node == (ExprNode::Const { slot, levels }))
            .unwrap()
            .seq;
        let out = replace(&mut c, number(&r, field), path, other);
        set(&mut r, field, out);
        c.rules.push(r);
        rejected(
            &m,
            &c,
            "string primitive address or universes differ",
            Expect::Bus(Bus::Address),
        );
    }
}

#[test]
fn string_suffix_binds_length_and_each_scalar_to_its_position() {
    let m = Mutations::new();
    let cert = emit(SOURCE, &["stringScalarsEq"]);
    // Include both sides of the literal header/chunk boundary. All list
    // and Char.ofNat applications agree with the replacement digit.
    for i in [0, 1, 5, 6, 7] {
        let mut c = cert.clone();
        let mut r = c
            .rules
            .iter()
            .find(|r| r.rule == "string-list-cons" && number(r, "i") == i)
            .unwrap()
            .clone();
        let value = if i == 1 { 0 } else { 233 };
        let digits = if value == 0 {
            vec![]
        } else {
            vec![value as u32]
        };
        let literal = c
            .stores
            .expressions
            .rows
            .iter()
            .find(|r| {
                r.node.node
                    == (ExprNode::Nat {
                        digits: digits.clone(),
                    })
            })
            .unwrap()
            .seq;
        let xs = replace(
            &mut c,
            number(&r, "xs"),
            &[Function, Argument, Argument],
            literal,
        );
        set(&mut r, "xs", xs);
        set(&mut r, "scalar", value);
        c.rules.push(r);
        rejected(
            &m,
            &c,
            "string scalar differs at position",
            Expect::Bus(Bus::StringScalar),
        );
    }
    // Correct scalar, canonical nonzero Nat with the right length, wrong digit.
    let mut c = cert.clone();
    let mut r = c
        .rules
        .iter()
        .find(|r| r.rule == "string-list-cons" && number(r, "scalar") == 233)
        .unwrap()
        .clone();
    let wrong = c
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| matches!(&r.node.node, ExprNode::Nat { digits } if digits == &[97]))
        .unwrap()
        .seq;
    let xs = replace(
        &mut c,
        number(&r, "xs"),
        &[Function, Argument, Argument],
        wrong,
    );
    set(&mut r, "xs", xs);
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "character Nat literal differs from scalar",
        Expect::Bus(Bus::NatDigit),
    );

    let mut c = cert.clone();
    let mut nil = c
        .rules
        .iter()
        .find(|r| r.rule == "string-list-nil")
        .unwrap()
        .clone();
    let length = number(&nil, "i");
    set(&mut nil, "i", length - 1);
    c.rules.push(nil);
    rejected(
        &m,
        &c,
        "string suffix ends at wrong length",
        Expect::Air("group-string"),
    );

    let mut c = cert.clone();
    let mut r = c
        .rules
        .iter()
        .find(|r| r.rule == "string-list-cons" && number(r, "i") == 0)
        .unwrap()
        .clone();
    let nonzero = c
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| matches!(&r.node.node,ExprNode::Nat {digits} if digits==&[233]))
        .unwrap()
        .seq;
    let xs = replace(
        &mut c,
        number(&r, "xs"),
        &[Function, Argument, Argument],
        nonzero,
    );
    set(&mut r, "xs", xs);
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "character Nat literal differs from scalar",
        Expect::Air("group-string"),
    );
}

#[test]
fn string_expansion_is_scoped_to_its_consumers() {
    let m = Mutations::new();
    let cert = emit(SOURCE, &["stringEmptyEq"]);
    let eq = cert
        .rules
        .iter()
        .find(|r| r.rule == "defeq-string")
        .unwrap();
    let mut c = cert.clone();
    let mut r = eq.clone();
    let b = number(&r, "normalized");
    set(&mut r, "b", b);
    r.fields.remove("premise_2_rank");
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "string expansion requires a constant",
        Expect::Air("group-string"),
    );

    // The immediate function of a two-argument String.ofList application
    // is itself an application. It cannot match the kernel's bare constant.
    let mut c = cert.clone();
    let mut r = eq.clone();
    let expanded = number(&r, "expanded");
    let ExprNode::App { argument: list, .. } =
        c.stores.expressions.rows[expanded as usize].node.node
    else {
        unreachable!()
    };
    let overapplied = app(&mut c, expanded, list);
    set(&mut r, "b", overapplied);
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "string expansion requires a constant",
        Expect::Air("group-string"),
    );

    let mut c = cert.clone();
    let s = number(eq, "a");
    let x = number(eq, "expanded");
    let mut r = RuleInstance {
        rule: "defeq-red".into(),
        fields: Default::default(),
        rank: Some(eq.rank.unwrap() + 1),
    };
    for (k, id) in [
        ("a", s),
        ("a_prime", x),
        ("b", x),
        ("strict", 1),
        ("premise_0_rank", number(eq, "premise_0_rank")),
    ] {
        set(&mut r, k, id);
    }
    c.rules.push(r);
    rejected(&m, &c, "missing ranked premise", Expect::Bus(Bus::Red));
}

#[test]
fn string_major_reductions_require_their_own_expansion() {
    let m = Mutations::new();
    for (export, rule) in [
        ("stringIota", "red-iota-string"),
        ("String.toByteArray_empty", "red-proj-string"),
    ] {
        let mut cert = emit(SOURCE, &[export]);
        let row = cert.rules.iter_mut().find(|row| row.rule == rule).unwrap();
        set(row, "premise_2_rank", 0);
        rejected(
            &m,
            &cert,
            "missing ranked premise",
            Expect::Bus(Bus::StringExpansion),
        );
    }
}

#[test]
fn string_lists_cross_the_inline_and_chunk_boundaries() {
    let names = [
        "stringEmptyEq",
        "stringLength1",
        "stringLength6",
        "stringLength7",
        "stringLength14",
        "stringLength15",
    ];
    let c = emit(SOURCE, &names);
    vlean_refcheck::check(&c).unwrap();
    let mut m = Mutations::new();
    let traces = m.honest(&c);
    assert!(c
        .rules
        .iter()
        .filter(|row| row.rule == "defeq-string")
        .any(|eq| {
            c.rules.iter().any(|row| {
                row.rule == "defeq-symm"
                    && number(row, "a") == number(eq, "b")
                    && number(row, "b") == number(eq, "a")
                    && number(row, "premise_0_rank") == eq.rank.unwrap()
            })
        }));
    let lengths: std::collections::BTreeSet<_> = c
        .rules
        .iter()
        .filter(|r| r.rule == "string-list-nil")
        .map(|r| number(r, "i"))
        .collect();
    assert_eq!(lengths, [0, 1, 6, 7, 14, 15].into_iter().collect());
    let (air, header_rows) = rule_rows(&m.circuit, &traces, "literal-hash");
    let id_col = witness_column(&m.circuit, "literal-hash", "id");
    let tail_col = witness_column(&m.circuit, "literal-hash", "has-tail");
    let normalized = vlean_prove::kernel::normalize::certificate(c.clone()).unwrap();
    for length in [hash::INLINE, hash::INLINE + 1] {
        let id = normalized
            .stores
            .expressions
            .rows
            .iter()
            .find_map(|row| {
                matches!(&row.node.node, ExprNode::Str { value } if value.chars().count() == length)
                    .then(|| row.id(normalized.stores.expressions.providers).unwrap())
            })
            .unwrap();
        let mut bad = traces.clone();
        let matrix = &mut bad[air].as_mut().unwrap().matrix;
        let row = header_rows
            .iter()
            .copied()
            .find(|r| matrix.values[r * matrix.width + id_col] == F::from_u64(id))
            .unwrap();
        let flag = &mut matrix.values[row * matrix.width + tail_col];
        assert_eq!(*flag, F::from_bool(length > hash::INLINE));
        *flag = F::ONE - *flag;
        reject_trace(
            &m.engine,
            &m.circuit,
            &bad,
            "incorrect overflow at the inline boundary",
        );
    }
    // Every one of the scalar-providing header and overflow slots is used.
    // Delete it from the symbolic key. Honest consumers lose their matching
    // messages, including the first position of a second overflow chunk.
    for (name, count) in [("literal-hash", hash::INLINE), ("literal-chunk", 8)] {
        let (air, _) = m.circuit.locate(name).unwrap();
        let indices: Vec<_> = m.vk.inner.per_air[air]
            .symbolic_constraints
            .interactions
            .iter()
            .enumerate()
            .filter(|(_, x)| x.bus_index == Bus::StringScalar.index())
            .map(|(i, _)| i)
            .collect();
        assert_eq!(indices.len(), count);
        for i in indices {
            let removed = m.vk.inner.per_air[air]
                .symbolic_constraints
                .interactions
                .remove(i);
            assert_eq!(
                m.unbalanced_buses(&traces),
                [Bus::StringScalar.index()].into_iter().collect()
            );
            m.vk.inner.per_air[air]
                .symbolic_constraints
                .interactions
                .insert(i, removed);
        }
    }
}

#[test]
fn string_suffix_rejects_wrong_kinds_universes_and_disconnected_expansions() {
    let cert = emit(SOURCE, &["stringScalarsEq"]);
    let m = Mutations::new();
    let cons = cert
        .rules
        .iter()
        .find(|r| r.rule == "string-list-cons")
        .unwrap()
        .clone();
    for (name, field, path, arity) in [
        (
            "string-list-cons",
            "xs",
            &[Function, Function, Function][..],
            1,
        ),
        (
            "string-list-cons",
            "xs",
            &[Function, Function, Argument][..],
            0,
        ),
        (
            "string-list-cons",
            "xs",
            &[Function, Argument, Function][..],
            0,
        ),
        ("string-list-nil", "xs", &[Function][..], 1),
        ("string-list-nil", "xs", &[Argument][..], 0),
        ("string-expand", "expanded", &[Function][..], 0),
        ("defeq-string", "b", &[Function][..], 0),
    ] {
        let mut c = cert.clone();
        let mut r = c.rules.iter().find(|r| r.rule == name).unwrap().clone();
        let mut id = number(&r, field);
        for side in path {
            let ExprNode::App { function, argument } =
                c.stores.expressions.rows[id as usize].node.node
            else {
                unreachable!()
            };
            id = match side {
                Function => function,
                Argument => argument,
            };
        }
        let mut h = c.stores.expressions.rows[id as usize].clone();
        let ExprNode::Const { slot, .. } = h.node.node else {
            unreachable!()
        };
        let levels = c
            .stores
            .level_arrays
            .rows
            .iter()
            .find(|row| {
                let vlean_cert::ArrayNode::Snoc { entry, .. } = row.node.node else {
                    return false;
                };
                row.node.len == 1
                    && row.node.lpb == 0
                    && c.stores.levels.rows[entry as usize].node.node != LevelNode::Zero
            })
            .unwrap();
        h.seq = c.stores.expressions.rows.len() as u64;
        h.node.node = ExprNode::Const {
            slot,
            levels: levels.seq,
        };
        h.node.lpb = levels.node.lpb;
        let leaf = h.seq;
        c.stores.expressions.rows.push(h);
        let changed = replace(&mut c, number(&r, field), path, leaf);
        set(&mut r, field, changed);
        c.rules.push(r);
        assert_eq!(c.slots.rows[slot as usize].node.u, arity);
        rejected(
            &m,
            &c,
            "string primitive address or universes differ",
            Expect::Air("group-string"),
        );
    }
    let mut c = cert.clone();
    let mut nil = c
        .rules
        .iter()
        .find(|r| r.rule == "string-list-nil")
        .unwrap()
        .clone();
    let nat = c
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| matches!(&r.node.node,ExprNode::Nat{digits} if digits.is_empty()))
        .unwrap()
        .seq;
    set(&mut nil, "s", nat);
    set(&mut nil, "i", 0);
    c.rules.push(nil);
    rejected(
        &m,
        &c,
        "needs a string literal",
        Expect::Air("group-string"),
    );

    let mut c = cert.clone();
    c.rules.retain(|r| r.rule != "string-expand");
    rejected(
        &m,
        &c,
        "missing ranked premise",
        Expect::Bus(Bus::StringExpansion),
    );

    let mut c = cert.clone();
    let mut r = cons.clone();
    let i = number(&r, "i");
    set(&mut r, "i", i + 1);
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "missing ranked premise",
        Expect::Bus(Bus::StringList),
    );
    let mut c = cert;
    c.stores.expressions.rows[nat as usize].node.node = ExprNode::Nat { digits: vec![0] };
    let err = vlean_refcheck::check(&c).unwrap_err().to_string();
    assert!(
        err.contains("natural literal digits are not canonical"),
        "{err}"
    );
    let err = m.circuit.traces(&c, &m.vk).err().unwrap().to_string();
    assert!(
        err.contains("natural literal digits are not canonical"),
        "{err}"
    );
}

#[test]
fn string_equality_requires_the_pinned_right_head_even_on_a_convertible_alias() {
    let m = Mutations::new();
    let mut cert = emit(SOURCE, &["stringRightAlias"]);
    let mut eq = cert
        .rules
        .iter()
        .find(|r| r.rule == "defeq-string")
        .unwrap()
        .clone();
    let expanded = number(&eq, "expanded");
    let beta = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-beta" && number(r, "e_prime") == expanded)
        .unwrap();
    let lambda = number(beta, "e");
    let beta_rank = beta.rank.unwrap();
    let red = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-app" && number(r, "e_prime") == lambda)
        .unwrap();
    let alias = number(red, "e");
    let app_rank = red.rank.unwrap();
    let rank = app_rank.max(beta_rank) + 1;
    for (offset, name, fields) in [
        (
            0,
            "red-trans",
            vec![
                ("e", alias),
                ("e1", lambda),
                ("e2", expanded),
                ("premise_0_rank", app_rank),
                ("premise_1_rank", beta_rank),
            ],
        ),
        (
            1,
            "defeq-red",
            vec![
                ("a", alias),
                ("a_prime", expanded),
                ("b", expanded),
                ("premise_0_rank", rank),
            ],
        ),
        (
            2,
            "defeq-symm",
            vec![("a", expanded), ("b", alias), ("premise_0_rank", rank + 1)],
        ),
    ] {
        let mut r = quotient::rule(name, &fields);
        r.rank = Some(rank + offset);
        cert.rules.push(r);
    }
    // The reduction of the alias ends at the expansion, which `whnf_core` leaves unchanged.
    shape(&mut cert, expanded);
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    // The other function takes the same list and reduces to this very expansion.
    // Its premise-3 ConstType is genuine. Only its address differs.
    set(&mut eq, "b", alias);
    set(&mut eq, "normalized", expanded);
    eq.fields.remove("premise_1_rank");
    set(&mut eq, "premise_2_rank", rank + 2);
    eq.rank = Some(rank + 3);
    cert.rules.push(eq);
    rejected(
        &m,
        &cert,
        "string primitive address or universes differ",
        Expect::Bus(Bus::Address),
    );
    assert_eq!(
        m.unbalanced_buses(&m.traces(&cert)),
        [Bus::Address.index()].into_iter().collect()
    );
}

#[test]
fn string_expand_needs_the_whole_list_and_literal_check() {
    let m = Mutations::new();
    let cert = emit(SOURCE, &["stringScalarsEq"]);
    let expand = cert
        .rules
        .iter()
        .find(|r| r.rule == "string-expand")
        .unwrap();
    let suffix = cert
        .rules
        .iter()
        .find(|r| {
            r.rule == "string-list-cons"
                && number(r, "s") == number(expand, "s")
                && number(r, "i") == 1
        })
        .unwrap();
    for (bus, diagnostic) in [
        (Bus::StringList, "missing ranked premise 0 StringList"),
        (Bus::Check, "missing ranked premise 2 Check"),
    ] {
        let mut c = cert.clone();
        let mut r = expand.clone();
        if bus == Bus::StringList {
            let list = number(suffix, "xs");
            let expanded = replace(&mut c, number(&r, "expanded"), &[Argument], list);
            set(&mut r, "list", list);
            set(&mut r, "expanded", expanded);
            set(&mut r, "premise_0_rank", suffix.rank.unwrap());
        } else {
            assert_ne!(number(&r, "premise_2_rank"), 0);
            set(&mut r, "premise_2_rank", 0);
        }
        c.rules.push(r);
        let err = vlean_refcheck::check(&c).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{err}");
        let traces = m.traces(&c);
        assert!(m.failing_airs(&traces).is_empty());
        assert_eq!(m.unbalanced_buses(&traces), [bus.index()].into());
    }
}

#[test]
fn literal_hash_checks_unicode_scalar_boundaries() {
    use p3_field::PrimeField32;
    use vlean_prove::kernel::interactions::eval_all;
    use vlean_prove::kernel::{Inputs, Records};

    let m = Mutations::new();
    let (air, _) = m.circuit.locate("literal-hash").unwrap();
    let vlean_circuit::Table::Single(header) = &m.circuit.tables()[air - 2] else {
        unreachable!()
    };
    let dag = &m.vk.inner.per_air[air].symbolic_constraints;
    let mut expr = vec![F::ZERO; 8];
    expr[0] = F::from_u32(vlean_circuit::store::STR);
    expr[1] = F::ONE;
    let records = Records::from_iter([((Bus::Expr, F::ZERO), expr)]);
    for digit in [0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000] {
        for high in [false, true] {
            let mut inputs = Inputs::from_iter([
                ("valid".into(), F::ONE),
                ("used0".into(), F::ONE),
                ("digit0".into(), F::from_u32(digit)),
                ("high0".into(), F::from_bool(high)),
            ]);
            // Recompute every dependent witness column, including comparison limbs.
            // Supply the full short-string commitment even for an invalid scalar.
            // The range checks below independently decide scalar validity.
            let chain = hash::hash_tagged(hash::tag::EXPR_STR, &[1, digit.into()], &[]).unwrap();
            inputs.extend(
                chain
                    .into_iter()
                    .enumerate()
                    .map(|(i, limb)| (format!("chain.{i}"), limb)),
            );
            let mut row = header.witness(&inputs, &inputs, &records, &[], true);
            let values = eval_all(&dag.constraints.nodes, &row, &row, &[], true, true);
            assert!(dag
                .constraints
                .constraint_idx
                .iter()
                .all(|&i| values[i] == F::ZERO));
            // The low limbs are canonical low 16 bits in the honest split.
            // Give the prover an alternative witness with legal 12-bit high
            // limbs. A wrapped difference must then fail the local equation.
            let ranges: Vec<_> = dag
                .interactions
                .iter()
                .filter(|x| x.bus_index == Bus::Range12.index() && values[x.count] != F::ZERO)
                .map(|x| x.message[0])
                .collect();
            let lows: Vec<_> = dag
                .interactions
                .iter()
                .filter(|x| x.bus_index == Bus::Range.index() && values[x.count] != F::ZERO)
                .map(|x| x.message[0])
                .collect();
            assert!(lows
                .iter()
                .all(|&i| values[i].as_canonical_u32() < (1 << 16)));
            let legal = char::from_u32(digit).is_some() && high == (digit >= 0xe000);
            assert_eq!(
                ranges
                    .iter()
                    .all(|&i| values[i].as_canonical_u32() < 1 << 12),
                legal,
                "digit={digit:#x}, high={high}"
            );
            for &high_limb in &ranges {
                use openvm_stark_backend::air_builders::symbolic::SymbolicExpressionNode;
                let SymbolicExpressionNode::Variable(hi) = &dag.constraints.nodes[high_limb] else {
                    panic!("expected a literal-hash high limb");
                };
                row[hi.index] = F::from_u32(row[hi.index].as_canonical_u32() & 0xfff);
            }
            let constrained = eval_all(&dag.constraints.nodes, &row, &row, &[], true, true);
            assert!(lows
                .iter()
                .all(|&i| constrained[i].as_canonical_u32() < (1 << 16)));
            assert!(ranges
                .iter()
                .all(|&i| constrained[i].as_canonical_u32() < 1 << 12));
            assert_eq!(
                dag.constraints
                    .constraint_idx
                    .iter()
                    .all(|&i| constrained[i] == F::ZERO),
                legal,
                "literal-hash digit={digit:#x}, high={high}"
            );
        }
    }
}
