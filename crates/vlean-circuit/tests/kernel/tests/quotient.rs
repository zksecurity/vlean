use super::*;
use nested::{Expect, Mutations};
use vlean_cert::{ArrayNode, Expression, ExpressionArray, Fields};
use vlean_circuit::air::Bus;

pub(super) const PACKAGE: &str = include_str!("../../../../../tests/lean/VectorAttach.ndjson");
pub(super) const IND: &str = include_str!("../../../../../tests/lean/QuotientCases.ndjson");
pub(super) const EXPORTS: &[&str] = &[
    "Quot",
    "Quot.mk",
    "Quot.lift",
    "Quot.ind",
    "Quot.sound",
    "funext",
];

#[test]
fn real_quotient_exports_and_axioms() {
    let m = Mutations::new();
    for (source, names) in [
        (PACKAGE, EXPORTS),
        (IND, &["quotIndMajor"][..]),
        (PACKAGE, &["funext"][..]),
    ] {
        let (cert, mut importer) = emit_with_importer(source, names);
        let replay = vlean_refcheck::check(&cert).unwrap();
        let traces = m.honest(&cert);
        assert_eq!(
            hash::from_u32s(replay.export_root).as_slice(),
            &traces[EXPORTS_AIR].as_ref().unwrap().public_values
        );
        for (export, (name, expected)) in
            replay
                .exports
                .iter()
                .zip(expected_exports(&cert, &mut importer, names))
        {
            assert_eq!(
                hash::core(
                    &hash::from_u32s(export.address),
                    &hash::from_u32s(export.info),
                    &hash::from_u32s(export.axioms)
                ),
                expected
            );
            if matches!(name, "Quot.sound" | "funext") {
                let sound = importer
                    .decls
                    .iter()
                    .find(|d| importer.name_string(d.name) == "Quot.sound")
                    .unwrap()
                    .address;
                assert_eq!(
                    export.axioms,
                    hash::to_u32s(&hash::axiom_set(&[sound]).unwrap())
                );
            }
        }
        if names == EXPORTS {
            let id = cert.exports[4];
            assert_eq!(cert.slots.rows[id as usize].node.kind, SlotKind::Axiom);
            assert!(cert
                .rules
                .iter()
                .any(|r| r.rule == "adm-axiom" && number(r, "c") == id));
        }
        let rule = if source == IND {
            "red-quot-ind"
        } else {
            "red-quot-lift"
        };
        assert!(cert.rules.iter().any(|r| r.rule == rule));
    }
}

/// A rule row with integer fields. A `DefEq` rule row is strict unless `fields` says otherwise.
pub(super) fn rule(name: &str, fields: &[(&str, u64)]) -> RuleInstance {
    let mut fields = fields
        .iter()
        .map(|&(k, v)| (k.to_owned(), Field::Integer(v)))
        .collect::<Fields>();
    if name.starts_with("defeq-") {
        fields
            .entry("strict".to_owned())
            .or_insert(Field::Integer(1));
    }
    RuleInstance {
        rule: name.into(),
        rank: None,
        fields,
    }
}

/// The spine and shape rows of `e`: `Shape(e)` for a term whose head leaves it unchanged under
/// `whnf_core` and which is not a primitive application.
pub(super) fn shape(c: &mut Certificate, e: u64) {
    let mut args = vec![];
    let mut head = e;
    while let ExprNode::App { function, argument } =
        c.stores.expressions.rows[head as usize].node.node
    {
        args.push(argument);
        head = function;
    }
    args.reverse();
    let (_, xs) = spine(c, head, &args);
    let row = match c.stores.expressions.rows[head as usize].node.node {
        ExprNode::Const { slot, levels } => rule(
            "shape-const",
            &[
                ("e", e),
                ("head", head),
                ("args", xs),
                ("c", slot),
                ("us", levels),
            ],
        ),
        _ => rule("shape-other", &[("e", e), ("head", head), ("args", xs)]),
    };
    c.rules.push(row);
}
pub(super) fn set(r: &mut RuleInstance, key: &str, id: u64) {
    r.fields.insert(key.into(), Field::Integer(id));
}

pub(super) fn snoc(c: &mut Certificate, p: u64, x: u64) -> u64 {
    let rows = &mut c.stores.expression_arrays.rows;
    let node = ArrayNode::Snoc {
        prefix: p,
        entry: x,
    };
    if let Some(row) = rows.iter().find(|row| row.node.node == node) {
        return row.seq;
    }
    let a = &rows[p as usize].node;
    let e = &c.stores.expressions.rows[x as usize].node;
    let entry = ExpressionArray {
        node,
        len: a.len + 1,
        lbr: a.lbr.max(e.lbr),
        fvb: a.fvb.max(e.fvb),
    };
    let seq = rows.len() as u64;
    rows.push(Row {
        seq,
        tag: 0,
        node: entry,
    });
    seq
}

pub(super) fn entries(c: &Certificate, mut id: u64) -> Vec<u64> {
    let mut xs = vec![];
    while let ArrayNode::Snoc { prefix, entry } =
        c.stores.expression_arrays.rows[id as usize].node.node
    {
        xs.push(entry);
        id = prefix;
    }
    xs.reverse();
    xs
}

pub(super) fn app(c: &mut Certificate, f: u64, a: u64) -> u64 {
    let rows = &mut c.stores.expressions.rows;
    let node = ExprNode::App {
        function: f,
        argument: a,
    };
    if let Some(r) = rows.iter().find(|r| r.node.node == node) {
        return r.seq;
    }
    let (fun, arg) = (&rows[f as usize].node, &rows[a as usize].node);
    assert!(fun.ax == arg.ax || fun.ax == 0 || arg.ax == 0);
    let e = Expression {
        node,
        lbr: fun.lbr.max(arg.lbr),
        fvb: fun.fvb.max(arg.fvb),
        lpb: fun.lpb.max(arg.lpb),
        ax: fun.ax.max(arg.ax),
    };
    let seq = rows.len() as u64;
    rows.push(Row {
        seq,
        tag: 0,
        node: e,
    });
    seq
}

pub(super) fn spine(c: &mut Certificate, h: u64, args: &[u64]) -> (u64, u64) {
    c.rules.push(rule("spine-head", &[("e", h), ("as", 0)]));
    let (mut f, mut p) = (h, 0);
    for &a in args {
        let out = app(c, f, a);
        let xs = snoc(c, p, a);
        c.rules.push(rule(
            "spine-app",
            &[
                ("f", f),
                ("a", a),
                ("e", out),
                ("h", h),
                ("as", p),
                ("as_prime", xs),
            ],
        ));
        (f, p) = (out, xs);
    }
    (f, p)
}
pub(super) fn get(c: &mut Certificate, xs: u64, i: usize) {
    let entries = entries(c, xs);
    let x = entries[i];
    let mut a = xs;
    for j in (i..entries.len()).rev() {
        let ArrayNode::Snoc {
            prefix: p,
            entry: tail,
        } = c.stores.expression_arrays.rows[a as usize].node.node
        else {
            unreachable!()
        };
        let mut r = rule(
            if j == i { "get-last" } else { "get-prev" },
            &[("a", a), ("p", p), ("i", i as u64), ("e", x)],
        );
        if j != i {
            set(&mut r, "tail", tail)
        }
        c.rules.push(r);
        a = p;
    }
}

pub(super) fn rejected(m: &Mutations, c: &Certificate, reason: &str, expect: Expect) {
    let err = vlean_refcheck::check(c).unwrap_err().to_string();
    assert!(err.contains(reason), "{err}");
    let traces = m.traces(c);
    m.reject(&traces, expect, reason);
}

#[test]
fn quotient_reduction_checks_the_whole_spine() {
    let m = Mutations::new();
    let cert = emit(IND, &["quotIndMajor"]);
    let original = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-quot-ind")
        .unwrap();
    let n = |k| number(original, k);
    let ctor = entries(&cert, n("ctor_args"));
    let prefix = entries(&cert, n("prefix"));
    // Keep each alternative spine and its position lookups authentic. Only
    // the enforced arity distinguishes the under/oversaturated application.
    for extra_ctor_arg in [false, true] {
        let mut c = cert.clone();
        let mut r = original.clone();
        let mut args = ctor.clone();
        if extra_ctor_arg {
            args.push(ctor[2])
        } else {
            args.pop();
        }
        let (mk, ctor_args) = spine(&mut c, n("ctor_head"), &args);
        let mut all = prefix.clone();
        all.push(mk);
        let (e, through) = spine(&mut c, n("head"), &all);
        for (key, v) in [
            ("mk", mk),
            ("major", mk),
            ("ctor_args", ctor_args),
            ("args", through),
            ("e", e),
            ("through", through),
        ] {
            set(&mut r, key, v)
        }
        c.rules
            .push(rule("concat-nil", &[("a", through), ("b", 0)]));
        for i in 0..args.len().min(3) {
            get(&mut c, ctor_args, i);
        }
        c.rules.push(r);
        rejected(
            &m,
            &c,
            "Quot.mk requires exactly three arguments",
            Expect::Air("group-quotient"),
        );
    }
    let mut c = cert.clone();
    let mut r = original.clone();
    // The function really is present and the claimed major follows it,
    // but this prefix has one extra argument.
    let mut long = prefix.clone();
    long.push(prefix[3]);
    let (_, p) = spine(&mut c, n("head"), &long);
    long.push(n("major"));
    let (e, through) = spine(&mut c, n("head"), &long);
    for (key, v) in [
        ("args", through),
        ("e", e),
        ("through", through),
        ("prefix", p),
    ] {
        set(&mut r, key, v)
    }
    for i in [0, 1, 3] {
        get(&mut c, p, i)
    }
    c.rules
        .push(rule("concat-nil", &[("a", through), ("b", 0)]));
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "wrong quotient major position",
        Expect::Air("group-quotient"),
    );

    // An actual saturated input, whose claimed weak-head step has no proof.
    let mut c = cert.clone();
    let mut r = original.clone();
    let mut args = prefix.clone();
    args.push(n("x"));
    let (e, through) = spine(&mut c, n("head"), &args);
    for (key, v) in [
        ("args", through),
        ("e", e),
        ("through", through),
        ("major", n("x")),
        ("premise_2_rank", 0),
    ] {
        set(&mut r, key, v)
    }
    c.rules
        .push(rule("concat-nil", &[("a", through), ("b", 0)]));
    c.rules.push(r);
    rejected(&m, &c, "missing ranked premise", Expect::Bus(Bus::Red));
}

#[test]
fn quotient_admission_requires_eq_and_its_member_template() {
    let m = Mutations::new();
    let cert = emit(IND, &["Quot", "wrongQuot"]);
    let admission = cert
        .rules
        .iter()
        .position(|r| r.rule == "adm-quot-type")
        .unwrap();
    let eq = number(&cert.rules[admission], "eq");
    let mut substituted = cert.clone();
    substituted
        .imports
        .iter_mut()
        .find(|i| i.slot == eq)
        .unwrap()
        .address = hash::to_u32s(&hash::char_address());
    rejected(
        &m,
        &substituted,
        "reserved kernel name at another address",
        Expect::Bus(Bus::Address),
    );
    assert_eq!(
        m.unbalanced_buses(&m.traces(&substituted)),
        [Bus::Address.index()].into_iter().collect()
    );

    // A genuine import with Eq's type and constructor shape under another
    // name. Only the required Eq address distinguishes it at this admission.
    let renamed = IND.replace(r#""str":"Eq""#, r#""str":"OtherEq""#);
    assert_ne!(renamed, IND);
    // Import only the prefix through OtherEq, before the quotient extension.
    let prefix: String = renamed
        .lines()
        .take_while(|l| !l.contains(r#""quot""#))
        .map(|l| format!("{l}\n"))
        .collect();
    let mut imp = vlean_import::Import::new();
    imp.read(Cursor::new(prefix)).unwrap();
    let other = imp
        .decls
        .iter()
        .find(|d| imp.name_string(d.name) == "OtherEq")
        .unwrap();
    let mut c = cert.clone();
    c.slots.rows[eq as usize].node.name =
        hash::to_u32s(&hash::name_str(&hash::name_anon(), "OtherEq").unwrap());
    let opening = c.imports.iter_mut().find(|i| i.slot == eq).unwrap();
    opening.address = hash::to_u32s(&other.address);
    opening.info = hash::to_u32s(&other.info);
    rejected(&m, &c, "canonical Eq inductive", Expect::Bus(Bus::Address));

    // Both types have a real Check at the same rank. Their only difference is
    // the universe of the codomain, Sort u versus Prop.
    let mut c = cert;
    let wrong = c
        .rules
        .iter()
        .find(|r| r.rule == "adm-axiom")
        .unwrap()
        .clone();
    let slot = number(&c.rules[admission], "c");
    c.slots.rows[slot as usize].node.ty = number(&wrong, "t");
    set(&mut c.rules[admission], "S", number(&wrong, "S"));
    set(
        &mut c.rules[admission],
        "premise_1_rank",
        number(&wrong, "premise_0_rank"),
    );
    rejected(
        &m,
        &c,
        "differs from the fixed template",
        Expect::Bus(Bus::ExprHash),
    );
}

#[test]
fn quotient_reduction_requires_the_eliminator_constructor_and_function() {
    let m = Mutations::new();
    let cert = emit(IND, &["quotIndMajor"]);
    let original = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-quot-ind")
        .unwrap();
    let n = |k| number(original, k);
    let args = entries(&cert, n("args"));
    let ctor_args = entries(&cert, n("ctor_args"));
    // Eq has exactly the right universe count and an imported ConstType.
    let other = cert
        .imports
        .iter()
        .find(|i| i.address == hash::to_u32s(&hash::quotient::package().eq))
        .unwrap()
        .slot;
    for replace_major in [false, true] {
        let mut c = cert.clone();
        let mut r = original.clone();
        let mut h = c.stores.expressions.rows[n("head") as usize].clone();
        h.node.node = ExprNode::Const {
            slot: other,
            levels: n("vs"),
        };
        let head =
            if let Some(existing) = c.stores.expressions.rows.iter().find(|e| e.node == h.node) {
                existing.seq
            } else {
                h.seq = c.stores.expressions.rows.len() as u64;
                let id = h.seq;
                c.stores.expressions.rows.push(h);
                id
            };
        let mut args = args.clone();
        let outer_head = if replace_major {
            let (mk, _) = spine(&mut c, head, &ctor_args);
            args[4] = mk;
            for (key, id) in [("k", other), ("ctor_head", head), ("mk", mk), ("major", mk)] {
                set(&mut r, key, id);
            }
            n("head")
        } else {
            set(&mut r, "head", head);
            set(&mut r, "c", other);
            head
        };
        let (e, through) = spine(&mut c, outer_head, &args);
        for (key, id) in [("e", e), ("args", through), ("through", through)] {
            set(&mut r, key, id);
        }
        c.rules
            .push(rule("concat-nil", &[("a", through), ("b", 0)]));
        c.rules.push(r);
        let (air, member) = m.circuit.locate("red-quot-ind").unwrap();
        let vlean_circuit::Table::Group(group) = &m.circuit.tables()[air - 2] else {
            unreachable!()
        };
        let traces = m.traces(&c);
        let matrix = &traces[air].as_ref().unwrap().matrix;
        let failures: Vec<_> = matrix
            .values
            .chunks_exact(matrix.width)
            .flat_map(|values| group.failures(values))
            .collect();
        // These are the two slot.kind equations in red-quot-ind, in
        // standalone assertion order. The Address lookup also rejects Eq.
        assert_eq!(
            failures,
            [vlean_circuit::air::Label::Member {
                member: member.unwrap(),
                index: if replace_major { 41 } else { 32 },
            }]
        );
        assert!(m.unbalanced_buses(&traces).contains(&Bus::Address.index()));
        let err = vlean_refcheck::check(&c).unwrap_err().to_string();
        assert!(err.contains("wrong quotient head kind"), "{err}");
    }
    let mut c = cert.clone();
    let mut r = original.clone();
    let wrong_fun = args[2];
    let fx = app(&mut c, wrong_fun, n("x"));
    for (key, id) in [("function", wrong_fun), ("fx", fx), ("e_prime", fx)] {
        set(&mut r, key, id);
    }
    c.rules.push(rule("apps-nil", &[("f", fx), ("xs", 0)]));
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "missing structural premise Get",
        Expect::Bus(Bus::Get),
    );

    let mut c = cert.clone();
    c.imports
        .iter_mut()
        .find(|i| i.slot == n("c"))
        .unwrap()
        .bind_type = false;
    // The disabled binding cannot provide the eliminator's ranked type.
    rejected(
        &m,
        &c,
        "missing ranked premise",
        Expect::Bus(Bus::ConstType),
    );
}

#[test]
fn quotient_use_requires_an_admission_provider() {
    let m = Mutations::new();
    let mut c = emit(PACKAGE, EXPORTS);
    c.rules.retain(|r| r.rule != "adm-quot-lift");
    rejected(
        &m,
        &c,
        "missing ranked premise",
        Expect::Bus(Bus::ConstType),
    );
}

#[test]
fn quotient_lift_requires_its_sixth_argument() {
    let m = Mutations::new();
    let mut c = emit(PACKAGE, &["funext"]);
    let mut r = c
        .rules
        .iter()
        .find(|r| r.rule == "red-quot-lift")
        .unwrap()
        .clone();
    let n = |k| number(&r, k);
    let mut xs = entries(&c, n("prefix"));
    xs.pop(); // Delete the respectfulness proof. Keep the function at entry 3.
    let p = xs.iter().fold(0, |p, &x| snoc(&mut c, p, x));
    let tail = entries(&c, n("tail"));
    let h = n("head");
    xs.push(n("major"));
    let (_, through) = spine(&mut c, h, &xs);
    let mut a = through;
    let mut suffix = 0;
    c.rules
        .push(rule("concat-nil", &[("a", through), ("b", 0)]));
    for &x in &tail {
        let b = snoc(&mut c, suffix, x);
        let out = snoc(&mut c, a, x);
        c.rules.push(rule(
            "concat-snoc",
            &[
                ("a", through),
                ("p", suffix),
                ("x", x),
                ("b", b),
                ("q", a),
                ("out", out),
            ],
        ));
        (a, suffix) = (out, b);
    }
    xs.extend(tail);
    let (e, args) = spine(&mut c, h, &xs);
    for i in [0, 1, 3] {
        get(&mut c, p, i);
    }
    for (k, id) in [
        ("prefix", p),
        ("through", through),
        ("args", args),
        ("e", e),
    ] {
        set(&mut r, k, id);
    }
    c.rules.push(r);
    rejected(
        &m,
        &c,
        "wrong quotient major position",
        Expect::Air("group-quotient"),
    );
}

#[test]
fn quotient_imports_pin_the_core_and_the_slot() {
    let m = Mutations::new();
    let p = hash::quotient::package();
    for (source, names, index) in [
        (IND, &["quotIndMajor"][..], 0),
        (IND, &["quotIndMajor"][..], 1),
        (PACKAGE, &["funext"][..], 2),
        (IND, &["quotIndMajor"][..], 3),
    ] {
        // Add a genuine unused quotient import to an ordinary one-axiom
        // certificate. Its stub type is closed, and no expression mentions
        // the new slot. The import opening is the only consumer of its data.
        let donor = emit(source, names);
        let mut entry = donor
            .imports
            .iter()
            .find(|i| i.address == hash::to_u32s(&p.members[index].hashes.address))
            .unwrap()
            .clone();
        let mut slot = donor.slots.rows[entry.slot as usize].clone();
        let mut cert = emit(IND, &["wrongQuot"]);
        let id = cert.slots.rows.len();
        let pos = cert.imports.len();
        slot.seq = id as u64;
        slot.node.ty = cert.slots.rows[0].node.ty;
        entry.slot = slot.seq;
        entry.bind_type = false;
        cert.slots.rows.push(slot);
        cert.imports.push(entry);
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
        let other = &p.members[(index + 1) % 4];
        for which in ["address", "name", "type", "u", "axioms"] {
            let mut c = cert.clone();
            let slot = &mut c.slots.rows[id].node;
            let entry = &mut c.imports[pos];
            match which {
                "address" => entry.address = hash::to_u32s(&other.hashes.address),
                "name" => slot.name = hash::to_u32s(&other.name),
                "type" => {
                    entry
                        .info_fields
                        .insert("type".into(), Field::Digest(hash::to_u32s(&other.ty)));
                }
                "axioms" => {
                    slot.ax = 1;
                    entry.axioms = c.stores.axiom_sets[1].digest;
                }
                _ => {
                    slot.u += 1;
                    entry.info_fields.insert("u".into(), Field::Integer(slot.u));
                }
            }
            rejected(
                &m,
                &c,
                if matches!(which, "address" | "name") {
                    "reserved kernel name at another address"
                } else {
                    "quotient import template mismatch"
                },
                Expect::Air("group-quotient"),
            );
        }
    }
}

#[test]
fn quotient_parameters_require_certified_conversion() {
    let m = Mutations::new();
    let cert = emit(IND, &["quotIndMajor"]);
    let original = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-quot-ind")
        .unwrap();
    let n = |k| number(original, k);
    for position in 0..3 {
        let mut c = cert.clone();
        let mut r = original.clone();
        let mut args = entries(&c, n("ctor_args"));
        let mut head = n("ctor_head");
        if position < 2 {
            args[position] = args[2];
            set(
                &mut r,
                if position == 0 {
                    "ctor_alpha"
                } else {
                    "ctor_relation"
                },
                args[2],
            );
        } else {
            let vs = c
                .stores
                .level_arrays
                .rows
                .iter()
                .find(|a| a.node.len == 1 && a.seq != n("first"))
                .unwrap();
            let mut h = c.stores.expressions.rows[head as usize].clone();
            head = c.stores.expressions.rows.len() as u64;
            h.seq = head;
            h.node.node = ExprNode::Const {
                slot: n("k"),
                levels: vs.seq,
            };
            h.node.lpb = vs.node.lpb;
            c.stores.expressions.rows.push(h);
            set(&mut r, "vs", vs.seq);
            set(&mut r, "ctor_head", head);
        }
        let (mk, ctor_args) = spine(&mut c, head, &args);
        for i in 0..3 {
            get(&mut c, ctor_args, i);
        }
        let mut args = entries(&c, n("prefix"));
        args.push(mk);
        let (e, through) = spine(&mut c, n("head"), &args);
        for (key, id) in [
            ("e", e),
            ("args", through),
            ("through", through),
            ("mk", mk),
            ("major", mk),
            ("ctor_args", ctor_args),
        ] {
            set(&mut r, key, id);
        }
        set(&mut r, &format!("premise_{}_rank", 3 + position), 0);
        c.rules
            .push(rule("concat-nil", &[("a", through), ("b", 0)]));
        c.rules.push(r);
        rejected(
            &m,
            &c,
            "missing ranked premise",
            Expect::Bus(if position == 2 {
                Bus::LevelEqArray
            } else {
                Bus::DefEq
            }),
        );
    }
}

#[test]
fn quotient_lift_reduces_its_major_and_reapplies_the_tail_in_order() {
    // The emitter proves this theorem by reducing the saturated head inside
    // two applications. Certify the same step with the full kernel spine.
    let mut c = emit(IND, &["quotLiftTail"]);
    let mut row = c
        .rules
        .iter()
        .find(|r| r.rule == "red-quot-lift")
        .unwrap()
        .clone();
    assert_ne!(number(&row, "major"), number(&row, "mk"));
    assert!(row.fields.contains_key("premise_2_rank"));
    let vars = [1, 2].map(|i| {
        c.stores
            .expressions
            .rows
            .iter()
            .find(|r| matches!(r.node.node, ExprNode::Fvar { level, .. } if level == i))
            .unwrap()
            .seq
    });
    let through = number(&row, "through");
    let fx = number(&row, "fx");
    let mut args = entries(&c, through);
    args.extend(vars);
    let (e, all) = spine(&mut c, number(&row, "head"), &args);
    c.rules
        .push(rule("concat-nil", &[("a", through), ("b", 0)]));
    c.rules.push(rule("apps-nil", &[("f", fx), ("xs", 0)]));
    let (mut p, mut q, mut g) = (0, through, fx);
    for &x in &vars {
        let xs = snoc(&mut c, p, x);
        let full = snoc(&mut c, q, x);
        let out = app(&mut c, g, x);
        c.rules.push(rule(
            "concat-snoc",
            &[
                ("a", through),
                ("p", p),
                ("x", x),
                ("b", xs),
                ("q", q),
                ("out", full),
            ],
        ));
        c.rules.push(rule(
            "apps-snoc",
            &[
                ("f", fx),
                ("p", p),
                ("x", x),
                ("xs", xs),
                ("g", g),
                ("out", out),
            ],
        ));
        (p, q, g) = (xs, full, out);
    }
    assert_eq!(all, q);
    for (key, value) in [("e", e), ("args", all), ("tail", p), ("e_prime", g)] {
        set(&mut row, key, value);
    }
    c.rules.push(row.clone());
    vlean_refcheck::check(&c).unwrap();
    let m = Mutations::new();
    m.honest(&c);

    let first = app(&mut c, fx, vars[1]);
    let swapped = app(&mut c, first, vars[0]);
    set(&mut row, "e_prime", swapped);
    c.rules.push(row);
    rejected(
        &m,
        &c,
        "missing structural premise Apps",
        Expect::Bus(Bus::Apps),
    );
}

#[test]
fn quotient_admission_requires_empty_member_and_template_axiom_sets() {
    let m = Mutations::new();
    let mut base = emit(PACKAGE, &["Quot.lift"]);
    let row = base
        .rules
        .iter()
        .find(|r| r.rule == "adm-quot-lift")
        .unwrap();
    let slot = number(row, "c") as usize;
    let eq = number(row, "eq");
    let donor = emit(IND, &["wrongQuot"]);
    let ax = donor
        .stores
        .axiom_sets
        .iter()
        .find(|s| s.addresses.as_ref().is_some_and(|xs| xs.len() == 1))
        .unwrap()
        .clone();
    assert_eq!(ax.id, 1);
    assert_eq!(base.stores.axiom_sets.len(), 1);
    base.stores.axiom_sets.push(ax.clone());
    for change_type in [false, true] {
        let mut c = base.clone();
        if change_type {
            // Open the same imported Eq type, with a conservative nonempty
            // axiom set. Recompute all expression annotations bottom-up. The
            // template digest, member axiom set, and typing proof still agree.
            c.slots.rows[eq as usize].node.ax = ax.id;
            c.imports.iter_mut().find(|i| i.slot == eq).unwrap().axioms = ax.digest;
            let rows = &mut c.stores.expressions.rows;
            for i in 0..rows.len() {
                let ax = match rows[i].node.node {
                    ExprNode::Bvar { .. } | ExprNode::Sort { .. } => 0,
                    ExprNode::Const { slot, .. } => c.slots.rows[slot as usize].node.ax,
                    ExprNode::Fvar { ty, .. } => rows[ty as usize].node.ax,
                    ExprNode::App { function, argument } => rows[function as usize]
                        .node
                        .ax
                        .max(rows[argument as usize].node.ax),
                    ExprNode::Pi { domain, body } => rows[domain as usize]
                        .node
                        .ax
                        .max(rows[body as usize].node.ax),
                    _ => panic!("unexpected expression in the Quot.lift fixture"),
                };
                rows[i].node.ax = ax;
            }
            assert_eq!(rows[c.slots.rows[slot].node.ty as usize].node.ax, ax.id);
        } else {
            c.slots.rows[slot].node.ax = ax.id;
        }
        rejected(
            &m,
            &c,
            "quotient axiom set must be empty",
            Expect::Air("group-quotient"),
        );
    }
}

#[test]
fn quotient_lift_requires_its_two_universes() {
    let mut c = emit(IND, &["quotLiftTail"]);
    let mut r = c
        .rules
        .iter()
        .find(|r| r.rule == "red-quot-lift")
        .unwrap()
        .clone();
    let first = number(&r, "first");
    let mut head = c.stores.expressions.rows[number(&r, "head") as usize].clone();
    head.seq = c.stores.expressions.rows.len() as u64;
    head.node.node = ExprNode::Const {
        slot: number(&r, "c"),
        levels: first,
    };
    head.node.lpb = c.stores.level_arrays.rows[first as usize].node.lpb;
    let h = head.seq;
    c.stores.expressions.rows.push(head);
    let args = entries(&c, number(&r, "args"));
    let (e, array) = spine(&mut c, h, &args);
    assert_eq!(array, number(&r, "args"));
    set(&mut r, "head", h);
    set(&mut r, "e", e);
    c.rules.push(r);
    rejected(
        &Mutations::new(),
        &c,
        "quotient head universes do not match",
        Expect::Air("group-quotient"),
    );
}

#[test]
fn quotient_element_is_the_third_constructor_argument() {
    let m = Mutations::new();
    let cert = emit(IND, &["quotIndMajor", "quotLiftTail"]);
    for name in ["red-quot-lift", "red-quot-ind"] {
        let original = cert.rules.iter().find(|r| r.rule == name).unwrap();
        let args = entries(&cert, number(original, "ctor_args"));
        assert_eq!(number(original, "tail"), 0);
        for &wrong in &args[..2] {
            assert_ne!(wrong, args[2]);
            let mut c = cert.clone();
            let mut r = original.clone();
            let fx = app(&mut c, number(&r, "function"), wrong);
            for (key, value) in [("x", wrong), ("fx", fx), ("e_prime", fx)] {
                set(&mut r, key, value);
            }
            c.rules.push(rule("apps-nil", &[("f", fx), ("xs", 0)]));
            c.rules.push(r);
            let err = vlean_refcheck::check(&c).unwrap_err().to_string();
            assert!(err.contains("missing structural premise Get"), "{err}");
            let traces = m.traces(&c);
            assert!(m.failing_airs(&traces).is_empty());
            assert_eq!(m.unbalanced_buses(&traces), [Bus::Get.index()].into());
        }
    }
}
