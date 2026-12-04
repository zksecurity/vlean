//! Exercise the privacy lookups with completed public and nested private families.
use super::*;
use vlean_cert::{ArrayNode, Expression, ExpressionArray};

fn families() -> Certificate {
    let mut export = export::Export::new(INDUCTIVES);
    let public = Block {
        universes: &[],
        params: 0,
        types: vec![
            ("I", "Type", vec![("I.mk", "J → I")]),
            ("J", "Type", vec![("J.z", "J"), ("J.s", "I → J")]),
        ],
        nested: 0,
    };
    export.block(&public, &[], |_, _| ()).unwrap();
    let mut names = export::last_block_members(&export.text());
    let nested = Block {
        universes: &[],
        params: 0,
        types: vec![(
            "Tree",
            "Type",
            vec![("Tree.node", "List.{0} Tree → Prod.{0,0} Nat Tree → Tree")],
        )],
        nested: 2,
    };
    export.block(&nested, &[], |_, _| ()).unwrap();
    let text = export.text();
    names.extend(export::last_block_members(&text));
    names.push("ProofPackage.witness".into());
    export::certify_default(&text, &names).unwrap()
}

fn member(cert: &Certificate, private: bool, constructors: u64) -> &RuleInstance {
    cert.rules
        .iter()
        .find(|row| {
            row.rule == "adm-family"
                && cert.slots.rows[number(row, "c") as usize]
                    .node
                    .role
                    .is_private()
                    == private
                && cert.stores.expression_arrays.rows[number(row, "ctors") as usize]
                    .node
                    .len
                    == constructors
        })
        .unwrap()
}

fn push<T>(rows: &mut Vec<Row<T>>, node: T) -> u64 {
    let seq = rows.len() as u64;
    rows.push(Row { seq, tag: 0, node });
    seq
}

fn ranked(cert: &mut Certificate, rule: &str, fields: &[(&str, u64)]) -> u64 {
    let rank = cert.rules.iter().filter_map(|row| row.rank).max().unwrap() + 1;
    row(cert, rule, fields, Some(rank));
    rank
}

fn row(cert: &mut Certificate, rule: &str, fields: &[(&str, u64)], rank: Option<u64>) {
    insert(cert, instance(rule, fields, rank));
}

fn instance(rule: &str, fields: &[(&str, u64)], rank: Option<u64>) -> RuleInstance {
    RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank,
    }
}

fn insert(cert: &mut Certificate, new: RuleInstance) {
    if new.rank.is_some()
        || !cert
            .rules
            .iter()
            .any(|r| r.rule == new.rule && r.fields == new.fields)
    {
        cert.rules.push(new);
    }
}

fn cons(term: &Expression) -> (u64, u64) {
    let ExprNode::Const { slot, levels } = term.node else {
        panic!("expected constant")
    };
    (slot, levels)
}

fn app_spine(cert: &mut Certificate, head: u64, array: u64, major: u64, nil: u64) -> (u64, u64) {
    let mut prefixes = Vec::new();
    let mut cursor = array;
    while let ArrayNode::Snoc { prefix, entry } = cert.stores.expression_arrays.rows
        [cursor as usize]
        .node
        .node
    {
        prefixes.push((cursor, entry));
        cursor = prefix;
    }
    assert_eq!(cursor, nil);
    let major_node = &cert.stores.expressions.rows[major as usize].node;
    let prefix_node = &cert.stores.expression_arrays.rows[array as usize].node;
    let extended = ExpressionArray {
        node: ArrayNode::Snoc {
            prefix: array,
            entry: major,
        },
        len: prefix_node.len + 1,
        lbr: prefix_node.lbr.max(major_node.lbr),
        fvb: prefix_node.fvb.max(major_node.fvb),
    };
    let through = push(&mut cert.stores.expression_arrays.rows, extended);
    row(cert, "spine-head", &[("e", head), ("as", nil)], None);
    let (mut f, mut args) = (head, nil);
    for (next, a) in prefixes.into_iter().rev().chain([(through, major)]) {
        let fun = &cert.stores.expressions.rows[f as usize].node;
        let arg = &cert.stores.expressions.rows[a as usize].node;
        assert_eq!(fun.ax, arg.ax);
        let node = Expression {
            node: ExprNode::App {
                function: f,
                argument: a,
            },
            lbr: fun.lbr.max(arg.lbr),
            fvb: fun.fvb.max(arg.fvb),
            lpb: fun.lpb.max(arg.lpb),
            ax: fun.ax,
        };
        let e = push(&mut cert.stores.expressions.rows, node);
        row(
            cert,
            "spine-app",
            &[
                ("e", e),
                ("f", f),
                ("a", a),
                ("h", head),
                ("as", args),
                ("as_prime", next),
            ],
            None,
        );
        (f, args) = (e, next);
    }
    (f, args)
}

// The guard reads RecData and the major's family data separately. Swap one at a time so an
// unrelated private lookup cannot account for the rejection.
fn stuck_fact(
    base: &Certificate,
    rec: &RuleInstance,
    family: &RuleInstance,
    form: &str,
) -> Certificate {
    let mut cert = base.clone();
    let nil = cert
        .stores
        .expression_arrays
        .rows
        .iter()
        .find(|r| r.node.len == 0)
        .unwrap()
        .seq;
    let head = number(rec, "rec_const");
    let (r, us) = cons(&cert.stores.expressions.rows[head as usize].node);
    let prefix = number(rec, "prefix");
    assert_eq!(number(rec, "indices"), nil);
    let major = if form == "stuck-rec-opaque" {
        let theorem = cert
            .slots
            .rows
            .iter()
            .find(|r| r.node.kind == SlotKind::Theorem)
            .unwrap();
        // This form requires a theorem head for the major, with no inference premise.
        let levels = cert
            .stores
            .level_arrays
            .rows
            .iter()
            .find(|r| r.node.len == 0)
            .unwrap()
            .seq;
        assert_eq!(theorem.node.u, 0);
        push(
            &mut cert.stores.expressions.rows,
            Expression {
                node: ExprNode::Const {
                    slot: theorem.seq,
                    levels,
                },
                lbr: 0,
                fvb: 0,
                lpb: 0,
                ax: theorem.node.ax,
            },
        )
    } else {
        number(family, "major")
    };
    let (w, args) = app_spine(&mut cert, head, prefix, major, nil);
    for a in [prefix, args] {
        row(&mut cert, "concat-nil", &[("a", a), ("b", nil)], None);
    }
    row(&mut cert, "spine-head", &[("e", major), ("as", nil)], None);
    let mut fields = vec![
        ("w", w),
        ("head", head),
        ("args", args),
        ("r", r),
        ("us", us),
        ("prefix", prefix),
        ("indices", nil),
        ("before_major", prefix),
        ("through_major", args),
        ("tail", nil),
        ("major", major),
        ("m", major),
        ("premise_0_rank", rec.rank.unwrap()),
    ];
    if form == "stuck-rec-opaque" {
        fields.extend([
            ("k", 0),
            ("thm", 1),
            ("m_stuck", 0),
            ("m_head", major),
            ("m_args", nil),
            ("np", 0),
        ]);
    } else {
        let stuck = ranked(
            &mut cert,
            "stuck-fvar",
            &[("w", major), ("head", major), ("args", nil)],
        );
        let ty = number(family, "major_type");
        let ExprNode::Fvar { level, ty: carried } =
            cert.stores.expressions.rows[major as usize].node.node
        else {
            panic!("expected a free major premise");
        };
        assert_eq!(ty, carried);
        let infer = ranked(
            &mut cert,
            "infer-fvar",
            &[("e", major), ("A", ty), ("d", level)],
        );
        let (ind, ls) = cons(&cert.stores.expressions.rows[ty as usize].node);
        assert_eq!(ind, number(family, "c"));
        row(&mut cert, "spine-head", &[("e", ty), ("as", nil)], None);
        let nc = cert.stores.expression_arrays.rows[number(family, "ctors") as usize]
            .node
            .len;
        fields.extend([
            ("premise_2_rank", stuck),
            ("premise_3_rank", infer),
            ("major_type", ty),
            ("family", ty),
            ("family_head", ty),
            ("family_args", nil),
            ("I", ind),
            ("ls", ls),
            ("np", 0),
            ("ni", 0),
            ("nc", nc),
            ("recursive", 1),
            ("premise_5_rank", family.rank.unwrap()),
        ]);
        if form == "stuck-rec-one" {
            let ctor = base
                .rules
                .iter()
                .find(|r| r.rule == "family-ctor" && number(r, "c") == ind)
                .unwrap();
            let k = number(ctor, "k");
            let block = number(family, "block");
            let seal = base
                .rules
                .iter()
                .find(|r| r.rule == "adm-family-block" && number(r, "block") == block)
                .unwrap()
                .rank
                .unwrap();
            let packed = vlean_prove::kernel::normalize::certificate(base.clone()).unwrap();
            let hashes = vlean_prove::kernel::hash_witness::Hashes::build(&packed).unwrap();
            let root = hashes.families[&(block, seal)].root;
            let root = hashes
                .interfaces
                .get(&seal)
                .and_then(|group| group.opened_commitment())
                .map_or(root, |commitment| {
                    hash::inductive::bind_block(root, commitment)
                });
            let mut parent = instance(
                "ctor-parent",
                &[("c", ind), ("k", k), ("i", number(family, "i")), ("j", 0)],
                None,
            );
            parent
                .fields
                .insert("root".into(), Field::Digest(hash::to_u32s(&root)));
            insert(&mut cert, parent);
            fields.extend([
                ("k", k),
                (
                    "nf",
                    cert.stores.expression_arrays.rows[number(ctor, "fields") as usize]
                        .node
                        .len,
                ),
                ("structure", 0),
                ("S", ty),
                ("sort_l", ty),
                ("l", 0),
                ("premise_6_rank", ctor.rank.unwrap()),
            ]);
        }
    }
    ranked(&mut cert, form, &fields);
    cert
}

fn rejects_private(m: &Mutations, cert: &Certificate, slots: &[u64], diagnostic: &str) {
    let (traces, missing) = vlean_prove::kernel::witness::build(&m.circuit, cert, &m.vk).unwrap();
    assert!(
        m.failing_airs(&traces).is_empty(),
        "{:?}",
        m.failing_airs(&traces)
    );
    assert_eq!(
        m.unbalanced_buses(&traces),
        [Bus::SlotPrivate.index()].into()
    );
    let expected: std::collections::BTreeSet<_> = slots.iter().copied().collect();
    let found: std::collections::BTreeSet<_> = missing
        .keys()
        .map(|(bus, msg)| {
            use p3_field::PrimeField32;
            assert_eq!(*bus, Bus::SlotPrivate.index());
            assert_eq!(msg.len(), 2);
            assert_eq!(msg[1], F::ZERO);
            u64::from(msg[0].as_canonical_u32())
        })
        .collect();
    assert_eq!(expected, found);
    let error = vlean_refcheck::check(cert).unwrap_err().to_string();
    assert!(error.contains(diagnostic), "{error}");
}

#[test]
fn opaque_major_guard_rejects_private_recursors() {
    let m = Mutations::new();
    let cert = families();
    let public = member(&cert, false, 2);
    let private = member(&cert, true, 2);
    verdict(&m, &stuck_fact(&cert, public, public, "stuck-rec-opaque")).unwrap();
    rejects_private(
        &m,
        &stuck_fact(&cert, private, public, "stuck-rec-opaque"),
        &[number(private, "r")],
        "expected a public recursor head",
    );
}

#[test]
fn stuck_recursor_guard_rejects_private_recursors() {
    let m = Mutations::new();
    let cert = families();
    let public = member(&cert, false, 2);
    let private = member(&cert, true, 2);
    verdict(&m, &stuck_fact(&cert, public, public, "stuck-rec")).unwrap();
    rejects_private(
        &m,
        &stuck_fact(&cert, private, public, "stuck-rec"),
        &[number(private, "r")],
        "stuck recursor head must be a public recursor",
    );
}

#[test]
fn stuck_recursor_guard_rejects_private_major_families() {
    let m = Mutations::new();
    let cert = families();
    let public = member(&cert, false, 2);
    let private = member(&cert, true, 2);
    verdict(&m, &stuck_fact(&cert, public, public, "stuck-rec")).unwrap();
    rejects_private(
        &m,
        &stuck_fact(&cert, public, private, "stuck-rec"),
        &[number(private, "c")],
        "stuck recursor needs a public inductive",
    );
}

#[test]
fn one_constructor_guard_requires_public_family_and_constructor() {
    let m = Mutations::new();
    let cert = families();
    let public = member(&cert, false, 1);
    let private = member(&cert, true, 1);
    verdict(&m, &stuck_fact(&cert, public, public, "stuck-rec-one")).unwrap();
    let forged = stuck_fact(&cert, public, private, "stuck-rec-one");
    let ctor = number(forged.rules.last().unwrap(), "k");
    // CtorOf requires matching visibility, so both the family and its constructor are private.
    // Check both messages even though replay stops at the family check first.
    rejects_private(
        &m,
        &forged,
        &[number(private, "c"), ctor],
        "stuck recursor needs a public inductive",
    );
}
