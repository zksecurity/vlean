//! Conditional replay in DESIGN §8.14.1. Only the assumed Infer is synthetic.
//! The constructor type, addresses, universe substitution and imports come
//! from a kernel-checked use of Nonempty.intro. There is no declaration export.
use super::judgment_boundary::*;
use super::*;

const SEED: &str = include_str!("../../../../tests/lean/JudgmentBoundary.ndjson");

#[test]
fn indexed_prop_field_requires_the_exact_instantiation_result() {
    let (mut c, _) = emit(
        SEED,
        &["JudgmentIndex", "JudgmentIndex.intro", "JudgmentIndex.rec"],
    );
    check(&c).unwrap();
    assert_eq!(n(row_mut(&mut c, "adm-family"), "large"), 1);
    let field = n(row_mut(&mut c, "family-fields-prop"), "x");
    let f = c.stores.expressions.rows[field as usize].node.clone();
    let duplicate = add_expr(&mut c, f.node, f.lbr, f.fvb, f.lpb, f.ax);
    let inst = c
        .rules
        .iter_mut()
        .find(|r| r.rule == "inst-var" && n(r, "x") == field)
        .unwrap();
    set(inst, "x", duplicate);
    reject(&c, "missing structural premise Get");
}

fn unranked(name: &str, fields: &[(&str, u64)]) -> RuleInstance {
    let mut r = row(name, fields, 1);
    r.rank = None;
    r
}

fn nonempty_projection(conditional: bool) -> Certificate {
    use vlean_cert::{ExportEntry, ImportEntry, JudgmentKind, SlotRole};
    let (mut c, source) = emit(SEED, &["judgmentSeed"]);
    check(&c).unwrap();
    let find = |k| c.slots.rows.iter().find(|r| r.node.kind == k).unwrap().seq;
    let (ind, ctor) = (find(SlotKind::Inductive), find(SlotKind::Constructor));
    let checked_const = |slot| {
        c.rules
            .iter()
            .find(|r| r.rule == "check-const" && n(r, "c") == slot)
            .unwrap()
            .clone()
    };
    let (owner, constructor) = (checked_const(ind), checked_const(ctor));
    let (head, us, shifted, ty) = (
        n(&owner, "e"),
        n(&owner, "us"),
        n(&constructor, "T"),
        n(&constructor, "t"),
    );
    let pi = |id: u64| match c.stores.expressions.rows[id as usize].node.node {
        ExprNode::Pi { domain, body } => (domain, body),
        _ => panic!("expected constructor binder"),
    };
    let (domain, body) = pi(shifted);
    let (bound, application) = pi(body);
    let ExprNode::App {
        argument: outer, ..
    } = c.stores.expressions.rows[application as usize].node.node
    else {
        panic!()
    };
    let (sort_u, prop) = pi(c.slots.rows[ind as usize].node.ty);
    let ExprNode::Sort { level: u } = c.stores.expressions.rows[sort_u as usize].node.node else {
        panic!()
    };
    let ExprNode::Sort { level: zero } = c.stores.expressions.rows[prop as usize].node.node else {
        panic!()
    };
    let base = c.imports.iter().find(|i| i.slot == ind).unwrap().address;
    let block = &source.blocks[source
        .decls
        .iter()
        .find(|d| source.name_string(d.name) == "Nonempty")
        .unwrap()
        .block
        .unwrap() as usize];
    let root = hash::inductive::bind_block(block.address, block.interfaces);
    c.exports.clear();
    c.slots.rows.retain(|r| r.node.role == SlotRole::Imported);
    c.rules.retain(|r| r.rank.is_none());
    let family = add_expr(
        &mut c,
        ExprNode::App {
            function: head,
            argument: sort_u,
        },
        0,
        0,
        1,
        0,
    );
    let cursor = add_expr(
        &mut c,
        ExprNode::Pi {
            domain: sort_u,
            body: family,
        },
        0,
        0,
        1,
        0,
    );
    let x = add_expr(
        &mut c,
        ExprNode::Fvar {
            level: 0,
            ty: family,
        },
        0,
        1,
        1,
        0,
    );
    let projection = add_expr(
        &mut c,
        ExprNode::Proj {
            structure: ind,
            index: 0,
            target: x,
        },
        0,
        1,
        1,
        0,
    );
    let args = c.stores.expression_arrays.rows.len() as u64;
    c.stores.expression_arrays.rows.push(Row {
        seq: args,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc {
                prefix: 0,
                entry: sort_u,
            },
            len: 1,
            lbr: 0,
            fvb: 0,
        },
    });
    let mut parent = unranked(
        "ctor-parent",
        &[("k", ctor), ("c", ind), ("i", 0), ("j", 0)],
    );
    parent
        .fields
        .insert("root".into(), Field::Digest(hash::to_u32s(&root)));
    c.rules.extend([
        parent,
        unranked(
            "get-last",
            &[("a", args), ("p", 0), ("i", 0), ("e", sort_u)],
        ),
        unranked(
            "inst-var",
            &[("e", bound), ("k", 0), ("s", args), ("i", 0), ("x", sort_u)],
        ),
        unranked(
            "inst-var",
            &[("e", outer), ("k", 1), ("s", args), ("i", 1), ("x", sort_u)],
        ),
        unranked("inst-skip", &[("e", head), ("k", 1), ("s", args)]),
        unranked(
            "inst-app",
            &[
                ("e", application),
                ("f", head),
                ("a", outer),
                ("f_prime", head),
                ("a_prime", sort_u),
                ("e_prime", family),
                ("k", 1),
                ("s", args),
            ],
        ),
        unranked(
            "inst-pi",
            &[
                ("e", body),
                ("A", bound),
                ("b", application),
                ("A_prime", sort_u),
                ("b_prime", family),
                ("e_prime", cursor),
                ("k", 0),
                ("s", args),
            ],
        ),
        unranked("spine-head", &[("e", head), ("as", 0)]),
        unranked(
            "spine-app",
            &[
                ("e", family),
                ("f", head),
                ("a", sort_u),
                ("h", head),
                ("as", 0),
                ("as_prime", args),
            ],
        ),
        unranked("concat-nil", &[("a", args), ("b", 0)]),
        row("check-fvar", &[("e", x), ("A", family), ("d", 0)], 1),
    ]);

    let proof = u64::from(!conditional);
    c.rules.extend([
        row(
            "proj-cursor-nil",
            &[
                ("c", ind),
                ("x", x),
                ("np", 1),
                ("prop", proof),
                ("t", shifted),
                ("args", 0),
                ("cursor", shifted),
            ],
            1,
        ),
        row(
            "proj-cursor-param",
            &[
                ("c", ind),
                ("x", x),
                ("np", 1),
                ("prop", proof),
                ("t", shifted),
                ("p", 0),
                ("args", args),
                ("one", args),
                ("arg", sort_u),
                ("init", shifted),
                ("cursor", cursor),
                ("A", domain),
                ("body", body),
                ("premise_0_rank", 1),
            ],
            2,
        ),
    ]);
    let (sort, level, rank) = if conditional {
        let su = hash::expr_sort(&hash::level_param(0).unwrap());
        let levels = hash::level_list(&[hash::level_succ(&hash::level_zero())]).unwrap();
        let f = hash::expr_app(&hash::expr_const(&hash::from_u32s(base), &levels), &su);
        let opening = fact(JudgmentKind::Infer, family, sort_u);
        let ai = hash::judgment(opening.kind as u64, 0, 0, &f, &su).unwrap();
        mixed(&mut c).imports.push(ImportEntry::Judgment {
            opening,
            core: hash::to_u32s(&hash::core(
                &ai.address,
                &ai.info,
                &hash::axiom_set(&[]).unwrap(),
            )),
        });
        (sort_u, u, 0)
    } else {
        let mut infer = owner.clone();
        infer.rule = "infer-const".into();
        c.rules.push(infer);
        c.rules
            .push(unranked("inst-skip", &[("e", prop), ("s", args), ("k", 0)]));
        c.rules.push(row(
            "infer-app",
            &[
                ("e", family),
                ("f", head),
                ("a", sort_u),
                ("F", n(&owner, "T")),
                ("P", n(&owner, "T")),
                ("A", domain),
                ("B", prop),
                ("R", prop),
                ("args", args),
                ("nil", 0),
                ("premise_0_rank", 1),
            ],
            2,
        ));
        (prop, zero, 2)
    };
    let mut result = row(
        if conditional {
            "proj-result-data"
        } else {
            "proj-result-proof"
        },
        &[
            ("c", ind),
            ("x", x),
            ("family", family),
            ("S", sort),
            ("sort", sort),
            ("l", level),
            ("t", shifted),
            ("args", args),
            ("np", 1),
            ("cursor", cursor),
            ("T", sort_u),
            ("premise_0_rank", rank),
            ("premise_2_rank", 2),
        ],
        3,
    );
    if !conditional {
        let succ = c.stores.levels.rows.len() as u64;
        c.stores.levels.rows.push(Row {
            seq: succ,
            tag: 0,
            node: Level {
                node: LevelNode::Succ { level: u },
                lpb: 1,
            },
        });
        let higher = add_expr(&mut c, ExprNode::Sort { level: succ }, 0, 0, 1, 0);
        c.rules.push(row(
            "infer-sort",
            &[("e", sort_u), ("T", higher), ("l", u), ("succ_l", succ)],
            1,
        ));
        for (key, v) in [
            ("S_field", higher),
            ("sort_field", higher),
            ("l_field", succ),
            ("premise_3_rank", 1),
        ] {
            result.fields.insert(key.into(), Field::Integer(v));
        }
    }
    c.rules.push(result);
    c.rules.push(row(
        "check-proj",
        &[
            ("c", ind),
            ("k", ctor),
            ("e", projection),
            ("x", x),
            ("S", family),
            ("family", family),
            ("head", head),
            ("us", us),
            ("u", 1),
            ("rec", 0),
            ("nf", 1),
            ("i", 0),
            ("params", args),
            ("indices", 0),
            ("type_args", args),
            ("fields", 0),
            ("args", args),
            ("ctor_ty", ty),
            ("shifted", shifted),
            ("T", sort_u),
            ("premise_0_rank", 1),
            ("premise_2_rank", 0),
            ("premise_3_rank", 0),
            ("premise_4_rank", 0),
            ("premise_5_rank", 3),
            ("premise_6_rank", 0),
            ("premise_7_rank", 0),
        ],
        4,
    ));
    mixed(&mut c).exports.push(ExportEntry::Judgment {
        opening: fact(JudgmentKind::Check, projection, sort_u),
        provider_rank: 4,
    });
    c
}

#[test]
fn nonempty_conditional_and_honest_proof_mode() {
    let mut conditional = nonempty_projection(true);
    // The assumed family sort cannot supply the declared-former or opened-field guard.
    reject(&conditional, "ProjectionGuard");
    // Genuine interfaces give Prop. No derivation from E supplies the assumed
    // Infer(F(u),Sort u); omission of that leaf leaves its consumer unproved.
    mixed(&mut conditional).imports.pop();
    reject(&conditional, "missing ranked premise 0 Infer");
    reject(
        &nonempty_projection(false),
        "projection sort does not match the proposition flag",
    );
}
