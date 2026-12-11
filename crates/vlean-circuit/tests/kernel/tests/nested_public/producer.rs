//! Rows emitted from real certificates (`vlean_trace::nested_public::emit`), checked here: for
//! nested blocks of `tests/lean/NestedAdmission.lean` the producer's certificate is emitted through
//! [`Driven`] into [`Rows`] over a certificate that imports the block's constants, the facts of
//! families that do not emit yet are stated by hand, and the rows replay in `vlean-refcheck` and
//! pass the AIR debugger.
use std::collections::{BTreeSet, HashMap};

use vlean_circuit::rule::nested_public::contract::DECLS;
use vlean_trace::env::{ConstKind, Declaration};
use vlean_trace::nested_public::emit::{self, Id, Sink};
use vlean_trace::nested_public::{produce, Produced};

use super::*;

const NESTED_ADMISSION: &str = include_str!("../../../../../../tests/lean/NestedAdmission.ndjson");

/// The emission interface over the harness's rows: nodes are interned by [`Rows`], constants are
/// the slots of the imported certificate.
pub(crate) struct Driven<'r> {
    pub(crate) rows: &'r mut Rows,
    pub(crate) slots: HashMap<u64, Id>,
}

impl Sink for Driven<'_> {
    fn level(&mut self, node: LevelNode) -> Id {
        match node {
            LevelNode::Zero => self.rows.zero(),
            LevelNode::Param { index } => self.rows.param(index),
            LevelNode::Succ { level } => self.rows.succ(level),
            LevelNode::Max { left, right } => self.rows.max(left, right),
            LevelNode::Imax { left, right } => self.rows.imax(left, right),
        }
    }

    fn expr(&mut self, node: ExprNode) -> Id {
        self.rows.node(node)
    }

    fn expr_array(&mut self, entries: &[Id]) -> Id {
        self.rows.exprs(entries)
    }

    fn level_array(&mut self, entries: &[Id]) -> Id {
        self.rows.levels(entries)
    }

    fn slot(&mut self, name: u64) -> Id {
        self.slots[&name]
    }

    fn row(&mut self, rule: &str, fields: &[(&str, u64)], rank: Option<u64>) {
        match rank {
            Some(rank) => self.rows.ranked(rule, rank, fields),
            None => self.rows.row(rule, fields),
        };
    }
}

/// The producer's certificate of the nested block named `block` in the export `source`, and the
/// rows of a certificate that imports every constant its views resolve, with their slots.
pub(crate) fn certified(source: &str, block: &str) -> (Produced, Rows, HashMap<u64, Id>) {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (mut env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let mut produced = None;
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                let nested = types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                );
                if nested && env.name_string(types[0].name) == block {
                    produced = Some(produce(&env, &types, &ctors, &recs).unwrap());
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    let x = produced.unwrap_or_else(|| panic!("no nested block {block}"));
    let names: Vec<_> = emit::constants(&x).into_iter().map(|n| n as _).collect();
    let (cert, slots) = vlean_trace::certificate::import_only(&env, &boundary, &names).unwrap();
    let slots = slots
        .into_iter()
        .map(|(n, id)| (u64::from(n), id))
        .collect();
    (x, Rows::from_certificate(cert), slots)
}

/// Emit the rows of `families` for `block` into `rows`, state the facts of the families that do
/// not emit yet by hand, and return their buses.
pub(crate) fn emitted(
    x: &Produced,
    rows: &mut Rows,
    slots: HashMap<u64, Id>,
    families: &[&str],
) -> BTreeSet<&'static str> {
    // The block is the next admission after the imports.
    let mut driven = Driven {
        rows: &mut *rows,
        slots,
    };
    let assumed = emit::emit(&mut driven, x, 1, 1, families).unwrap();
    let mut buses = BTreeSet::new();
    for (bus, values) in assumed {
        let decl = DECLS.iter().find(|d| d.name == bus).unwrap();
        rows.assume(decl.bus, &values);
        buses.insert(bus);
    }
    buses
}

/// The repository counterparts of the Lean nested examples.
const BLOCKS: [&str; 6] = [
    "Rose",
    "ArrayRose",
    "Layers",
    "RankedRose",
    "LeftNested",
    "ReflexiveRose",
];

/// The other nested blocks of `NestedAdmission` (`NestedAxiom` is left out: the harness does not
/// merge axiom sets; `LetRose` and `SpecialRose` too, until `np-compare-scalar-head` has the arm
/// `false || b` of its `nonProofHead` disjunction, which their derivations take: contract issue
/// `infer-compare | NpNonProof / np-compare-scalar-head`).
const MORE_BLOCKS: [&str; 11] = [
    "NestedProp",
    "TwoParameters",
    "LevelZero",
    "LevelSame",
    "LevelUnit",
    "LevelAbsorb",
    "LevelOffset",
    "LevelZeroMax",
    "LevelZeroRight",
    "SiteRose",
    "Repeated",
];

/// The nested blocks of the repository's other inputs.
const OTHER_INPUTS: [(&str, &str); 9] = [
    (
        include_str!("../../../../../../tests/lean/NestedConstructorNames.ndjson"),
        "T",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedShadowCapture.ndjson"),
        "CapT",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedShadowCapture.ndjson"),
        "CapT2",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedSharedFamily.ndjson"),
        "ShT1",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedSharedFamily.ndjson"),
        "ShT2",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "TwinA",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "TwinB",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "Outer",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "UsesRose",
    ),
];

/// The facts of the families that do not emit yet, stated by hand: `level` (`ClEq`, `NpLSubst`,
/// `NpLSubstA`), `occur` (`NpLpIn`), `view` (`NpViewAny`, `NpStage`) and `header` (`NpHdr`).
const STATED: [&str; 7] = [
    "ClEq",
    "NpHdr",
    "NpLSubst",
    "NpLSubstA",
    "NpLpIn",
    "NpStage",
    "NpViewAny",
];

/// The rules the repository's nested blocks reach. The others need derivations no input has
/// (`compare`/`infer`: `∀` telescopes, stream comparisons, wrappers, aliases, definition paths, β,
/// literals; `shift`: `instantiateList`, which only `∀` telescopes read, and `.bvar` above the
/// cutoff).
const REACHED: [&str; 43] = [
    "np-compare-at",
    "np-compare-cmp-scalar",
    "np-compare-ls-pi",
    "np-compare-ls-refl",
    "np-compare-ls-sort",
    "np-compare-scalar-levels",
    "np-infer-app",
    "np-infer-const",
    "np-infer-fvar",
    "np-infer-hn",
    "np-infer-hr-refl",
    "np-infer-inert-family",
    "np-infer-inert-fvar",
    "np-infer-inert-pi",
    "np-infer-inert-sort",
    "np-infer-lam",
    "np-infer-norm-hn",
    "np-infer-pi",
    "np-infer-sort",
    "np-infer-spine-cons",
    "np-infer-spine-nil",
    "np-shift-abs1-app",
    "np-shift-abs1-bvar",
    "np-shift-abs1-const",
    "np-shift-abs1-hit",
    "np-shift-abs1-keep",
    "np-shift-abs1-lam",
    "np-shift-abs1-pi",
    "np-shift-abs1-sort",
    "np-shift-inst1-app",
    "np-shift-inst1-below",
    "np-shift-inst1-const",
    "np-shift-inst1-eq",
    "np-shift-inst1-fvar",
    "np-shift-inst1-lam",
    "np-shift-inst1-pi",
    "np-shift-inst1-sort",
    "np-shift-linst-app",
    "np-shift-linst-bvar",
    "np-shift-linst-const",
    "np-shift-linst-lam",
    "np-shift-linst-pi",
    "np-shift-linst-sort",
];

/// The `compare` and `infer` rows of every nested block of the repository's inputs (but
/// `NestedAxiom` and `Lean.Syntax`) replay in `vlean-refcheck` and pass the AIR debugger, with the
/// facts of the families that do not emit yet stated by hand.
#[test]
fn compare_and_infer_rows_of_the_nested_examples_are_accepted() {
    let m = Mutations::new();
    let blocks = BLOCKS
        .into_iter()
        .chain(MORE_BLOCKS)
        .map(|b| (NESTED_ADMISSION, b))
        .chain(OTHER_INPUTS);
    let (mut reached, mut stated) = (BTreeSet::new(), BTreeSet::new());
    for (source, block) in blocks {
        let (x, mut rows, slots) = certified(source, block);
        let before = rows.certificate().rules.len();
        stated.extend(emitted(
            &x,
            &mut rows,
            slots,
            &["shift", "apps", "tele", "infer", "compare"],
        ));
        reached.extend(
            rows.certificate().rules[before..]
                .iter()
                .filter(|r| r.rule.starts_with("np-"))
                .map(|r| r.rule.clone()),
        );
        rows.accept(&m);
    }
    assert_eq!(stated, BTreeSet::from(STATED));
    assert_eq!(reached, REACHED.map(String::from).into());
}

/// Emit what `drive` emits over the certificate of `block`, state the facts of the families that
/// do not emit yet by hand, require the rows to be accepted, and return the nested public rules
/// they use.
fn driven(block: &str, drive: impl FnOnce(&mut emit::Cx)) -> BTreeSet<String> {
    let m = Mutations::new();
    let (x, mut rows, slots) = certified(NESTED_ADMISSION, block);
    let before = rows.certificate().rules.len();
    let mut sink = Driven {
        rows: &mut rows,
        slots,
    };
    let assumed = {
        let mut cx = emit::Cx::new(&mut sink, &x, 1, 1);
        drive(&mut cx);
        cx.assumed().to_vec()
    };
    for (bus, values) in assumed {
        let decl = DECLS.iter().find(|d| d.name == bus).unwrap();
        assert!(
            ["NpLSubst", "NpLSubstA", "NpLvNeqA"].contains(&bus),
            "{bus} stated"
        );
        rows.assume(decl.bus, &values);
    }
    rows.accept(&m);
    rows.certificate().rules[before..]
        .iter()
        .filter(|r| r.rule.starts_with("np-"))
        .map(|r| r.rule.clone())
        .collect()
}

/// The `shift`, `tele` and `apps` functions, called directly over `Rose`'s certificate on small
/// terms that reach every case of their functions (most of them have no caller among the emitting
/// families yet): the rows replay and pass the AIR debugger, and every rule of the three families
/// is used.
#[test]
fn shift_tele_and_apps_rows_of_every_case_are_accepted() {
    use vlean_conleche::expr::{
        app, bvar, cnst, fvar, lam, let_e, pi, proj, sort, sort0, Expr, Literal, NatLit,
    };
    use vlean_conleche::level::Level;
    use vlean_trace::nested_public::emit::{apps, shift, tele};

    let reached = driven("Rose", |cx| {
        let rose = cx.p().original.members[0].former.index;
        let other = emit::constants(cx.x)
            .into_iter()
            .find(|c| *c != rose)
            .unwrap();
        let a2 = cx.a2().to_vec();
        let u = Level::Param(a2[a2.len() - 1]);
        let one = Level::Succ(Box::new(Level::Zero));
        let lit = Expr::Lit(Literal::NatVal(NatLit::from_u128(5)));
        let str_ = Expr::Lit(Literal::StrVal("s".into()));
        let fv = |i| fvar(i, sort0());
        // Every kind, with bound variables below, at and above the cutoffs.
        let t = lam(
            sort(u.clone()),
            pi(
                bvar(0),
                let_e(
                    bvar(1),
                    app(fv(0), bvar(5)),
                    app(
                        app(cnst(rose, vec![one.clone()]), lit.clone()),
                        proj(rose, 0, app(bvar(3), str_.clone())),
                    ),
                ),
            ),
        );
        let t1 = app(app(fv(1), fv(2)), app(fv(0), fv(6)));
        for d in [0, 1, 4] {
            shift::inst1(cx, &t, &fv(7), d);
        }
        shift::inst_l(cx, &t, &[bvar(0), fv(4)], 0);
        shift::inst_l(cx, &t, &[fv(3), bvar(1), fv(4), lam(sort0(), bvar(1))], 1);
        shift::lift(cx, &t, 2, 1);
        shift::inst_lift(cx, &t, &[bvar(0), fv(4)], 0);
        shift::drop(cx, &t, 2);
        shift::abs1(cx, &t1, 1, 0);
        shift::abs_pre(cx, 3, 0, &t1);
        // Raw over `a2` itself: the parameter at position `j` is `a2[j]`.
        let us: Vec<Level> = a2.iter().map(|_| one.clone()).collect();
        let raw = lam(
            sort0(),
            pi(
                fvar(0, sort(u.clone())),
                let_e(
                    bvar(0),
                    lit.clone(),
                    app(
                        cnst(rose, vec![u.clone(), Level::Zero]),
                        proj(rose, 0, app(bvar(0), lit.clone())),
                    ),
                ),
            ),
        );
        shift::linst(cx, &a2, &raw, &us);
        let xs = [t.clone(), fv(1), bvar(0), fvar(2, sort(one.clone()))];
        let doms = [sort0(), fv(0), app(fv(1), fv(0))];
        for op in [
            shift::Op::Inst1 { v: &fv(7), d: 1 },
            shift::Op::Lift { n: 2, c: 1 },
            shift::Op::LiftJ { n: 2 },
            shift::Op::Drop { n: 1 },
            shift::Op::DropLift { n: 1, m: 2, c: 0 },
            shift::Op::AbsPre { n: 2, c: 0 },
            shift::Op::RepF { f: &doms },
            shift::Op::FvType,
            shift::Op::InstLift { vs: &doms, d: 0 },
            shift::Op::Erase,
        ] {
            shift::map(cx, op, &xs);
        }
        shift::map(
            cx,
            shift::Op::LInst { ps: &a2, us: &us },
            std::slice::from_ref(&raw),
        );
        shift::close(cx, false, &doms, 0, &t1);
        shift::close(cx, true, &doms, 1, &t1);

        let ids: Vec<_> = xs.iter().map(|x| cx.e(x)).collect();
        for m in [0, 2, 4, 6] {
            tele::take(cx, &ids, m);
            tele::drop_l(cx, &ids, m);
        }
        let tel = pi(sort0(), pi(bvar(0), lam(bvar(1), bvar(0))));
        assert!(tele::strip(cx, false, &tel, 2).is_some());
        assert!(tele::strip(cx, true, &tel, 0).is_some());
        assert!(tele::strip(cx, true, &lam(sort0(), lam(bvar(0), bvar(1))), 2).is_some());
        tele::pi_all(cx, &tel);
        assert!(tele::open(cx, &tel, 2, 5).is_some());
        assert!(tele::inst_pis(cx, &[fv(3), fv(4)], &tel).is_some());
        assert!(tele::pi_doms_with(cx, &[fv(3), fv(4)], &tel).is_some());
        tele::bvar_seq(cx, 3, 5);
        tele::fvar_seq(cx, 3, 2);

        let f = [fv(9), bvar(0)];
        apps::rep_f(cx, &t, &f);
        apps::rep_f(cx, &t1, &f);
        apps::erase(cx, &t);
        let names = [cnst(rose, vec![])];
        let us = vec![u.clone()];
        let (b, n) = (3, 2);
        let hole = |c, us: Vec<Level>| app(app(cnst(c, us), fv(b)), fv(b + 1));
        let body = lam(
            hole(rose, us.clone()),
            pi(
                hole(rose, vec![one.clone()]),
                let_e(
                    hole(other, us.clone()),
                    app(app(cnst(rose, us.clone()), fv(b + 4)), bvar(0)),
                    proj(
                        rose,
                        0,
                        app(
                            app(lam(sort0(), bvar(0)), fv(b)),
                            app(cnst(rose, us.clone()), lit.clone()),
                        ),
                    ),
                ),
            ),
        );
        apps::rep_apps(cx, &body, &names, &us, b, n);
        apps::rep_apps(cx, &cnst(rose, us.clone()), &names, &us, b, 0);
        apps::rep_apps(cx, &cnst(rose, vec![]), &names, &us, b, 0);
        apps::rep_apps(cx, &cnst(other, us.clone()), &names, &us, b, 0);
        apps::rep_apps(cx, &app(fv(b), sort0()), &names, &us, b, 0);
        apps::rep_apps(cx, &app(app(fv(0), fv(b)), fv(b + 1)), &names, &us, b, n);
        let names2 = [cnst(other, vec![]), cnst(rose, vec![])];
        let rc = app(
            app(cnst(rose, us.clone()), cnst(other, us.clone())),
            lam(
                cnst(rose, vec![]),
                pi(cnst(rose, vec![one.clone()]), proj(rose, 0, bvar(0))),
            ),
        );
        apps::rep_const(cx, &rc, &names2, &us, &[fv(1)]);
        apps::rep_const(cx, &rc, &names2, &us, &[fv(1), fv(2)]);
        apps::rep_const(cx, &let_e(fv(0), str_, sort0()), &names, &us, &[]);
        apps::rep_const(cx, &cnst(other, us.clone()), &names, &us, &[]);
    });
    let families = [
        super::np_shift::COVERED,
        super::np_tele::COVERED,
        super::np_apps::COVERED,
    ];
    let missing: Vec<_> = families
        .concat()
        .into_iter()
        .filter(|r| !reached.contains(*r))
        .collect();
    assert!(missing.is_empty(), "not reached: {missing:?}");
}
