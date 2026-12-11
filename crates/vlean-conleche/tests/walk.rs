//! Mutations of the positivity walk, the root frame, the seeds and the sites, made inside the trees
//! the search builds for the Lean examples; each is rejected at the premise it breaks.

mod common;

use common::vlean::*;
use common::*;

use vlean_conleche::classes::BlockShape;
use vlean_conleche::context::{self, Context};
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::select::{row_select_at, RowSelectAt};
use vlean_conleche::judgment::walk::*;
use vlean_conleche::judgment::At;
use vlean_conleche::layout::{self, RelaxedWitness, StageBundle};
use vlean_conleche::level::{self, Level};
use vlean_conleche::positivity::{NestCtorNf, NestCtx};
use vlean_conleche::premise::PremiseId;
use vlean_conleche::search::core::Fuel;
use vlean_conleche::search::select as ssearch;
use vlean_conleche::search::walk::WalkSearch;

fn j(a: &'static str, b: &'static str, c: &'static str) -> Result<(), PremiseId> {
    Err(PremiseId::J(a, b, c))
}

struct Ex {
    before: Context,
    fb: StageBundle,
    rb: StageBundle,
    sh: BlockShape,
    w: RelaxedWitness,
    ctx: NestCtx,
}

fn example(id: &str) -> Ex {
    let defs = load_defs(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/nested.sexp"
    ));
    let d = D { defs: &defs };
    let src = d.sources(&defs[&format!("src-{id}")]);
    let p = d.public(&defs[&format!("pb-{id}")]);
    let w = d.witness(&defs[&format!("w-{id}")]);
    let before = d.context(&defs[&format!("ctx-{id}")]);
    let roles: vlean_conleche::block::Roles = &context::no_roles;
    Ex {
        fb: layout::former_bundle(&before, roles, &src, &p),
        rb: layout::ctor_row_bundle(&before, roles, &src, &p),
        sh: layout::shape(&p, &w.sort),
        ctx: layout::relaxed_ctx(&src, &p, &w),
        w,
        before,
    }
}

fn at<'a>(before: &'a Context, b: &'a StageBundle) -> At<'a> {
    At {
        source: &before.env,
        stage: &b.stage,
        ps: &b.formals,
        view: &b.view,
    }
}

const FUEL: Fuel = Fuel {
    norm: 32,
    infer: 32,
    apart: 8,
};

/// The searched root tree of an example and a check of a (possibly mutated) one.
fn root_of(x: &Ex) -> RootCertAt {
    let rat = at(&x.before, &x.rb);
    let row = |e: &NestCtorNf| ssearch::row_select(rat, FUEL, &x.sh, &x.w.classes, e);
    let ws = WalkSearch {
        at: at(&x.before, &x.fb),
        fuel: FUEL,
        wfuel: 8,
        ctx: &x.ctx,
        row: &row,
    };
    ws.root(64, 1024, &x.sh, &x.w.params, &x.w.holes)
        .expect("root")
}

fn check(x: &Ex, ctx: &NestCtx, t: &RootCertAt) -> Result<(), PremiseId> {
    let rat = at(&x.before, &x.rb);
    let rows = |e: &NestCtorNf, r: &RowSelectAt| {
        row_select_at(rat, &x.sh, &x.w.gen, &x.w.read, &x.w.classes, e, r)
    };
    let wk = Walk {
        at: at(&x.before, &x.fb),
        rows: &rows,
        ctx,
    };
    root_cert_at(&wk, &x.sh, &x.w.params, &x.w.holes, t)
}

/// Applies `f` to the first node (preorder, walks before root telescopes) satisfying `pred`.
fn mutate(
    t: &mut RootCertAt,
    pred: &dyn Fn(&WalkAt) -> bool,
    f: &mut dyn FnMut(&mut WalkAt),
) -> bool {
    fn go(t: &mut WalkAt, pred: &dyn Fn(&WalkAt) -> bool, f: &mut dyn FnMut(&mut WalkAt)) -> bool {
        if pred(t) {
            f(t);
            return true;
        }
        match t {
            WalkAt::Pi { hb, .. } => go(hb, pred, f),
            WalkAt::Cont { hfr, .. } => go(hfr, pred, f),
            WalkAt::Frame { hwalk, .. } => go(hwalk, pred, f),
            WalkAt::CtorsCons { htele, hrest, .. } => go(htele, pred, f) || go(hrest, pred, f),
            WalkAt::TeleCons { ha, hb, .. } => go(ha, pred, f) || go(hb, pred, f),
            _ => false,
        }
    }
    for (_, w) in &mut t.walks {
        if go(w, pred, f) {
            return true;
        }
    }
    false
}

fn tele_with(pred: fn(&WalkAt) -> bool) -> impl Fn(&WalkAt) -> bool {
    move |t| matches!(t, WalkAt::TeleCons { ha, .. } if pred(ha))
}

#[test]
fn the_examples_roots_check_and_every_walk_rule_rejects_its_mutation() {
    let x = example("rose");
    let base = root_of(&x);
    assert_eq!(check(&x, &x.ctx, &base), Ok(()));
    type Case = (
        &'static str,
        Box<dyn Fn(&WalkAt) -> bool>,
        Box<dyn FnMut(&mut WalkAt)>,
        Result<(), PremiseId>,
    );
    let cases: Vec<Case> = vec![
        (
            "hole at fuel 0",
            Box::new(tele_with(|t| matches!(t, WalkAt::Hole { .. }))),
            Box::new(|t| {
                if let WalkAt::TeleCons { m1, .. } = t {
                    *m1 = 0
                }
            }),
            j("WalkAt", "hole", "conclusion"),
        ),
        (
            "frame hole at fuel 0",
            Box::new(tele_with(|t| matches!(t, WalkAt::FrameHole { .. }))),
            Box::new(|t| {
                if let WalkAt::TeleCons { m1, .. } = t {
                    *m1 = 0
                }
            }),
            j("WalkAt", "frameHole", "conclusion"),
        ),
        (
            "cont literal",
            Box::new(|t| matches!(t, WalkAt::Cont { .. })),
            Box::new(|t| {
                if let WalkAt::Cont { literal, .. } = t {
                    *literal = ContLiteral::Let
                }
            }),
            j("WalkAt", "cont", "literal"),
        ),
        (
            "cont count",
            Box::new(|t| matches!(t, WalkAt::Cont { .. })),
            Box::new(|t| {
                if let WalkAt::Cont { n_i, .. } = t {
                    *n_i += 1
                }
            }),
            j("WalkAt", "cont", "hlen"),
        ),
        (
            "cont head",
            Box::new(|t| matches!(t, WalkAt::Cont { .. })),
            Box::new(|t| {
                if let WalkAt::Cont { grp, .. } = t {
                    grp[0].0 = 9999
                }
            }),
            j("WalkAt", "cont", "hhead"),
        ),
        (
            "cont fuel",
            Box::new(|t| matches!(t, WalkAt::Cont { .. })),
            Box::new(|t| {
                if let WalkAt::Cont { m, .. } = t {
                    *m = 10_000
                }
            }),
            j("WalkAt", "cont", "hm"),
        ),
        (
            "cont reading",
            Box::new(|t| matches!(t, WalkAt::Cont { .. })),
            Box::new(|t| {
                if let WalkAt::Cont { cty, .. } = t {
                    *cty = Expr::Sort(Level::Zero)
                }
            }),
            j("InstLit", "", "inst"),
        ),
        (
            "frame entries",
            Box::new(|t| matches!(t, WalkAt::Frame { .. })),
            Box::new(|t| {
                if let WalkAt::Frame { entries, .. } = t {
                    entries.pop();
                }
            }),
            j("WalkAt", "frame", "hinst"),
        ),
        (
            "frame fuel",
            Box::new(|t| matches!(t, WalkAt::Frame { .. })),
            Box::new(|t| {
                if let WalkAt::Frame { m, .. } = t {
                    *m = 10_000
                }
            }),
            j("WalkAt", "frame", "hm"),
        ),
        (
            "ctors fuel",
            Box::new(|t| matches!(t, WalkAt::CtorsCons { .. })),
            Box::new(|t| {
                if let WalkAt::CtorsCons { m1, .. } = t {
                    *m1 = 10_000
                }
            }),
            j("WalkAt", "ctorsCons", "hm₁"),
        ),
        (
            "ctors rest fuel",
            Box::new(|t| matches!(t, WalkAt::CtorsCons { .. })),
            Box::new(|t| {
                if let WalkAt::CtorsCons { m2, .. } = t {
                    *m2 = 10_000
                }
            }),
            j("WalkAt", "ctorsCons", "hm₂"),
        ),
        (
            "ctors result",
            Box::new(|t| matches!(t, WalkAt::CtorsCons { .. })),
            Box::new(|t| {
                if let WalkAt::CtorsCons { cur, .. } = t {
                    *cur = Expr::Sort(Level::Zero)
                }
            }),
            j("WalkAt", "teleNil", "conclusion"),
        ),
        (
            "ctors nil on a constructor",
            Box::new(|t| matches!(t, WalkAt::CtorsCons { .. })),
            Box::new(|t| *t = WalkAt::CtorsNil),
            j("WalkAt", "ctorsNil", "conclusion"),
        ),
        (
            "ctors sort",
            Box::new(|t| matches!(t, WalkAt::CtorsCons { .. })),
            Box::new(|t| {
                if let WalkAt::CtorsCons { sv, .. } = t {
                    *sv = level::succ(sv.clone())
                }
            }),
            Err(PremiseId::J("InferAt", "pi", "conclusion")),
        ),
        (
            "tele nil on a field",
            Box::new(|t| matches!(t, WalkAt::TeleCons { .. })),
            Box::new(|t| *t = WalkAt::TeleNil),
            j("WalkAt", "teleNil", "conclusion"),
        ),
        (
            "tele fuel",
            Box::new(|t| matches!(t, WalkAt::TeleCons { .. })),
            Box::new(|t| {
                if let WalkAt::TeleCons { m1, .. } = t {
                    *m1 = 10_000
                }
            }),
            j("WalkAt", "teleCons", "hm₁"),
        ),
        (
            "tele rest fuel",
            Box::new(|t| matches!(t, WalkAt::TeleCons { .. })),
            Box::new(|t| {
                if let WalkAt::TeleCons { m3, .. } = t {
                    *m3 = 10_000
                }
            }),
            j("WalkAt", "teleCons", "hm₃"),
        ),
        (
            "tele cons on no field",
            Box::new(|t| matches!(t, WalkAt::TeleNil)),
            Box::new(|t| {
                *t = WalkAt::TeleCons {
                    m1: 0,
                    m3: 0,
                    ha: Box::new(WalkAt::TeleNil),
                    hb: Box::new(WalkAt::TeleNil),
                }
            }),
            j("WalkAt", "teleCons", "conclusion"),
        ),
        (
            "hole as constant",
            Box::new(|t| matches!(t, WalkAt::Hole { .. })),
            Box::new(|t| {
                if let WalkAt::Hole { w, hw } = t {
                    let (w, hw) = (w.clone(), hw.clone());
                    *t = WalkAt::Const {
                        w,
                        hw: vlean_conleche::judgment::norm::NormalAt::Head(hw),
                    };
                }
            }),
            j("WalkAt", "const", "conclusion"),
        ),
        (
            "hole as pi",
            Box::new(|t| matches!(t, WalkAt::Hole { .. })),
            Box::new(|t| {
                if let WalkAt::Hole { w, hw } = t {
                    let (nb, hw) = (w.clone(), hw.clone());
                    *t = WalkAt::Pi {
                        m: 0,
                        nb,
                        hw,
                        hb: Box::new(WalkAt::TeleNil),
                    };
                }
            }),
            j("WalkAt", "pi", "literal"),
        ),
        (
            "frame hole as hole",
            Box::new(|t| matches!(t, WalkAt::FrameHole { .. })),
            Box::new(|t| {
                if let WalkAt::FrameHole { w, hw } = t {
                    let (w, hw) = (w.clone(), hw.clone());
                    *t = WalkAt::Hole { w, hw };
                }
            }),
            j("WalkAt", "hole", "hhi"),
        ),
        (
            "hole as frame hole",
            Box::new(|t| matches!(t, WalkAt::Hole { .. })),
            Box::new(|t| {
                if let WalkAt::Hole { w, hw } = t {
                    let (w, hw) = (w.clone(), hw.clone());
                    *t = WalkAt::FrameHole { w, hw };
                }
            }),
            j("WalkAt", "frameHole", "conclusion"),
        ),
    ];
    for (name, pred, mut f, expected) in cases {
        let mut t = base.clone();
        assert!(mutate(&mut t, &*pred, &mut *f), "{name}: no such node");
        assert_eq!(check(&x, &x.ctx, &t), expected, "{name}");
    }
    // The row predicate is read at every constructor.
    let rat = at(&x.before, &x.rb);
    let _ = rat;
    let refuse = |_: &NestCtorNf, _: &RowSelectAt| j("Rows", "", "refused");
    let wk = Walk {
        at: at(&x.before, &x.fb),
        rows: &refuse,
        ctx: &x.ctx,
    };
    assert_eq!(
        root_cert_at(&wk, &x.sh, &x.w.params, &x.w.holes, &base),
        j("Rows", "", "refused")
    );
}

#[test]
fn context_mutations_reach_the_walk_premises() {
    let x = example("rose");
    let base = root_of(&x);
    // A container that is a member is refused at `hnm`.
    let mut ctx = x.ctx.clone();
    let mut cont = None;
    let mut t = base.clone();
    mutate(&mut t, &|t| matches!(t, WalkAt::Cont { .. }), &mut |t| {
        if let WalkAt::Cont { w, .. } = t {
            if let Expr::Const(c, _) = expr::get_app_fn(w) {
                cont = Some(*c);
            }
        }
    });
    ctx.names.push(cont.unwrap());
    let r = check(&x, &ctx, &base);
    assert!(r.is_err(), "{r:?}");
    // A hole of the wrong index count is refused at `hlen`.
    let mut ctx = x.ctx.clone();
    ctx.n_idxs[0] += 1;
    assert_eq!(check(&x, &ctx, &base), j("WalkAt", "hole", "hlen"));
}

#[test]
fn root_certificate_premises() {
    let x = example("rose");
    let base = root_of(&x);
    let rat = at(&x.before, &x.rb);
    let rows = |e: &NestCtorNf, r: &RowSelectAt| {
        row_select_at(rat, &x.sh, &x.w.gen, &x.w.read, &x.w.classes, e, r)
    };
    let wk = Walk {
        at: at(&x.before, &x.fb),
        rows: &rows,
        ctx: &x.ctx,
    };
    let r = |params: &[Expr], holes: &[Expr], t: &RootCertAt| {
        root_cert_at(&wk, &x.sh, params, holes, t)
    };
    let extra: Vec<Expr> =
        x.w.params
            .iter()
            .cloned()
            .chain([Expr::Sort(Level::Zero)])
            .collect();
    assert_eq!(r(&extra, &x.w.holes, &base), j("RootCertAt", "", "head"));
    assert_eq!(r(&x.w.params, &[], &base), j("RootCertAt", "", "holesRead"));
    let mut t = base.clone();
    t.walks.pop();
    assert_eq!(r(&x.w.params, &x.w.holes, &t), j("RootCertAt", "", "walk"));
    let mut t = base.clone();
    t.walks[0].0 = 1 << 40;
    assert_eq!(r(&x.w.params, &x.w.holes, &t), j("RootCertAt", "", "walk"));
    let mut t = base.clone();
    t.fields.pop();
    assert_eq!(
        r(&x.w.params, &x.w.holes, &t),
        j("RootCertAt", "", "fields")
    );
    let mut t = base.clone();
    t.fields[0][0].fields.pop();
    assert_eq!(r(&x.w.params, &x.w.holes, &t), j("FieldsAt", "", "fields"));
    // A field sort not below the block's sort (an unrelated parameter level).
    let rt = &base.fields[0][0];
    let mut ctx = x.ctx.clone();
    ctx.sort = Level::Param(12345);
    let nf = expr::close_telescope(&rt.nds, vlean_conleche::positivity::hi_at(&ctx, 0), &rt.cur);
    let ctor = &x.sh.members[0].ctors[0];
    let fat = at(&x.before, &x.fb);
    assert_eq!(
        abs_ctor_at(fat, &ctx, ctor, &nf, &rt.fields),
        j("FieldSortOk", "", "leq")
    );
    // Sites.
    let fuels: Vec<Vec<u64>> =
        x.sh.members
            .iter()
            .map(|m| vec![8; m.ctors.len()])
            .collect();
    assert_eq!(root_sites(&x.sh, &x.ctx, &x.w.holes, &fuels), Ok(()));
    let zero: Vec<Vec<u64>> =
        x.sh.members
            .iter()
            .map(|m| vec![0; m.ctors.len()])
            .collect();
    assert_eq!(
        root_sites(&x.sh, &x.ctx, &x.w.holes, &zero),
        j("RootSites", "", "literal")
    );
    assert_eq!(
        root_sites(&x.sh, &x.ctx, &x.w.holes, &[]),
        j("RootSites", "", "fuel")
    );
}

#[test]
fn seed_certificate_premises() {
    let x = example("rose");
    let rat = at(&x.before, &x.rb);
    let row = |e: &NestCtorNf| ssearch::row_select(rat, FUEL, &x.sh, &x.w.classes, e);
    let ws = WalkSearch {
        at: at(&x.before, &x.fb),
        fuel: FUEL,
        wfuel: 8,
        ctx: &x.ctx,
        row: &row,
    };
    let rows = |e: &NestCtorNf, r: &RowSelectAt| {
        row_select_at(rat, &x.sh, &x.w.gen, &x.w.read, &x.w.classes, e, r)
    };
    let wk = Walk {
        at: at(&x.before, &x.fb),
        rows: &rows,
        ctx: &x.ctx,
    };
    let seeds = vlean_conleche::classes::class_seeds(&x.ctx, &x.w.holes, &x.w.classes);
    assert!(!seeds.is_empty());
    for s in &seeds {
        let t = ws.seed(64, s).expect("seed");
        assert_eq!(seed_cert_at(&wk, s, &t), Ok(()));
        let s2 = (s.0.clone(), s.1 + 1);
        assert_eq!(seed_cert_at(&wk, &s2, &t), j("SeedCertAt", "", "count"));
        let t2 = SeedCertAt {
            n: t.n + (1 << 20),
            ..t.clone()
        };
        assert_eq!(seed_cert_at(&wk, s, &t2), j("SeedCertAt", "", "fuel"));
        let t3 = SeedCertAt {
            n_i: t.n_i + 1,
            ..t.clone()
        };
        assert_eq!(seed_cert_at(&wk, s, &t3), j("InstLit", "", "count"));
        let t4 = SeedCertAt {
            grp: vec![],
            ..t.clone()
        };
        assert_eq!(seed_cert_at(&wk, s, &t4), j("WalkAt", "frame", "hne"));
    }
    let _ = level::max(Level::Zero, Level::Zero);
}

#[test]
fn frame_group_guards_on_the_examples() {
    let mut hgrp = false;
    let mut hblk = false;
    for id in ["rose", "syntax", "box", "mutual", "layers", "throughbox"] {
        let x = example(id);
        let base = root_of(&x);
        // `hgrp`: a group without its frame mates.
        let mut t = base.clone();
        let hit = mutate(
            &mut t,
            &|w| matches!(w, WalkAt::Cont { grp, .. } if grp.len() >= 2),
            &mut |w| {
                if let WalkAt::Cont { grp, hfr, .. } = w {
                    grp.pop();
                    if let WalkAt::Frame { entries, .. } = &mut **hfr {
                        entries.pop();
                    }
                }
            },
        );
        if hit {
            assert_eq!(check(&x, &x.ctx, &t), j("WalkAt", "frame", "hgrp"), "{id}");
            hgrp = true;
        }
        // `hblk`: a group naming a second stored family outside the head's block. No example's
        // view has one with the container's arity, so the lookup gains a copy of the container
        // under a fresh slot.
        let mut t = base.clone();
        let mut container = None;
        mutate(&mut t, &|w| matches!(w, WalkAt::Cont { .. }), &mut |w| {
            if let WalkAt::Cont {
                grp, hfr, n_i, cty, ..
            } = w
            {
                container = Some(grp[0].0);
                grp.push((7777, cty.clone()));
                if let WalkAt::Frame { entries, .. } = &mut **hfr {
                    let spine = entries[0].1.clone();
                    entries.push((*n_i, spine));
                }
            }
        });
        if let Some(c) = container {
            let find = x.ctx.find.clone();
            let mut ctx = x.ctx.clone();
            ctx.find = std::rc::Rc::new(move |n| {
                if n == 7777 {
                    find(c).map(|ci| match ci {
                        vlean_conleche::env::ConstantInfo::IndInfo(cv, caps) => {
                            vlean_conleche::env::ConstantInfo::IndInfo(
                                vlean_conleche::env::ConstantVal { name: 7777, ..cv },
                                caps,
                            )
                        }
                        other => other,
                    })
                } else {
                    find(n)
                }
            });
            assert_eq!(check(&x, &ctx, &t), j("WalkAt", "frame", "hblk"), "{id}");
            hblk = true;
            // `hgrp`: the container's block lists the copy, so a group without it misses a mate.
            let find = x.ctx.find.clone();
            let mut ctx = x.ctx.clone();
            ctx.find = std::rc::Rc::new(move |n| {
                let at = if n == 7777 { c } else { n };
                find(at).map(|ci| match ci {
                    vlean_conleche::env::ConstantInfo::IndInfo(cv, mut caps) if at == c => {
                        caps.all.push(7777);
                        let name = n;
                        vlean_conleche::env::ConstantInfo::IndInfo(
                            vlean_conleche::env::ConstantVal { name, ..cv },
                            caps,
                        )
                    }
                    other => other,
                })
            });
            if !hgrp {
                assert_eq!(check(&x, &ctx, &base), j("WalkAt", "frame", "hgrp"), "{id}");
                hgrp = true;
            }
        }
    }
    assert!(hblk, "no example has a second stored family for `hblk`");
    assert!(
        hgrp,
        "no example has a container with frame mates for `hgrp`"
    );
}

/// A hand-built `ctorsCons` over one constructor whose type is `ty`, with every row accepted.
#[allow(clippy::too_many_arguments)]
fn ctors_cons_guard(
    hi: u64,
    ty: Expr,
    n_f: u64,
    tele: WalkAt,
    cur: Expr,
    ks: Vec<vlean_conleche::positivity::NestFieldKind>,
    nds: Vec<Expr>,
) -> Result<(), PremiseId> {
    use std::rc::Rc;
    use vlean_conleche::env::{ConstantInfo, ConstantVal, Env};
    use vlean_conleche::positivity::PosJR;
    let ctx = NestCtx {
        names: vec![9],
        lps: vec![],
        n_p: 0,
        n_idxs: vec![0],
        params: vec![],
        sort: level::succ(Level::Zero),
        find: Rc::new(|_| None),
        formers: vec![],
    };
    let mut stage = Context::empty();
    let vs1 = vlean_conleche::vlean::Expr::Sort(vlean_conleche::vlean::Level::Succ(Box::new(
        vlean_conleche::vlean::Level::Zero,
    )));
    for c in [7, 9] {
        stage.decls.is_ind.set(c, true);
        stage
            .env
            .const_type
            .push((c, 0, vs1.clone(), vlean_conleche::context::Provider::At(0)));
    }
    let sort1 = Expr::Sort(level::succ(Level::Zero));
    let thm = |c, ty| {
        ConstantInfo::ThmInfo(ConstantVal {
            name: c,
            level_params: vec![],
            ty,
        })
    };
    let view = Env {
        consts: vec![
            thm(9, sort1.clone()),
            thm(7, expr::pi(expr::fvar(0, sort1.clone()), sort1.clone())),
        ],
        tables: vec![],
    };
    let at = At {
        source: &stage.env,
        stage: &stage,
        ps: &[],
        view: &view,
    };
    let crest = vlean_conleche::positivity::nest_crest(&[9], &[], &[], &[], &ty).expect("crest");
    let (sv, hty) =
        match vlean_conleche::search::core::infer(at, FUEL, 32, hi, &crest).expect("typed") {
            (Expr::Sort(u), t) => (u, t),
            _ => panic!("not a sort"),
        };
    let cv = ConstantVal {
        name: 20,
        level_params: vec![],
        ty,
    };
    let j = PosJR::Ctors {
        act: vec![],
        prog: vec![],
        hi,
        us: vec![],
        ds: vec![],
        names: vec![9],
        holes: vec![],
        cs: vec![(cv, n_f)],
    };
    let accept = |_: &NestCtorNf, _: &RowSelectAt| Ok(());
    let wk = Walk {
        at,
        rows: &accept,
        ctx: &ctx,
    };
    let t = WalkAt::CtorsCons {
        m1: 4,
        m2: 4,
        sv,
        ks,
        nds,
        cur,
        hty,
        hrow: RowSelectAt { apart: vec![] },
        htele: Box::new(tele),
        hrest: Box::new(WalkAt::CtorsNil),
    };
    wk.check(4, &j, &t)
}

#[test]
fn constructor_guards_on_hand_built_constructors() {
    use vlean_conleche::judgment::norm::{
        HeadNormal, HeadReduction, Inert, NormalAt, RawInert, Typed,
    };
    use vlean_conleche::positivity::NestFieldKind;
    use vlean_conleche::vlean::{Expr as V, Level as VL};
    let sort1 = Expr::Sort(level::succ(Level::Zero));
    // `hres`: a constructor whose result is a sort, not a hole.
    assert_eq!(
        ctors_cons_guard(
            1,
            Expr::Sort(Level::Zero),
            0,
            WalkAt::TeleNil,
            Expr::Sort(Level::Zero),
            vec![],
            vec![]
        ),
        j("WalkAt", "ctorsCons", "hres")
    );
    // `hidx`: a result hole applied to a variable of the walk's range.
    let hole = expr::fvar(0, expr::pi(sort1.clone(), sort1.clone()));
    let cur = expr::app(hole, expr::fvar(1, sort1.clone()));
    assert_eq!(
        ctors_cons_guard(2, cur.clone(), 0, WalkAt::TeleNil, cur, vec![], vec![]),
        j("WalkAt", "ctorsCons", "hidx")
    );
    // `hu4`: a recursive field the next field's type depends on.
    let h = expr::fvar(0, sort1.clone());
    let f1 = expr::app(Expr::Const(7, vec![]), Expr::BVar(0));
    let ty = expr::pi(h.clone(), expr::pi(f1, h.clone()));
    let raw_h = V::FVar(0, std::rc::Rc::new(V::Sort(VL::Succ(Box::new(VL::Zero)))));
    let w1 = expr::app(Expr::Const(7, vec![]), expr::fvar(1, h.clone()));
    let raw_w1 = V::App(
        std::rc::Rc::new(V::Const(7, vec![])),
        std::rc::Rc::new(V::FVar(1, std::rc::Rc::new(raw_h.clone()))),
    );
    let tele = WalkAt::TeleCons {
        m1: 4,
        m3: 4,
        ha: Box::new(WalkAt::Hole {
            w: h.clone(),
            hw: HeadNormal {
                red: HeadReduction::Refl,
                inert: RawInert {
                    raw: raw_h,
                    inert: Inert::Fvar,
                },
            },
        }),
        hb: Box::new(WalkAt::TeleCons {
            m1: 4,
            m3: 4,
            ha: Box::new(WalkAt::Const {
                w: w1.clone(),
                hw: NormalAt::Head(HeadNormal {
                    red: HeadReduction::Refl,
                    inert: RawInert {
                        raw: raw_w1,
                        inert: Inert::Family(Typed {
                            arity: 0,
                            provider: 0,
                            template: V::Sort(VL::Succ(Box::new(VL::Zero))),
                        }),
                    },
                }),
            }),
            hb: Box::new(WalkAt::TeleNil),
        }),
    };
    let nds = vec![h.clone(), w1];
    assert_eq!(
        ctors_cons_guard(
            1,
            ty,
            2,
            tele,
            h,
            vec![NestFieldKind::Recursive(0), NestFieldKind::Ordinary],
            nds
        ),
        j("WalkAt", "ctorsCons", "hu4")
    );
}
