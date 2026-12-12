//! The nested-positivity helpers (`Kernel/Inductives/Positivity.lean`,
//! `Verify/Inductives/PosDeriv.lean`, `Complete/PosDerivComplete.lean`).

use std::rc::Rc;

use crate::env::{ConstantInfo, ConstantVal, FEnv};
use crate::expr::{self, Expr};
use crate::level::Level;
use crate::{add, len, Name, Nat};

/// `Kernel/Inductives/Positivity.lean` `NestKey`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NestKey {
    pub cname: Name,
    pub lvls: Vec<Level>,
    pub ds: Vec<Expr>,
}

/// `Kernel/Inductives/Positivity.lean` `NestHole`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NestHole {
    pub key: NestKey,
    pub base: Nat,
    pub n_idx: Nat,
}

/// `Kernel/Inductives/Positivity.lean` `NestFieldKind`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum NestFieldKind {
    Ordinary,
    Recursive(Nat),
    Reflexive(Nat),
    InProgress,
    Nested(bool),
}

/// `Kernel/Inductives/Positivity.lean` `NestCtorNf`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NestCtorNf {
    pub ctor: Name,
    pub lvls: Vec<Level>,
    pub ds: Vec<Expr>,
    pub ty: Expr,
}

/// A lookup, the `find?` field of a `NestCtx`.
pub type Find = Rc<dyn Fn(Name) -> Option<ConstantInfo>>;

/// `Kernel/Inductives/Positivity.lean` `NestCtx`.
#[derive(Clone)]
pub struct NestCtx {
    pub names: Vec<Name>,
    pub lps: Vec<Name>,
    pub n_p: Nat,
    pub n_idxs: Vec<Nat>,
    pub params: Vec<Expr>,
    pub sort: Level,
    pub find: Find,
    pub formers: Vec<ConstantVal>,
}

/// `Complete/PosDerivComplete.lean` `PosJR`: the judgments of the run-complete derivation.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum PosJR {
    Field {
        act: Vec<NestKey>,
        prog: Vec<NestHole>,
        dep: Nat,
        kb: Nat,
        e: Expr,
        k: NestFieldKind,
        nf: Expr,
    },
    Tele {
        act: Vec<NestKey>,
        prog: Vec<NestHole>,
        base: Nat,
        n_f: Nat,
        j: Nat,
        cur: Expr,
        ks: Vec<NestFieldKind>,
        nds: Vec<Expr>,
        res: Expr,
    },
    Ctors {
        act: Vec<NestKey>,
        prog: Vec<NestHole>,
        hi: Nat,
        us: Vec<Level>,
        ds: Vec<Expr>,
        names: Vec<Name>,
        holes: Vec<Expr>,
        cs: Vec<(ConstantVal, Nat)>,
    },
    Frame {
        act: Vec<NestKey>,
        prog: Vec<NestHole>,
        us: Vec<Level>,
        ds: Vec<Expr>,
        grp: Vec<(Name, Expr)>,
    },
}

/// The level parameters as levels: `ctx.lps.map .param`.
fn lps_levels(ctx: &NestCtx) -> Vec<Level> {
    ctx.lps.iter().map(|n| Level::Param(*n)).collect()
}

// Kernel/Inductives/Positivity.lean NestCtx.hiAt
pub fn hi_at(ctx: &NestCtx, nf: Nat) -> Nat {
    add(add(ctx.n_p, len(ctx.names.len())), nf)
}

// Kernel/Inductives/Positivity.lean nestCtorEntry
pub fn nest_ctor_entry(c: Name, ci: &ConstantInfo) -> Option<(ConstantVal, Nat, Nat)> {
    match ci {
        ConstantInfo::CtorInfo(cv, n_pc, n_f, _) => match expr::strip_pis(add(*n_pc, *n_f), &cv.ty)
        {
            Some((_, body)) => match expr::get_app_fn(&body) {
                Expr::Const(n, _) => {
                    if *n == c {
                        Some((cv.clone(), *n_pc, *n_f))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            None => None,
        },
        _ => None,
    }
}

// Kernel/Inductives/Positivity.lean nestContainer
pub fn nest_container(ctx: &NestCtx, c: Name) -> Option<(Nat, Vec<(ConstantVal, Nat)>)> {
    match (ctx.find)(c) {
        Some(ConstantInfo::IndInfo(_, caps)) => {
            let cs: Vec<(ConstantVal, Nat, Nat)> = caps
                .ctors
                .iter()
                .filter_map(|n| (ctx.find)(*n).and_then(|ci| nest_ctor_entry(c, &ci)))
                .collect();
            match cs.first() {
                None => Some((caps.nparams, vec![])),
                Some((_, n_pc, _)) => Some((
                    *n_pc,
                    cs.iter().map(|(cv, _, n_f)| (cv.clone(), *n_f)).collect(),
                )),
            }
        }
        _ => None,
    }
}

// Kernel/Inductives/Positivity.lean NestCtx.rootHoles
pub fn root_holes(ctx: &NestCtx) -> Vec<NestHole> {
    ctx.names
        .iter()
        .enumerate()
        .map(|(t, n)| NestHole {
            key: NestKey {
                cname: *n,
                lvls: lps_levels(ctx),
                ds: ctx.params.clone(),
            },
            base: ctx.n_p,
            n_idx: ctx.n_idxs.get(t).copied().unwrap_or(0),
        })
        .collect()
}

// Kernel/Inductives/Positivity.lean nestHoleAt
pub fn nest_hole_at(ctx: &NestCtx, prog: &[NestHole], i: Nat) -> Option<NestHole> {
    if ctx.n_p <= i {
        let mut stack = root_holes(ctx);
        stack.extend(prog.iter().rev().cloned());
        crate::get(&stack, crate::sub(i, ctx.n_p)).cloned()
    } else {
        None
    }
}

// Kernel/Inductives/Positivity.lean nestHoleImg
pub fn nest_hole_img(ctx: &NestCtx, prog: &[NestHole], i: Nat) -> Option<Expr> {
    match prog.split_first() {
        None => {
            if ctx.n_p <= i && i < hi_at(ctx, 0) {
                let name = *crate::get(&ctx.names, crate::sub(i, ctx.n_p))?;
                Some(expr::mk_app_n(
                    expr::cnst(name, lps_levels(ctx)),
                    &ctx.params,
                ))
            } else {
                None
            }
        }
        Some((h, prog)) => {
            if i == hi_at(ctx, len(prog.len())) {
                let img = |j| nest_hole_img(ctx, prog, j);
                let ds: Vec<Expr> = h
                    .key
                    .ds
                    .iter()
                    .map(|x| expr::replace_fvars(&img, x))
                    .collect();
                Some(expr::mk_app_n(
                    expr::cnst(h.key.cname, h.key.lvls.clone()),
                    &ds,
                ))
            } else {
                nest_hole_img(ctx, prog, i)
            }
        }
    }
}

// Kernel/Inductives/Positivity.lean Expr.phApp?
pub fn ph_app(b: Nat, e: &Expr, n: Nat) -> Option<(Name, Vec<Level>)> {
    match (e, n) {
        (Expr::Const(c, us), 0) => Some((*c, us.clone())),
        (Expr::App(f, x), n) if n > 0 => match &**x {
            Expr::FVar(j, _) => {
                if *j == add(b, crate::sub(n, 1)) {
                    ph_app(b, f, crate::sub(n, 1))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// The map a whole-application replacement reads: a constant and its levels to the image.
pub type AppMap<'a> = &'a dyn Fn(Name, &[Level]) -> Option<Expr>;

// Kernel/Inductives/Positivity.lean Expr.appHole?
pub fn app_hole(f: AppMap, b: Nat, n: Nat, e: &Expr) -> Option<Expr> {
    ph_app(b, e, n).and_then(|(c, us)| f(c, &us))
}

// Kernel/Inductives/Positivity.lean Expr.replaceApps
pub fn replace_apps(f: AppMap, b: Nat, n: Nat, e: &Expr) -> Expr {
    let go = |x: &Expr| replace_apps(f, b, n, x);
    match e {
        Expr::App(a, x) => app_hole(f, b, n, e).unwrap_or_else(|| expr::app(go(a), go(x))),
        Expr::Const(..) => app_hole(f, b, n, e).unwrap_or_else(|| e.clone()),
        Expr::Lam(t, body) => expr::lam(go(t), go(body)),
        Expr::ForallE(t, body) => expr::pi(go(t), go(body)),
        Expr::LetE(t, v, body) => expr::let_e(go(t), go(v), go(body)),
        Expr::Proj(s, i, x) => expr::proj(*s, *i, go(x)),
        Expr::BVar(_) | Expr::FVar(..) | Expr::Sort(_) | Expr::Lit(_) => e.clone(),
    }
}

// Kernel/Inductives/Positivity.lean nestPhs
pub fn nest_phs(n: Nat) -> Vec<Expr> {
    (0..n).map(|i| expr::fvar(i, expr::sort0())).collect()
}

// Kernel/Inductives/Positivity.lean nestCanonSub
pub fn nest_canon_sub(
    names: &[Name],
    us: &[Level],
    n: Nat,
) -> impl Fn(Name, &[Level]) -> Option<Expr> {
    let names = names.to_vec();
    let us = us.to_vec();
    move |c, v| {
        if v == us.as_slice() {
            names
                .iter()
                .position(|x| *x == c)
                .map(|m| expr::fvar(add(n, len(m)), expr::sort0()))
        } else {
            None
        }
    }
}

// Kernel/Inductives/Positivity.lean nestCanonCrest
pub fn nest_canon_crest(names: &[Name], us: &[Level], n: Nat, cty: &Expr) -> Option<Expr> {
    let sub = nest_canon_sub(names, us, n);
    expr::inst_pis_with(&nest_phs(n), cty).map(|e| replace_apps(&sub, 0, n, &e))
}

// Kernel/Inductives/Positivity.lean nestKeyMap
pub fn nest_key_map(ds: &[Expr], holes: &[Expr], i: Nat) -> Option<Expr> {
    if i < len(ds.len()) {
        crate::get(ds, i).cloned()
    } else {
        crate::get(holes, crate::sub(i, len(ds.len()))).cloned()
    }
}

// Kernel/Inductives/Positivity.lean nestCrest
pub fn nest_crest(
    names: &[Name],
    us: &[Level],
    ds: &[Expr],
    holes: &[Expr],
    cty: &Expr,
) -> Option<Expr> {
    nest_canon_crest(names, us, len(ds.len()), cty)
        .map(|e| expr::replace_fvars(&|i| nest_key_map(ds, holes, i), &e))
}

// Kernel/Inductives/Positivity.lean nestResHead
pub fn nest_res_head(e: &Expr) -> bool {
    matches!(expr::get_app_fn(e), Expr::FVar(..))
}

// Kernel/Inductives/Positivity.lean nestCtorNf
#[allow(clippy::too_many_arguments)] // the source's signature
pub fn nest_ctor_nf(
    ctx: &NestCtx,
    prog: &[NestHole],
    hi: Nat,
    us: &[Level],
    ds: &[Expr],
    cv: &ConstantVal,
    nds: &[Expr],
    cur: &Expr,
) -> NestCtorNf {
    let img = |i| nest_hole_img(ctx, prog, i);
    NestCtorNf {
        ctor: cv.name,
        lvls: us.to_vec(),
        ds: ds.iter().map(|x| expr::replace_fvars(&img, x)).collect(),
        ty: expr::replace_fvars(&img, &expr::close_telescope(nds, hi, cur)),
    }
}

// Kernel/Inductives/Positivity.lean nestBlockOf
pub fn nest_block_of(ctx: &NestCtx, c: Name) -> Vec<Name> {
    match (ctx.find)(c) {
        Some(ConstantInfo::IndInfo(_, caps)) => caps.all,
        _ => vec![],
    }
}

// Kernel/Inductives/Positivity.lean nestFrameMates
pub fn nest_frame_mates(ctx: &NestCtx, c: Name) -> Vec<Name> {
    erase_dups(&nest_block_of(ctx, c))
        .into_iter()
        .filter(|n| *n != c)
        .collect()
}

/// Lean's `List.eraseDups`: the first occurrence of each element, in order.
pub fn erase_dups<T: PartialEq + Clone>(xs: &[T]) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for x in xs {
        if !out.contains(x) {
            out.push(x.clone());
        }
    }
    out
}

// Kernel/Inductives/Positivity.lean nestWalkStack
pub fn nest_walk_stack(ctx: &NestCtx, prog: &[NestHole], ds: &[Expr]) -> Vec<NestHole> {
    if ds.iter().all(|x| expr::fvar_b(x) <= hi_at(ctx, 0)) {
        vec![]
    } else {
        prog.to_vec()
    }
}

// Kernel/Inductives/Positivity.lean nestHoles
pub fn nest_holes(ctx: &NestCtx) -> Option<Vec<Expr>> {
    (0..ctx.names.len())
        .map(|mm| match ctx.formers.get(mm) {
            Some(cv) => expr::inst_pis_with(&ctx.params, &cv.ty)
                .map(|ty| expr::fvar(add(ctx.n_p, len(mm)), ty)),
            None => None,
        })
        .collect()
}

// Kernel/Inductives/Positivity.lean nestRootCanon
pub fn nest_root_canon(ctx: &NestCtx, cv: &ConstantVal) -> Option<Expr> {
    let lps = lps_levels(ctx);
    nest_canon_crest(
        &ctx.names,
        &lps,
        ctx.n_p,
        &expr::instantiate_level_params(&cv.level_params, &lps, &cv.ty),
    )
}

// Kernel/Inductives/Positivity.lean Expr.piDomsOcc
pub fn pi_doms_occ(names: &[Name], lo: Nat, hi: Nat, n: Nat, e: &Expr) -> bool {
    match (n, e) {
        (0, _) => false,
        (n, Expr::ForallE(d, b)) => {
            expr::nest_occ(names, lo, hi, d) || pi_doms_occ(names, lo, hi, crate::sub(n, 1), b)
        }
        _ => false,
    }
}

// Kernel/Inductives/Positivity.lean nestUniformOk
pub fn nest_uniform_ok(ctx: &NestCtx, cv: &ConstantVal) -> bool {
    !pi_doms_occ(&ctx.names, ctx.n_p, hi_at(ctx, 0), ctx.n_p, &cv.ty)
        && match nest_root_canon(ctx, cv) {
            Some(crest) => !expr::nest_occ(&ctx.names, 0, 0, &crest),
            None => false,
        }
}

// Kernel/Inductives/Positivity.lean nestSeedOf
pub fn nest_seed_of(
    ctx: &NestCtx,
    holes: &[Expr],
    i: Name,
    us: &[Level],
    ds: &[Expr],
    n_pc: Nat,
) -> (NestKey, Nat) {
    let sub = nest_canon_sub(&ctx.names, &lps_levels(ctx), ctx.n_p);
    let key_map = |j| nest_key_map(&ctx.params, holes, j);
    let ds = ds
        .iter()
        .map(|x| expr::replace_fvars(&key_map, &replace_apps(&sub, 0, ctx.n_p, x)))
        .collect();
    (
        NestKey {
            cname: i,
            lvls: us.to_vec(),
            ds,
        },
        n_pc,
    )
}

// Verify/Inductives/PosDeriv.lean grpNews
pub fn grp_news(us: &[Level], ds: &[Expr], hi: Nat, grp: &[(Name, Expr)]) -> Vec<NestHole> {
    grp.iter()
        .map(|(c, ty)| NestHole {
            key: NestKey {
                cname: *c,
                lvls: us.to_vec(),
                ds: ds.to_vec(),
            },
            base: hi,
            n_idx: len(expr::pi_binders(ty).0.len()),
        })
        .collect()
}

// Verify/Inductives/PosDeriv.lean grpHoles
pub fn grp_holes(hi: Nat, grp: &[(Name, Expr)]) -> Vec<Expr> {
    grp.iter()
        .enumerate()
        .map(|(i, (_, ty))| expr::fvar(add(hi, len(i)), ty.clone()))
        .collect()
}

// Complete/PosDerivComplete.lean grpKeys
pub fn grp_keys(us: &[Level], ds: &[Expr], grp: &[(Name, Expr)]) -> Vec<NestKey> {
    grp.iter()
        .map(|(c, _)| NestKey {
            cname: *c,
            lvls: us.to_vec(),
            ds: ds.to_vec(),
        })
        .collect()
}

// Verify/Inductives/PosDeriv.lean groupCtors
pub fn group_ctors(ctx: &NestCtx, n_pc: Nat, cs: &[Name]) -> Option<Vec<(ConstantVal, Nat)>> {
    match cs.split_first() {
        None => Some(vec![]),
        Some((c, cs)) => match nest_container(ctx, *c) {
            Some((n_p2, l)) => {
                if n_p2 == n_pc || l.is_empty() {
                    group_ctors(ctx, n_pc, cs).map(|rest| {
                        let mut out = l;
                        out.extend(rest);
                        out
                    })
                } else {
                    None
                }
            }
            None => None,
        },
    }
}

// Verify/Inductives/PosDeriv.lean ProgScoped (decided with `wscopedB`, `WScoped`'s Bool form)
pub fn prog_scoped(ctx: &NestCtx, prog: &[NestHole]) -> bool {
    let d = hi_at(ctx, len(prog.len()));
    prog.iter()
        .rev()
        .all(|hk| hk.key.ds.iter().all(|x| expr::wscoped_b(d, x)))
}

/// The lookup of an environment, as a `NestCtx`'s `find?` field.
pub fn env_find(env: &FEnv) -> Find {
    let env = env.clone();
    Rc::new(move |n| env.find(n))
}

// Kernel/Inductives/RecCheck.lean targetCtorsOf
pub fn target_ctors_of(fe: &FEnv, i: Name) -> Option<(Nat, Vec<(ConstantVal, Nat)>)> {
    let ctx = NestCtx {
        names: vec![],
        lps: vec![],
        n_p: 0,
        n_idxs: vec![],
        params: vec![],
        sort: Level::Zero,
        find: env_find(fe),
        formers: vec![],
    };
    nest_container(&ctx, i)
}
