//! The positivity walk, the root frame and the seeds
//! (`fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean`, `NestedPublicWalk.lean` `InstLit`,
//! `FieldSortOk`) and the literal occurrence sites (`NestedPublicSites.lean`).

use super::infer::{infer_at, spine_at, InferAt, SpineAt};
use super::norm::{head_normal, normal_at, HeadNormal, NormalAt};
use super::select::{is_string_name, RowSelectAt};
use super::{need, At, Check};
use crate::classes::BlockShape;
use crate::env::{ConstantInfo, ConstantVal};
use crate::expr::{self, Expr};
use crate::level::{self, Level};
use crate::positivity::{
    self as pos, NestCtorNf, NestCtx, NestFieldKind, NestHole, NestKey, PosJR,
};
use crate::premise::PremiseId;
use crate::{count, get, len, Name, Nat, ANONYMOUS};

// ConLeche/Verify/Shift.lean Expr.WScoped
pub fn wscoped(d: Nat, e: &Expr) -> bool {
    match e {
        Expr::FVar(i, ty) => *i < d && wscoped(*i, ty),
        Expr::App(f, a) => wscoped(d, f) && wscoped(d, a),
        Expr::Lam(t, b) | Expr::ForallE(t, b) => wscoped(d, t) && wscoped(d, b),
        Expr::LetE(t, v, b) => wscoped(d, t) && wscoped(d, v) && wscoped(d, b),
        Expr::Proj(_, _, x) => wscoped(d, x),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => true,
    }
}

// ConLeche/Verify/Inductives/PosDeriv.lean ProgScoped
pub fn prog_scoped(ctx: &NestCtx, prog: &[NestHole]) -> bool {
    let hi = pos::hi_at(ctx, len(prog.len()));
    prog.iter().all(|h| h.key.ds.iter().all(|x| wscoped(hi, x)))
}

// fv/Spec/Rules/Families/NestedPublicWalk.lean InstLit
pub fn inst_lit(ctx: &NestCtx, hi: Nat, key: &NestKey, n_i: Nat, cty: &Expr) -> Check {
    const J: &str = "InstLit";
    let Some(ConstantInfo::IndInfo(cv, _)) = (ctx.find)(key.cname) else {
        return need(false, J, "", "stored");
    };
    need(key.lvls.len() == cv.level_params.len(), J, "", "arity")?;
    need(!expr::former_def_headed(&cv), J, "", "literal")?;
    need(
        expr::strip_pis(len(key.ds.len()), &cv.ty).is_some(),
        J,
        "",
        "strip",
    )?;
    need(
        expr::inst_pis_with(
            &key.ds,
            &expr::instantiate_level_params(&cv.level_params, &key.lvls, &cv.ty),
        )
        .as_ref()
            == Some(cty),
        J,
        "",
        "inst",
    )?;
    let (bs, res) = expr::pi_binders(cty);
    let Expr::Sort(s) = res else {
        return need(false, J, "", "sort");
    };
    need(
        !bs.iter()
            .any(|b| expr::nest_occ(&ctx.names, ctx.n_p, hi, b)),
        J,
        "",
        "binders",
    )?;
    need(level::is_equiv(&s, &ctx.sort) == Some(true), J, "", "level")?;
    need(n_i == len(bs.len()), J, "", "count")
}

// fv/Spec/Rules/Families/NestedPublicWalk.lean FieldSortOk
pub fn field_sort_ok(
    is_prop: bool,
    large: bool,
    s: &Level,
    idx_args: &[Expr],
    fv: &Expr,
    u: &Level,
) -> Check {
    const J: &str = "FieldSortOk";
    if !is_prop {
        need(level::leq(u, s) == Some(true), J, "", "leq")?;
    }
    if is_prop && large {
        need(
            level::is_equiv(u, &Level::Zero) == Some(true) || idx_args.contains(fv),
            J,
            "",
            "propLarge",
        )?;
    }
    Ok(())
}

/// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean FieldsAt: per field, its sort and the
/// inference of its type.
pub type FieldsAt = Vec<(Level, InferAt)>;

// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean FieldsAt
#[allow(clippy::too_many_arguments)]
pub fn fields_at(
    at: At,
    is_prop: bool,
    large: bool,
    s: &Level,
    n_p: Nat,
    fvs: &[Expr],
    idx_args: &[Expr],
    t: &FieldsAt,
) -> Check {
    need(t.len() == fvs.len(), "FieldsAt", "", "fields")?;
    for (k, (fv, (u, inf))) in fvs.iter().zip(t).enumerate() {
        infer_at(
            at,
            n_p + len(k),
            &expr::fvar_type_d(fv),
            &Expr::Sort(u.clone()),
            inf,
        )?;
        field_sort_ok(is_prop, large, s, idx_args, fv, u)?;
    }
    Ok(())
}

// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean KeyAt (the spine's derivation)
#[allow(clippy::too_many_arguments)]
pub fn key_at(
    at: At,
    ctx: &NestCtx,
    d: Nat,
    c: Name,
    us: &[Level],
    ds: &[Expr],
    t: &SpineAt,
) -> Check {
    const J: &str = "KeyAt";
    let Some(ConstantInfo::IndInfo(cv, _)) = (ctx.find)(c) else {
        return need(false, J, "", "stored");
    };
    need(us.len() == cv.level_params.len(), J, "", "arity")?;
    need(!expr::former_def_headed(&cv), J, "", "literal")?;
    spine_at(
        at,
        d,
        &expr::instantiate_level_params(&cv.level_params, us, &cv.ty),
        ds,
        t,
    )
}

/// How a container field is literal (`WalkAt.cont` `literal`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ContLiteral {
    /// `e.getAppFn = const c us`.
    Head,
    /// `act = []` and `e = letE ty v (bvar 0)` with `v.getAppFn = const c us`.
    Let,
}

/// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean WalkAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum WalkAt {
    Const {
        w: Expr,
        hw: NormalAt,
    },
    Pi {
        m: Nat,
        nb: Expr,
        hw: HeadNormal,
        hb: Box<WalkAt>,
    },
    Hole {
        w: Expr,
        hw: HeadNormal,
    },
    FrameHole {
        w: Expr,
        hw: HeadNormal,
    },
    Cont {
        m: Nat,
        w: Expr,
        n_i: Nat,
        cty: Expr,
        grp: Vec<(Name, Expr)>,
        literal: ContLiteral,
        hw: HeadNormal,
        hfr: Box<WalkAt>,
    },
    Frame {
        m: Nat,
        /// Per group entry, its `nI` (`hinst`) and its key's spine (`hkty`).
        entries: Vec<(Nat, SpineAt)>,
        hwalk: Box<WalkAt>,
    },
    CtorsNil,
    CtorsCons {
        m1: Nat,
        m2: Nat,
        sv: Level,
        ks: Vec<NestFieldKind>,
        nds: Vec<Expr>,
        cur: Expr,
        hty: InferAt,
        hrow: RowSelectAt,
        htele: Box<WalkAt>,
        hrest: Box<WalkAt>,
    },
    TeleNil,
    TeleCons {
        m1: Nat,
        m3: Nat,
        ha: Box<WalkAt>,
        hb: Box<WalkAt>,
    },
}

/// The walk's fixed parameters: the stage judgments' bundle, the row predicate `P` and the
/// positivity context.
pub struct Walk<'a> {
    pub at: At<'a>,
    pub rows: &'a dyn Fn(&NestCtorNf, &RowSelectAt) -> Check,
    pub ctx: &'a NestCtx,
}

const J: &str = "WalkAt";

fn occ(ctx: &NestCtx, hi: Nat, e: &Expr) -> bool {
    expr::nest_occ(&ctx.names, ctx.n_p, hi, e)
}

fn take(xs: &[Expr], n: Nat) -> Vec<Expr> {
    xs[..xs.len().min(count(n))].to_vec()
}

fn drop(xs: &[Expr], n: Nat) -> Vec<Expr> {
    xs[xs.len().min(count(n))..].to_vec()
}

fn head_name(grp: &[(Name, Expr)]) -> Name {
    grp.first().map(|p| p.0).unwrap_or(ANONYMOUS)
}

impl Walk<'_> {
    // fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean WalkAt
    pub fn check(&self, n: Nat, j: &PosJR, t: &WalkAt) -> Check {
        let ctx = self.ctx;
        match (t, j) {
            (WalkAt::Const { w, hw }, PosJR::Field { prog, e, k, nf, .. }) => {
                need(n >= 1, J, "const", "conclusion")?;
                let hi = pos::hi_at(ctx, len(prog.len()));
                need(*k == NestFieldKind::Ordinary, J, "const", "conclusion")?;
                let rec = if occ(ctx, hi, e) { w } else { e };
                need(nf == rec, J, "const", "conclusion")?;
                normal_at(self.at, e, w, hw)?;
                need(!occ(ctx, hi, w), J, "const", "hocc")
            }
            (
                WalkAt::Pi { m, nb, hw, hb },
                PosJR::Field {
                    act,
                    prog,
                    dep,
                    kb,
                    e,
                    k,
                    nf,
                },
            ) => {
                let Expr::ForallE(a, b) = e else {
                    return need(false, J, "pi", "literal");
                };
                let hi = pos::hi_at(ctx, len(prog.len()));
                need(
                    *nf == expr::pi((**a).clone(), expr::abstract1(nb, *dep, 0)),
                    J,
                    "pi",
                    "conclusion",
                )?;
                head_normal(self.at.stage, self.at.ps, e, e, hw)?;
                need(occ(ctx, hi, e), J, "pi", "hocc")?;
                need(!occ(ctx, hi, a), J, "pi", "ha")?;
                need(*m < n, J, "pi", "hm")?;
                let inner = PosJR::Field {
                    act: act.clone(),
                    prog: prog.clone(),
                    dep: dep + 1,
                    kb: kb + 1,
                    e: expr::instantiate1(b, &expr::fvar(*dep, (**a).clone()), 0),
                    k: k.clone(),
                    nf: nb.clone(),
                };
                self.check(*m, &inner, hb)
            }
            (
                WalkAt::Hole { w, hw },
                PosJR::Field {
                    prog, kb, e, k, nf, ..
                },
            ) => {
                need(n >= 1, J, "hole", "conclusion")?;
                need(nf == w, J, "hole", "conclusion")?;
                let hi = pos::hi_at(ctx, len(prog.len()));
                head_normal(self.at.stage, self.at.ps, e, w, hw)?;
                need(occ(ctx, hi, w), J, "hole", "hocc")?;
                let Expr::FVar(i, _) = expr::get_app_fn(w) else {
                    return need(false, J, "hole", "hfn");
                };
                let i = *i;
                need(ctx.n_p <= i, J, "hole", "hlo")?;
                need(i < pos::hi_at(ctx, 0), J, "hole", "hhi")?;
                let kind = if *kb == 0 {
                    NestFieldKind::Recursive(i - ctx.n_p)
                } else {
                    NestFieldKind::Reflexive(i - ctx.n_p)
                };
                need(*k == kind, J, "hole", "conclusion")?;
                let args = expr::get_app_args(w);
                let n_idx = get(&ctx.n_idxs, i - ctx.n_p).copied().unwrap_or(0);
                need(len(args.len()) == n_idx, J, "hole", "hlen")?;
                need(args.iter().all(|x| !occ(ctx, hi, x)), J, "hole", "hfree")
            }
            (WalkAt::FrameHole { w, hw }, PosJR::Field { prog, e, k, nf, .. }) => {
                need(n >= 1, J, "frameHole", "conclusion")?;
                need(
                    *k == NestFieldKind::InProgress && nf == w,
                    J,
                    "frameHole",
                    "conclusion",
                )?;
                let hi = pos::hi_at(ctx, len(prog.len()));
                head_normal(self.at.stage, self.at.ps, e, w, hw)?;
                need(occ(ctx, hi, w), J, "frameHole", "hocc")?;
                let Expr::FVar(i, _) = expr::get_app_fn(w) else {
                    return need(false, J, "frameHole", "hfn");
                };
                let i = *i;
                let h0 = pos::hi_at(ctx, 0);
                need(h0 <= i, J, "frameHole", "hlo")?;
                need(i < hi, J, "frameHole", "hhi")?;
                let rev: Vec<&NestHole> = prog.iter().rev().collect();
                let h = get(&rev, i - h0).ok_or(PremiseId::J(J, "frameHole", "hk"))?;
                let args = expr::get_app_args(w);
                need(
                    args.iter().all(|x| !occ(ctx, hi, x)),
                    J,
                    "frameHole",
                    "hfree",
                )?;
                need(len(args.len()) == h.n_idx, J, "frameHole", "har")
            }
            (
                WalkAt::Cont {
                    m,
                    w,
                    n_i,
                    cty,
                    grp,
                    literal,
                    hw,
                    hfr,
                },
                PosJR::Field {
                    act,
                    prog,
                    kb,
                    e,
                    k,
                    nf,
                    ..
                },
            ) => {
                need(
                    *k == NestFieldKind::Nested(*kb != 0) && nf == w,
                    J,
                    "cont",
                    "conclusion",
                )?;
                let hi = pos::hi_at(ctx, len(prog.len()));
                let Expr::Const(c, us) = expr::get_app_fn(w) else {
                    return need(false, J, "cont", "hfn");
                };
                let lit_head = |x: &Expr| matches!(expr::get_app_fn(x), Expr::Const(c2, us2) if c2 == c && us2 == us);
                let lit = match literal {
                    ContLiteral::Head => lit_head(e),
                    ContLiteral::Let => {
                        act.is_empty()
                            && matches!(e, Expr::LetE(_, v, b) if **b == Expr::BVar(0) && lit_head(v))
                    }
                };
                need(lit, J, "cont", "literal")?;
                head_normal(self.at.stage, self.at.ps, e, w, hw)?;
                need(occ(ctx, hi, w), J, "cont", "hocc")?;
                need(!ctx.names.contains(c), J, "cont", "hnm")?;
                let (n_pc, _) =
                    pos::nest_container(ctx, *c).ok_or(PremiseId::J(J, "cont", "hC"))?;
                let args = expr::get_app_args(w);
                need(len(args.len()) == n_pc + n_i, J, "cont", "hlen")?;
                need(!is_string_name(*c), J, "cont", "hquot")?;
                need(
                    drop(&args, n_pc).iter().all(|x| !occ(ctx, hi, x)),
                    J,
                    "cont",
                    "hidx",
                )?;
                let ds = take(&args, n_pc);
                need(
                    ds.iter()
                        .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= hi),
                    J,
                    "cont",
                    "hds",
                )?;
                need(ds.iter().all(|x| wscoped(hi, x)), J, "cont", "hdsw")?;
                need(prog_scoped(ctx, prog), J, "cont", "hsc")?;
                let key = NestKey {
                    cname: *c,
                    lvls: us.clone(),
                    ds: ds.clone(),
                };
                inst_lit(ctx, hi, &key, *n_i, cty)?;
                need(!act.contains(&key), J, "cont", "hact")?;
                need(head_name(grp) == *c, J, "cont", "hhead")?;
                need(*m < n, J, "cont", "hm")?;
                let frame = PosJR::Frame {
                    act: act.clone(),
                    prog: pos::nest_walk_stack(ctx, prog, &ds),
                    us: us.clone(),
                    ds,
                    grp: grp.clone(),
                };
                self.check(*m, &frame, hfr)
            }
            (
                WalkAt::Frame { m, entries, hwalk },
                PosJR::Frame {
                    act,
                    prog,
                    us,
                    ds,
                    grp,
                },
            ) => {
                const R: &str = "frame";
                let hi = pos::hi_at(ctx, len(prog.len()));
                need(!grp.is_empty(), J, R, "hne")?;
                let head = head_name(grp);
                need(
                    !ctx.names.contains(&head) && !is_string_name(head),
                    J,
                    R,
                    "hhd",
                )?;
                need(
                    matches!(pos::nest_container(ctx, head), Some((np, _)) if np == len(ds.len())),
                    J,
                    R,
                    "hhdC",
                )?;
                let names: Vec<Name> = grp.iter().map(|p| p.0).collect();
                need(
                    names
                        .iter()
                        .enumerate()
                        .all(|(i, x)| !names[..i].contains(x)),
                    J,
                    R,
                    "hnd",
                )?;
                need(entries.len() == grp.len(), J, R, "hinst")?;
                for ((name, cty), (n_i, _)) in grp.iter().zip(entries) {
                    let key = NestKey {
                        cname: *name,
                        lvls: us.clone(),
                        ds: ds.clone(),
                    };
                    inst_lit(ctx, hi, &key, *n_i, cty)?;
                }
                let block = pos::nest_block_of(ctx, head);
                need(
                    grp.iter().skip(1).all(|p| block.contains(&p.0)),
                    J,
                    R,
                    "hblk",
                )?;
                let mut expected = vec![head];
                expected.extend(pos::nest_frame_mates(ctx, head));
                need(names == expected, J, R, "hgrp")?;
                let ctors = pos::group_ctors(ctx, len(ds.len()), &names)
                    .ok_or(PremiseId::J(J, R, "hctors"))?;
                for ((name, _), (_, spine)) in grp.iter().zip(entries) {
                    key_at(self.at, ctx, hi, *name, us, ds, spine)?;
                }
                need(*m <= n, J, R, "hm")?;
                let mut keys = pos::grp_keys(us, ds, grp);
                keys.extend(act.iter().cloned());
                let mut news: Vec<NestHole> =
                    pos::grp_news(us, ds, hi, grp).into_iter().rev().collect();
                news.extend(prog.iter().cloned());
                let inner = PosJR::Ctors {
                    act: keys,
                    prog: news,
                    hi: hi + len(grp.len()),
                    us: us.clone(),
                    ds: ds.clone(),
                    names,
                    holes: pos::grp_holes(hi, grp),
                    cs: ctors,
                };
                self.check(*m, &inner, hwalk)
            }
            (WalkAt::CtorsNil, PosJR::Ctors { cs, .. }) => {
                need(cs.is_empty(), J, "ctorsNil", "conclusion")
            }
            (
                WalkAt::CtorsCons {
                    m1,
                    m2,
                    sv,
                    ks,
                    nds,
                    cur,
                    hty,
                    hrow,
                    htele,
                    hrest,
                },
                PosJR::Ctors {
                    act,
                    prog,
                    hi,
                    us,
                    ds,
                    names,
                    holes,
                    cs,
                },
            ) => {
                const R: &str = "ctorsCons";
                let Some(((cv, n_f), rest)) = cs.split_first() else {
                    return need(false, J, R, "conclusion");
                };
                need(level::name_nodup(&cv.level_params), J, R, "hnd")?;
                let crest = pos::nest_crest(
                    names,
                    us,
                    ds,
                    holes,
                    &expr::instantiate_level_params(&cv.level_params, us, &cv.ty),
                )
                .ok_or(PremiseId::J(J, R, "hcrest"))?;
                infer_at(self.at, *hi, &crest, &Expr::Sort(sv.clone()), hty)?;
                let row = pos::nest_ctor_nf(ctx, prog, *hi, us, ds, cv, nds, cur);
                (self.rows)(&row, hrow)?;
                need(*m1 <= n, J, R, "hm₁")?;
                let tele = PosJR::Tele {
                    act: act.clone(),
                    prog: prog.clone(),
                    base: *hi,
                    n_f: *n_f,
                    j: 0,
                    cur: crest,
                    ks: ks.clone(),
                    nds: nds.clone(),
                    res: cur.clone(),
                };
                self.check(*m1, &tele, htele)?;
                let closed = expr::close_telescope(nds, *hi, cur);
                let u4 = (0..*n_f).any(|i| {
                    get(ks, i).cloned().unwrap_or(NestFieldKind::Ordinary)
                        != NestFieldKind::Ordinary
                        && expr::struct_used_later(&closed, 0, i)
                });
                need(!u4, J, R, "hu4")?;
                need(pos::nest_res_head(cur), J, R, "hres")?;
                need(
                    expr::get_app_args(cur)
                        .iter()
                        .all(|x| !expr::nest_occ(&ctx.names, ctx.n_p, *hi, x)),
                    J,
                    R,
                    "hidx",
                )?;
                need(*m2 <= n, J, R, "hm₂")?;
                let inner = PosJR::Ctors {
                    act: act.clone(),
                    prog: prog.clone(),
                    hi: *hi,
                    us: us.clone(),
                    ds: ds.clone(),
                    names: names.clone(),
                    holes: holes.clone(),
                    cs: rest.to_vec(),
                };
                self.check(*m2, &inner, hrest)
            }
            (
                WalkAt::TeleNil,
                PosJR::Tele {
                    n_f,
                    cur,
                    ks,
                    nds,
                    res,
                    ..
                },
            ) => need(
                *n_f == 0 && ks.is_empty() && nds.is_empty() && cur == res,
                J,
                "teleNil",
                "conclusion",
            ),
            (
                WalkAt::TeleCons { m1, m3, ha, hb },
                PosJR::Tele {
                    act,
                    prog,
                    base,
                    n_f,
                    j,
                    cur,
                    ks,
                    nds,
                    res,
                },
            ) => {
                const R: &str = "teleCons";
                let (Expr::ForallE(a, b), Some((k, ks2)), Some((nd, nds2))) =
                    (cur, ks.split_first(), nds.split_first())
                else {
                    return need(false, J, R, "conclusion");
                };
                need(*n_f >= 1, J, R, "conclusion")?;
                need(*m1 <= n, J, R, "hm₁")?;
                let field = PosJR::Field {
                    act: act.clone(),
                    prog: prog.clone(),
                    dep: base + j,
                    kb: 0,
                    e: (**a).clone(),
                    k: k.clone(),
                    nf: nd.clone(),
                };
                self.check(*m1, &field, ha)?;
                need(*m3 <= n, J, R, "hm₃")?;
                let next = PosJR::Tele {
                    act: act.clone(),
                    prog: prog.clone(),
                    base: *base,
                    n_f: n_f - 1,
                    j: j + 1,
                    cur: expr::instantiate1(b, &expr::fvar(base + j, (**a).clone()), 0),
                    ks: ks2.to_vec(),
                    nds: nds2.to_vec(),
                    res: res.clone(),
                };
                self.check(*m3, &next, hb)
            }
            (t, _) => need(false, J, walk_rule(t), "conclusion"),
        }
    }
}

fn walk_rule(t: &WalkAt) -> &'static str {
    match t {
        WalkAt::Const { .. } => "const",
        WalkAt::Pi { .. } => "pi",
        WalkAt::Hole { .. } => "hole",
        WalkAt::FrameHole { .. } => "frameHole",
        WalkAt::Cont { .. } => "cont",
        WalkAt::Frame { .. } => "frame",
        WalkAt::CtorsNil => "ctorsNil",
        WalkAt::CtorsCons { .. } => "ctorsCons",
        WalkAt::TeleNil => "teleNil",
        WalkAt::TeleCons { .. } => "teleCons",
    }
}

fn lps_levels(ctx: &NestCtx) -> Vec<Level> {
    ctx.lps.iter().map(|n| Level::Param(*n)).collect()
}

// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean AbsCtorAt
pub fn abs_ctor_at(
    at: At,
    ctx: &NestCtx,
    c: &(ConstantVal, Nat),
    nf: &Expr,
    t: &FieldsAt,
) -> Check {
    const R: &str = "AbsCtorAt";
    need(
        expr::all_level_params_defined(&ctx.lps, nf),
        R,
        "",
        "levels",
    )?;
    let h0 = pos::hi_at(ctx, 0);
    let (xs, _) = expr::open_pis_at_fvars(c.1, nf, h0).ok_or(PremiseId::J(R, "", "opened"))?;
    let is_prop = level::is_equiv(&ctx.sort, &Level::Zero) == Some(true);
    fields_at(at, is_prop, false, &ctx.sort, h0, &xs, &[], t)
}

/// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean RootTeleAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RootTeleAt {
    pub m: Nat,
    pub ks: Vec<NestFieldKind>,
    pub nds: Vec<Expr>,
    pub cur: Expr,
    pub walk: WalkAt,
    pub fields: FieldsAt,
}

// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean RootTeleAt
pub fn root_tele_at(w: &Walk, holes: &[Expr], ctor: &(ConstantVal, Nat), t: &RootTeleAt) -> Check {
    let ctx = w.ctx;
    let lps = lps_levels(ctx);
    let crest = pos::nest_crest(
        &ctx.names,
        &lps,
        &ctx.params,
        holes,
        &expr::instantiate_level_params(&ctor.0.level_params, &lps, &ctor.0.ty),
    )
    .ok_or(PremiseId::J("RootTeleAt", "", "crest"))?;
    let h0 = pos::hi_at(ctx, 0);
    let tele = PosJR::Tele {
        act: vec![],
        prog: vec![],
        base: h0,
        n_f: ctor.1,
        j: 0,
        cur: crest,
        ks: t.ks.clone(),
        nds: t.nds.clone(),
        res: t.cur.clone(),
    };
    w.check(t.m, &tele, &t.walk)?;
    abs_ctor_at(
        w.at,
        ctx,
        ctor,
        &expr::close_telescope(&t.nds, h0, &t.cur),
        &t.fields,
    )
}

/// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean RootCertAt: per member, the fuel and walk
/// of its constructors, and per constructor its root telescope.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RootCertAt {
    pub walks: Vec<(Nat, WalkAt)>,
    pub fields: Vec<Vec<RootTeleAt>>,
}

// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean RootCertAt
pub fn root_cert_at(
    w: &Walk,
    p: &BlockShape,
    params: &[Expr],
    holes: &[Expr],
    t: &RootCertAt,
) -> Check {
    let seen = super::observe::Seen::Root {
        at: w.at,
        ctx: w.ctx,
        p,
        params,
        holes,
        t,
    };
    super::observe::judge_open(seen, || root_cert_at_go(w, p, params, holes, t))
}

fn root_cert_at_go(
    w: &Walk,
    p: &BlockShape,
    params: &[Expr],
    holes: &[Expr],
    t: &RootCertAt,
) -> Check {
    const R: &str = "RootCertAt";
    let ctx = w.ctx;
    let head = p
        .formers()
        .first()
        .cloned()
        .ok_or(PremiseId::J(R, "", "head"))?;
    need(
        matches!(expr::open_pis_at_fvars(p.n_p, &head.ty, 0), Some((ps, _)) if ps == params),
        R,
        "",
        "head",
    )?;
    need(
        pos::nest_holes(ctx).as_deref() == Some(holes),
        R,
        "",
        "holesRead",
    )?;
    let ctor_lists: Vec<&Vec<(ConstantVal, Nat)>> = p.members.iter().map(|m| &m.ctors).collect();
    for cs in &ctor_lists {
        for c in cs.iter() {
            need(pos::nest_uniform_ok(ctx, &c.0), R, "", "uniform")?;
        }
    }
    need(t.walks.len() == ctor_lists.len(), R, "", "walk")?;
    let lps: Vec<Level> = p.lps().into_iter().map(Level::Param).collect();
    let names = p.member_names();
    for (cs, (n, walk)) in ctor_lists.iter().zip(&t.walks) {
        for x in cs.iter() {
            let inst = expr::instantiate_level_params(&x.0.level_params, &lps, &x.0.ty);
            if let Some(crest) = pos::nest_crest(&names, &lps, params, holes, &inst) {
                need(*n <= expr::whnf_walk_fuel(&crest), R, "", "walk")?;
            }
        }
        let j = PosJR::Ctors {
            act: vec![],
            prog: vec![],
            hi: pos::hi_at(ctx, 0),
            us: lps.clone(),
            ds: params.to_vec(),
            names: names.clone(),
            holes: holes.to_vec(),
            cs: (*cs).clone(),
        };
        w.check(*n, &j, walk)?;
    }
    need(t.fields.len() == ctor_lists.len(), R, "", "fields")?;
    for (cs, ts) in ctor_lists.iter().zip(&t.fields) {
        need(ts.len() == cs.len(), R, "", "fields")?;
        for (c, rt) in cs.iter().zip(ts) {
            root_tele_at(w, holes, c, rt)?;
        }
    }
    Ok(())
}

/// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean SeedCertAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SeedCertAt {
    pub n_i: Nat,
    pub cty: Expr,
    pub n: Nat,
    pub grp: Vec<(Name, Expr)>,
    pub walk: WalkAt,
}

// fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean SeedCertAt
pub fn seed_cert_at(w: &Walk, s: &(NestKey, Nat), t: &SeedCertAt) -> Check {
    let seen = super::observe::Seen::Seed {
        at: w.at,
        ctx: w.ctx,
        s,
        t,
    };
    super::observe::judge_open(seen, || seed_cert_at_go(w, s, t))
}

fn seed_cert_at_go(w: &Walk, s: &(NestKey, Nat), t: &SeedCertAt) -> Check {
    const R: &str = "SeedCertAt";
    let ctx = w.ctx;
    inst_lit(ctx, pos::hi_at(ctx, 0), &s.0, t.n_i, &t.cty)?;
    need(len(s.0.ds.len()) == s.1, R, "", "count")?;
    let j = PosJR::Frame {
        act: vec![],
        prog: vec![],
        us: s.0.lvls.clone(),
        ds: s.0.ds.clone(),
        grp: t.grp.clone(),
    };
    w.check(t.n, &j, &t.walk)?;
    need(head_name(&t.grp) == s.0.cname, R, "", "head")?;
    let bound =
        s.0.ds
            .iter()
            .fold(expr::FUEL_SLACK, |a, d| a.max(expr::whnf_walk_fuel(d)));
    need(t.n <= bound, R, "", "fuel")
}

// fv/Spec/Rules/Families/NestedPublicSites.lean literalSite
pub fn literal_site(ctx: &NestCtx, fuel: Nat, depth: Nat, e: &Expr) -> bool {
    if fuel == 0 {
        return false;
    }
    let h0 = pos::hi_at(ctx, 0);
    if !expr::nest_occ(&ctx.names, ctx.n_p, h0, e) {
        return true;
    }
    let is_ind = |n: Name| matches!((ctx.find)(n), Some(ConstantInfo::IndInfo(..)));
    match e {
        Expr::ForallE(dom, body) => {
            !expr::nest_occ(&ctx.names, ctx.n_p, h0, dom)
                && literal_site(
                    ctx,
                    fuel - 1,
                    depth + 1,
                    &expr::instantiate1(body, &expr::fvar(depth, (**dom).clone()), 0),
                )
        }
        Expr::LetE(_, value, b) if **b == Expr::BVar(0) => {
            matches!(expr::get_app_fn(value), Expr::Const(n, _) if is_ind(*n))
        }
        _ => match expr::get_app_fn(e) {
            Expr::FVar(..) => true,
            Expr::Const(n, _) => is_ind(*n),
            _ => false,
        },
    }
}

// fv/Spec/Rules/Families/NestedPublicSites.lean RootSites (per member constructor, its fuel)
pub fn root_sites(p: &BlockShape, ctx: &NestCtx, holes: &[Expr], fuels: &[Vec<Nat>]) -> Check {
    let seen = super::observe::Seen::Sites {
        p,
        ctx,
        holes,
        fuels,
    };
    super::observe::judge_open(seen, || root_sites_go(p, ctx, holes, fuels))
}

fn root_sites_go(p: &BlockShape, ctx: &NestCtx, holes: &[Expr], fuels: &[Vec<Nat>]) -> Check {
    const R: &str = "RootSites";
    let lps = lps_levels(ctx);
    need(fuels.len() == p.members.len(), R, "", "fuel")?;
    for (m, fs) in p.members.iter().zip(fuels) {
        need(fs.len() == m.ctors.len(), R, "", "fuel")?;
        for (ctor, fuel) in m.ctors.iter().zip(fs) {
            let inst = expr::instantiate_level_params(&ctor.0.level_params, &lps, &ctor.0.ty);
            let crest = pos::nest_crest(&ctx.names, &lps, &ctx.params, holes, &inst)
                .ok_or(PremiseId::J(R, "", "crest"))?;
            let h0 = pos::hi_at(ctx, 0);
            let (fields, _) =
                expr::open_pis_at_fvars(ctor.1, &crest, h0).ok_or(PremiseId::J(R, "", "opened"))?;
            for (i, f) in fields.iter().enumerate() {
                need(
                    literal_site(ctx, *fuel, h0 + len(i), &expr::fvar_type_d(f)),
                    R,
                    "",
                    "literal",
                )?;
            }
        }
    }
    Ok(())
}
