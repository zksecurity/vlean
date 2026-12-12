//! Class majors, key matching, row references and row selection
//! (`fv/Spec/Rules/Families/NestedPublicGenerator.lean`, `NestedPublicSelection.lean`,
//! `NestedPublicWalkedGenerator.lean`).
//!
//! `quotName` and `natZeroName` are string names (`Quot`, `Nat.zero`); every name the encoding
//! produces is a slot (`num`), `motive` or anonymous, so no compared name equals either and the
//! premises `≠ quotName`, `≠ natZeroName` hold.

use super::apart::{apart_at, ApartAt};
use super::{need, At, Check};
use crate::classes::{self, BlockShape, ClassRead, TargetMajor};
use crate::env::{ConstantInfo, ConstantVal, Env, FEnv};
use crate::expr::{self, Expr};
use crate::generator::{self, ClassCtor, ClassField, ClassGen};
use crate::level::{self, Level};
use crate::positivity::{self, NestCtorNf};
use crate::premise::PremiseId;
use crate::{count, get, len, Name, Nat};

/// Whether a mirror name is con-leche's `quotName` or `natZeroName`: never (see the module note).
pub fn is_string_name(_: Name) -> bool {
    false
}

fn get_d<T: Clone + Default>(xs: &[T], i: Nat) -> T {
    get(xs, i).cloned().unwrap_or_default()
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean pubOutsideFormer
pub fn pub_outside_former(fe: &FEnv, i: Name, us: &[Level]) -> Option<(ConstantVal, Expr)> {
    match fe.find(i) {
        Some(ConstantInfo::IndInfo(cv, _)) => {
            if expr::former_def_headed(&cv) {
                None
            } else {
                let t = expr::instantiate_level_params(&cv.level_params, us, &cv.ty);
                Some((cv, t))
            }
        }
        _ => None,
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean pubOutsideIdx
pub fn pub_outside_idx(fe: &FEnv, i: Name, us: &[Level], ds: &[Expr]) -> Option<Nat> {
    let (_, ty) = pub_outside_former(fe, i, us)?;
    let inst = expr::inst_pis_with(ds, &ty)?;
    match expr::pi_binders(&inst) {
        (ibs, Expr::Sort(_)) => Some(len(ibs.len())),
        _ => None,
    }
}

fn find_idx(names: &[Name], i: Name) -> Option<Nat> {
    names.iter().position(|n| *n == i).map(len)
}

fn lps_params(p: &BlockShape) -> Vec<Level> {
    p.lps().into_iter().map(Level::Param).collect()
}

fn take<T: Clone>(xs: &[T], n: Nat) -> Vec<T> {
    xs[..xs.len().min(count(n))].to_vec()
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean pubMajor
pub fn pub_major(
    fe: &FEnv,
    p: &BlockShape,
    pfvs: &[Expr],
    key: &classes::ClassKey,
) -> Option<TargetMajor> {
    match find_idx(&p.member_names(), key.ind) {
        Some(t) => {
            let ms = get(&p.members, t)?;
            if key.lvls == lps_params(p) && take(&key.ds, p.n_p) == take(pfvs, p.n_p) {
                Some(TargetMajor {
                    ind: key.ind,
                    lvls: key.lvls.clone(),
                    ds: take(pfvs, p.n_p),
                    n_pc: p.n_p,
                    n_idx: ms.n_idx,
                    ctors: ms.ctors.clone(),
                    member: Some(t),
                    nfs: vec![],
                    pfvs: pfvs.to_vec(),
                })
            } else {
                None
            }
        }
        None => {
            if is_string_name(key.ind) {
                return None;
            }
            let (n_pc, ctors) = positivity::target_ctors_of(fe, key.ind)?;
            let ds = take(&key.ds, n_pc);
            let scoped = ds
                .iter()
                .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= p.n_p);
            let names = p.member_names();
            let nested = ds.iter().any(|x| expr::nest_occ(&names, 0, 0, x));
            if len(ds.len()) == n_pc && scoped && nested {
                let n_idx = pub_outside_idx(fe, key.ind, &key.lvls, &ds)?;
                Some(TargetMajor {
                    ind: key.ind,
                    lvls: key.lvls.clone(),
                    ds,
                    n_pc,
                    n_idx,
                    ctors,
                    member: None,
                    nfs: vec![],
                    pfvs: pfvs.to_vec(),
                })
            } else {
                None
            }
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean pubFormerTy
pub fn pub_former_ty(fe: &FEnv, p: &BlockShape, m: &TargetMajor) -> Option<Expr> {
    match m.member {
        Some(t) => Some(get_d(&p.formers(), t).ty),
        None => pub_outside_former(fe, m.ind, &m.lvls).map(|x| x.1),
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean pubMajors
pub fn pub_majors(
    fe: &FEnv,
    p: &BlockShape,
    params: &[Expr],
    rd: &ClassRead,
) -> Option<Vec<TargetMajor>> {
    classes::classes(rd)
        .iter()
        .map(|k| {
            let key = classes::class_key_of(p.n_p, params, k).ok()?;
            pub_major(fe, p, params, &key)
        })
        .collect()
}

/// fv/Spec/Rules/Families/NestedPublicGenerator.lean MajorLiteral: the constructor; everything
/// else is read off the key and the block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MajorLiteral {
    Member,
    Outside,
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean MajorLiteral
pub fn major_literal(
    fe: &FEnv,
    p: &BlockShape,
    params: &[Expr],
    key: &classes::ClassKey,
    m: &TargetMajor,
    t: MajorLiteral,
) -> Check {
    const J: &str = "MajorLiteral";
    let names = p.member_names();
    let (i, us, args) = (key.ind, &key.lvls, &key.ds);
    match t {
        MajorLiteral::Member => {
            let t = find_idx(&names, i).ok_or(PremiseId::J(J, "member", "member"))?;
            let ms = get(&p.members, t).ok_or(PremiseId::J(J, "member", "atMember"))?;
            need(*us == lps_params(p), J, "member", "levels")?;
            need(
                take(args, p.n_p) == take(params, p.n_p),
                J,
                "member",
                "parameters",
            )?;
            let expected = TargetMajor {
                ind: i,
                lvls: us.clone(),
                ds: take(params, p.n_p),
                n_pc: p.n_p,
                n_idx: ms.n_idx,
                ctors: ms.ctors.clone(),
                member: Some(t),
                nfs: vec![],
                pfvs: params.to_vec(),
            };
            need(*m == expected, J, "member", "conclusion")
        }
        MajorLiteral::Outside => {
            need(find_idx(&names, i).is_none(), J, "outside", "notMember")?;
            need(!is_string_name(i), J, "outside", "notQuot")?;
            let (np, ctors) = positivity::target_ctors_of(fe, i).ok_or(PremiseId::J(
                J,
                "outside",
                "constructors",
            ))?;
            let ds = take(args, np);
            need(len(ds.len()) == np, J, "outside", "arity")?;
            need(
                ds.iter()
                    .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= p.n_p),
                J,
                "outside",
                "scope",
            )?;
            need(
                ds.iter().any(|x| expr::nest_occ(&names, 0, 0, x)),
                J,
                "outside",
                "nested",
            )?;
            let Some(ConstantInfo::IndInfo(cv, _)) = fe.find(i) else {
                return need(false, J, "outside", "stored");
            };
            need(!expr::former_def_headed(&cv), J, "outside", "literal")?;
            let ty = expr::inst_pis_with(
                &ds,
                &expr::instantiate_level_params(&cv.level_params, us, &cv.ty),
            )
            .ok_or(PremiseId::J(J, "outside", "inst"))?;
            let (bs, res) = expr::pi_binders(&ty);
            let Expr::Sort(s) = res else {
                return need(false, J, "outside", "sort");
            };
            need(
                level::is_equiv(&s, &p.res_sort) == Some(true),
                J,
                "outside",
                "sameLevel",
            )?;
            let expected = TargetMajor {
                ind: i,
                lvls: us.clone(),
                ds,
                n_pc: np,
                n_idx: len(bs.len()),
                ctors,
                member: None,
                nfs: vec![],
                pfvs: params.to_vec(),
            };
            need(*m == expected, J, "outside", "conclusion")
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean stripM
pub fn strip_m(m: &TargetMajor) -> TargetMajor {
    TargetMajor {
        nfs: vec![],
        ..m.clone()
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean AliasPair
pub fn alias_pair(env: &Env, n: Name, c: Name) -> bool {
    let sort_of = |e: &Expr| match e {
        Expr::Sort(s) => Some(s.clone()),
        _ => None,
    };
    let alias = match env.find(n) {
        Some(ConstantInfo::DefnInfo(cv, Expr::Const(c2, us), _))
            if c2 == c && us.is_empty() && cv.level_params.is_empty() =>
        {
            sort_of(&cv.ty)
        }
        _ => None,
    };
    let family = match env.find(c) {
        Some(ConstantInfo::IndInfo(cv, _)) if cv.level_params.is_empty() => sort_of(&cv.ty),
        _ => None,
    };
    match (alias, family) {
        (Some(s), Some(t)) => n != c && !is_string_name(c) && s == t,
        _ => false,
    }
}

/// `absM`, the class's abstraction of block members to their holes.
pub type Abs<'a> = &'a dyn Fn(&Expr) -> Expr;

// fv/Spec/Rules/Families/NestedPublicGenerator.lean ParamPairLit
pub fn param_pair_lit(env: &Env, abs: Abs, pfvs: &[Expr], a: &Expr, b: &Expr) -> bool {
    let n = len(pfvs.len());
    let scoped = expr::bvar_b(a) == 0
        && expr::bvar_b(b) == 0
        && expr::fvar_b(a) <= n
        && expr::fvar_b(b) <= n;
    if !scoped {
        return false;
    }
    let ia = abs(&classes::target_canon_params(pfvs, a));
    let ib = abs(&classes::target_canon_params(pfvs, b));
    if ia == ib {
        return true;
    }
    match (&ia, &ib) {
        (Expr::Const(x, xs), Expr::Const(y, ys)) if xs.is_empty() && ys.is_empty() => {
            alias_pair(env, *x, *y) || alias_pair(env, *y, *x)
        }
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean PairsLit
pub fn pairs_lit(env: &Env, abs: Abs, pfvs: &[Expr], xs: &[Expr], ys: &[Expr]) -> bool {
    xs.len() == ys.len()
        && xs
            .iter()
            .zip(ys)
            .all(|(a, b)| param_pair_lit(env, abs, pfvs, a, b))
}

/// `targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys |pfvs|)`.
pub fn abs_of(p: &BlockShape, former_tys: &[Expr], n: Nat) -> impl Fn(&Expr) -> Expr {
    let names = p.member_names();
    let lvls = lps_params(p);
    let holes = classes::target_holes(former_tys, n);
    move |e| classes::target_abs(&names, &lvls, &holes, e)
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean KeyMatch
pub fn key_match(
    env: &Env,
    p: &BlockShape,
    former_tys: &[Expr],
    m: &TargetMajor,
    us: &[Level],
    ds: &[Expr],
) -> bool {
    let abs = abs_of(p, former_tys, len(m.pfvs.len()));
    level::is_equiv_list(&m.lvls, us) == Some(true) && pairs_lit(env, &abs, &m.pfvs, &m.ds, ds)
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean fieldRelB
pub fn field_rel_b(n: Nat, k: Nat, a: &Expr, b: &Expr) -> bool {
    if k == 0 {
        let (xs, ys) = (expr::get_app_args(a), expr::get_app_args(b));
        return expr::get_app_fn(a) == expr::get_app_fn(b)
            && xs.len() == ys.len()
            && xs[xs.len().min(count(n))..] == ys[ys.len().min(count(n))..];
    }
    match (a, b) {
        (Expr::ForallE(x, y), Expr::ForallE(x2, y2)) => x == x2 && field_rel_b(n, k - 1, y, y2),
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean teleRelB
pub fn tele_rel_b(specs: &[Option<(Nat, Nat)>], a: &Expr, b: &Expr) -> bool {
    let Some((s, ss)) = specs.split_first() else {
        return true;
    };
    match (a, b) {
        (Expr::ForallE(x, y), Expr::ForallE(x2, y2)) => {
            let here = match s {
                None => true,
                Some((n, k)) => field_rel_b(*n, *k, x, x2),
            };
            here && tele_rel_b(ss, y, y2)
        }
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean specsOf
pub fn specs_of(g: &ClassGen, x: &ClassCtor) -> Vec<Option<(Nat, Nat)>> {
    (0..x.n_f)
        .map(
            |i| match get(&x.kinds, i).cloned().unwrap_or(ClassField::Ordinary) {
                ClassField::Ordinary => None,
                ClassField::Recursive(t, tele) => Some((get_d(&g.cls, t).n_pc, tele)),
            },
        )
        .collect()
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean cfvs
pub fn cfvs(d: Nat, k: Nat) -> Vec<Expr> {
    (0..k)
        .map(|j| expr::fvar(d + j, Expr::Sort(Level::Zero)))
        .collect()
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean canonLeaf
pub fn canon_leaf(d: Nat, n_f: Nat, t: &Expr, i: Nat, tele: Nat) -> Option<(Vec<Expr>, Expr)> {
    let ws = expr::target_pi_doms_with(&cfvs(d, n_f), &expr::erase_fvar_tys(t))?;
    expr::strip_pis(tele, &get_d(&ws, i))
}

/// The recursive fields of a class constructor: `(i, t, tele)`; `kinds.getD i .ordinary` is
/// ordinary off the list.
fn recursive_fields(x: &ClassCtor) -> Vec<(Nat, Nat, Nat)> {
    x.kinds
        .iter()
        .enumerate()
        .filter_map(|(i, k)| match k {
            ClassField::Recursive(t, tele) => Some((len(i), *t, *tele)),
            ClassField::Ordinary => None,
        })
        .collect()
}

// fv/Spec/Rules/Families/NestedPublicGenerator.lean RowMatch
pub fn row_match(
    env: &Env,
    p: &BlockShape,
    former_tys: &[Expr],
    g: &ClassGen,
    x: &ClassCtor,
    e: &NestCtorNf,
) -> Check {
    for (i, t, tele) in recursive_fields(x) {
        let cls = get_d(&g.cls, t);
        let (_, l) = canon_leaf(p.n_p + p.k(), x.n_f, &e.ty, i, tele)
            .ok_or(PremiseId::J("RowMatch", "", "leaf"))?;
        let Expr::Const(ind, us) = expr::get_app_fn(&l) else {
            return need(false, "RowMatch", "", "head");
        };
        need(*ind == cls.ind, "RowMatch", "", "head")?;
        let args = take(&expr::get_app_args(&l), cls.n_pc);
        need(
            key_match(env, p, former_tys, &cls, us, &args),
            "RowMatch",
            "",
            "keyMatch",
        )?;
    }
    Ok(())
}

/// fv/Spec/Rules/Families/NestedPublicSelection.lean ParamApartAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ParamApartAt {
    Open,
    Rigid(ApartAt),
}

fn scoped(pfvs: &[Expr], a: &Expr) -> (bool, bool) {
    (expr::bvar_b(a) == 0, expr::fvar_b(a) <= len(pfvs.len()))
}

// fv/Spec/Rules/Families/NestedPublicSelection.lean ParamApartAt
pub fn param_apart_at(
    at: At,
    abs: Abs,
    pfvs: &[Expr],
    d: Nat,
    a: &Expr,
    b: &Expr,
    t: &ParamApartAt,
) -> Check {
    const J: &str = "ParamApartAt";
    let ((ab, af), (bb, bf)) = (scoped(pfvs, a), scoped(pfvs, b));
    match t {
        ParamApartAt::Open => need(!(ab && bb && af && bf), J, "open_", "scope"),
        ParamApartAt::Rigid(apart) => {
            need(ab, J, "rigid", "leftBound")?;
            need(bb, J, "rigid", "rightBound")?;
            need(af, J, "rigid", "leftFree")?;
            need(bf, J, "rigid", "rightFree")?;
            apart_at(
                at,
                d,
                &abs(&classes::target_canon_params(pfvs, a)),
                &abs(&classes::target_canon_params(pfvs, b)),
                apart,
            )
        }
    }
}

/// fv/Spec/Rules/Families/NestedPublicSelection.lean ParamsApartAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ParamsApartAt {
    Here(ParamApartAt),
    Skip(Box<ParamsApartAt>),
    ShortL,
    ShortR,
}

// fv/Spec/Rules/Families/NestedPublicSelection.lean ParamsApartAt
#[allow(clippy::too_many_arguments)]
pub fn params_apart_at(
    at: At,
    abs: Abs,
    pfvs: &[Expr],
    d: Nat,
    xs: &[Expr],
    ys: &[Expr],
    t: &ParamsApartAt,
) -> Check {
    const J: &str = "ParamsApartAt";
    match (t, xs.split_first(), ys.split_first()) {
        (ParamsApartAt::Here(p), Some((a, _)), Some((b, _))) => {
            param_apart_at(at, abs, pfvs, d, a, b, p)
        }
        (ParamsApartAt::Skip(rest), Some((a, as_)), Some((b, bs))) => {
            need(param_pair_lit(at.view, abs, pfvs, a, b), J, "skip", "same")?;
            params_apart_at(at, abs, pfvs, d, as_, bs, rest)
        }
        (ParamsApartAt::ShortL, None, Some(_)) => Ok(()),
        (ParamsApartAt::ShortR, Some(_), None) => Ok(()),
        (t, ..) => need(
            false,
            J,
            match t {
                ParamsApartAt::Here(_) => "here",
                ParamsApartAt::Skip(_) => "skip",
                ParamsApartAt::ShortL => "shortL",
                ParamsApartAt::ShortR => "shortR",
            },
            "conclusion",
        ),
    }
}

/// fv/Spec/Rules/Families/NestedPublicSelection.lean KeyApartAt: which disjunct holds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum KeyApartAt {
    Levels,
    Params(ParamsApartAt),
}

// fv/Spec/Rules/Families/NestedPublicSelection.lean KeyApartAt
#[allow(clippy::too_many_arguments)]
pub fn key_apart_at(
    at: At,
    p: &BlockShape,
    former_tys: &[Expr],
    m: &TargetMajor,
    us: &[Level],
    ds: &[Expr],
    t: &KeyApartAt,
) -> Check {
    const J: &str = "KeyApartAt";
    let lv = level::is_equiv_list(&m.lvls, us);
    match t {
        KeyApartAt::Levels => need(lv == Some(false), J, "", "levels"),
        KeyApartAt::Params(pa) => {
            need(lv == Some(true), J, "", "levels")?;
            let n = len(m.pfvs.len());
            let abs = abs_of(p, former_tys, n);
            params_apart_at(at, &abs, &m.pfvs, n + len(former_tys.len()), &m.ds, ds, pa)
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicSelection.lean RowRefAt
#[allow(clippy::too_many_arguments)]
pub fn row_ref_at(
    p: &BlockShape,
    g: &ClassGen,
    rd: &ClassRead,
    c: Nat,
    x: &ClassCtor,
    t: &Expr,
    e: &NestCtorNf,
) -> Check {
    const J: &str = "RowRefAt";
    need(e.ctor == x.cv.name, J, "", "ctor")?;
    need(
        tele_rel_b(
            &specs_of(g, x),
            &expr::erase_fvar_tys(t),
            &expr::erase_fvar_tys(&e.ty),
        ),
        J,
        "",
        "tele",
    )?;
    if let Ok((_, ihs)) = generator::class_minor_slot(rd, c, x.cv.name) {
        let ok = match expr::open_pis_at_fvars(x.n_f, &e.ty, p.n_p + p.k()) {
            Some((fvs, _)) => {
                generator::class_fields_of(p, x.cv.name, &ihs, 0, &fvs).ok()
                    == Some(x.kinds.clone())
            }
            None => false,
        };
        need(ok, J, "", "kinds")?;
    }
    for (i, t, tele) in recursive_fields(x) {
        let cls = get_d(&g.cls, t);
        let leaf = canon_leaf(p.n_p + p.k(), x.n_f, &e.ty, i, tele);
        let ok = match leaf {
            Some((_, l)) => match expr::get_app_fn(&l) {
                Expr::Const(ind, us) if *ind == cls.ind => {
                    let head = Expr::Const(cls.ind, us.clone());
                    let args = take(&expr::get_app_args(&l), cls.n_pc);
                    expr::nest_occ(&p.member_names(), 0, 0, &expr::mk_app_n(head, &args))
                }
                _ => false,
            },
            None => false,
        };
        need(ok, J, "", "leaf")?;
    }
    Ok(())
}

/// fv/Spec/Rules/Families/NestedPublicSelection.lean RowSelectAt: per class, the apartness of
/// the row's key from a class with a constructor of the row's name whose key does not match
/// (`None` where the key matches or the class has no such constructor).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RowSelectAt {
    pub apart: Vec<Option<KeyApartAt>>,
}

// fv/Spec/Rules/Families/NestedPublicSelection.lean RowSelectAt
#[allow(clippy::too_many_arguments)]
pub fn row_select_at(
    at: At,
    p: &BlockShape,
    g: &ClassGen,
    rd: &ClassRead,
    ms: &[TargetMajor],
    e: &NestCtorNf,
    t: &RowSelectAt,
) -> Check {
    super::observe::judge(
        super::observe::Seen::RowSelect {
            at,
            p,
            g,
            rd,
            ms,
            e,
            t,
        },
        || row_select_at_unobserved(at, p, g, rd, ms, e, t),
    )
}

#[allow(clippy::too_many_arguments)]
fn row_select_at_unobserved(
    at: At,
    p: &BlockShape,
    g: &ClassGen,
    rd: &ClassRead,
    ms: &[TargetMajor],
    e: &NestCtorNf,
    t: &RowSelectAt,
) -> Check {
    const J: &str = "RowSelectAt";
    let former_tys: Vec<Expr> = p.formers().iter().map(|f| f.ty.clone()).collect();
    for (i, m) in ms.iter().enumerate() {
        if !m.ctors.iter().any(|c| c.0.name == e.ctor) {
            continue;
        }
        if key_match(at.view, p, &former_tys, m, &e.lvls, &e.ds) {
            continue;
        }
        match t.apart.get(i).and_then(|x| x.as_ref()) {
            Some(a) => key_apart_at(at, p, &former_tys, m, &e.lvls, &e.ds, a)?,
            None => return need(false, J, "", "keys"),
        }
    }
    for (c, xs) in g.ctors.iter().enumerate() {
        let m = get_d(ms, len(c));
        for x in xs {
            if e.ctor == x.cv.name && key_match(at.view, p, &former_tys, &m, &e.lvls, &e.ds) {
                row_ref_at(p, g, rd, len(c), x, &x.ty_n, e)?;
                row_match(at.view, p, &former_tys, g, x, e)?;
            }
        }
    }
    Ok(())
}

// fv/Spec/Rules/Families/NestedPublicWalkedGenerator.lean pubCtorWith
pub fn pub_ctor_with(
    p: &BlockShape,
    rd: &ClassRead,
    m: &TargetMajor,
    c: Nat,
    ctor: &(ConstantVal, Nat),
    ty_n: &Expr,
) -> Option<ClassCtor> {
    let ty_d = expr::inst_pis_with(&m.ds, &classes::target_ctor_at(m, &ctor.0))?;
    let (_, ihs) = generator::class_minor_slot(rd, c, ctor.0.name).ok()?;
    let (fvs, _) = expr::open_pis_at_fvars(ctor.1, ty_n, p.n_p + p.k())?;
    let kinds = generator::class_fields_of(p, ctor.0.name, &ihs, 0, &fvs).ok()?;
    Some(ClassCtor {
        cv: ctor.0.clone(),
        n_f: ctor.1,
        kinds,
        ty_d,
        ty_n: ty_n.clone(),
    })
}

// fv/Spec/Rules/Families/NestedPublicWalkedGenerator.lean pubCtorsWith
pub fn pub_ctors_with(
    p: &BlockShape,
    rd: &ClassRead,
    ms: &[TargetMajor],
    data: &[Vec<Expr>],
) -> Option<Vec<Vec<ClassCtor>>> {
    (0..ms.len())
        .map(|c| {
            let m = ms[c].clone();
            let ds = data.get(c).cloned().unwrap_or_default();
            if ds.len() == m.ctors.len() {
                m.ctors
                    .iter()
                    .zip(&ds)
                    .map(|(q, t)| pub_ctor_with(p, rd, &m, len(c), q, t))
                    .collect()
            } else {
                None
            }
        })
        .collect()
}

// fv/Spec/Rules/Families/NestedPublicWalkedGenerator.lean pubGenWithData
pub fn pub_gen_with_data(
    fe: &FEnv,
    p: &BlockShape,
    params: &[Expr],
    rd: &ClassRead,
    data: &[Vec<Expr>],
) -> Option<ClassGen> {
    let ms = pub_majors(fe, p, params, rd)?;
    let ctors = pub_ctors_with(p, rd, &ms, data)?;
    let former_tys = ms
        .iter()
        .map(|m| pub_former_ty(fe, p, m))
        .collect::<Option<Vec<_>>>()?;
    let g0 = ClassGen {
        n_p: p.n_p,
        params: params.to_vec(),
        cls: ms,
        former_tys,
        slots: rd.slots.clone(),
        ctors,
        elim: generator::struct_elim_level(p.elim, p.large),
        pre: vec![],
    };
    let pre = g0.prefix_binders()?;
    Some(ClassGen { pre, ..g0 })
}
