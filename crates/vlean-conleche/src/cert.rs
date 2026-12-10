//! The relaxed certificate (`fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`): its
//! four stage certificates and its fields, checked in the Lean field order. A failing field is
//! reported as `PremiseId::C(field, positions, cause)` with the Lean field name.

use crate::block::{PublicBlock, Roles, SourceGroup};
use crate::classes::{self, MemberShape, TargetMajor};
use crate::context::{Context, Environment};
use crate::env::{ConstantInfo, ConstantVal, FEnv, RecRule};
use crate::expr::{self, Expr};
use crate::generator;
use crate::install;
use crate::judgment::compare::{compare_at, CompareAt};
use crate::judgment::infer::{infer_at, spine_at, InferAt, SpineAt};
use crate::judgment::readings::{
    projection_at, resolves_at, rule_parts_at, Annotations, IotaRelationAt, ResolvesAt,
};
use crate::judgment::select::{
    major_literal, pub_gen_with_data, row_select_at, strip_m, MajorLiteral, RowSelectAt,
};
use crate::judgment::stream::{stream_compare_at, StreamCompareAt};
use crate::judgment::walk::{
    fields_at, root_cert_at, root_sites, seed_cert_at, FieldsAt, RootCertAt, SeedCertAt, Walk,
};
use crate::judgment::{At, Check};
use crate::layout::{self, RelaxedWitness, Sources, StageBundle};
use crate::level::Level;
use crate::premise::PremiseId;
use crate::vlean::{self, DeclName, Expr as VExpr};
use crate::{get, len, Nat};

fn at<'a>(source: &'a Environment, b: &'a StageBundle) -> At<'a> {
    At {
        source,
        stage: &b.stage,
        ps: &b.formals,
        view: &b.view,
    }
}

fn j(j: &'static str, p: &'static str) -> PremiseId {
    PremiseId::J(j, "", p)
}

fn need(ok: bool, j_: &'static str, p: &'static str) -> Check {
    if ok {
        Ok(())
    } else {
        Err(j(j_, p))
    }
}

// fv/Spec/.../StructParts.lean structPsAt (con-leche `ConLeche/Kernel/Inductives/StructParts.lean`)
pub fn struct_ps_at(o: Nat, n_p: Nat) -> Vec<Expr> {
    (0..n_p).map(|k| Expr::BVar(o + n_p - 1 - k)).collect()
}

fn lps_params(lps: &[crate::Name]) -> Vec<Level> {
    lps.iter().map(|n| Level::Param(*n)).collect()
}

fn take(xs: &[Expr], n: Nat) -> Vec<Expr> {
    xs[..xs.len().min(crate::count(n))].to_vec()
}

/// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean CtorCertAt: the constructor's sort
/// and typing, and its fields' sorts.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CtorCertAt {
    pub u: Level,
    pub typed: InferAt,
    pub fields: FieldsAt,
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean CtorCertAt
pub fn ctor_cert_at(
    source: &Environment,
    b: &StageBundle,
    sh: &classes::BlockShape,
    ms: &MemberShape,
    cv_c: &ConstantVal,
    n_f: Nat,
    t: &CtorCertAt,
) -> Check {
    const J: &str = "CtorCertAt";
    let a = at(source, b);
    infer_at(a, 0, &cv_c.ty, &Expr::Sort(t.u.clone()), &t.typed)?;
    let head = Expr::Const(ms.cv_t.name, lps_params(&sh.lps()));
    let (_, cbody) = expr::strip_pis(sh.n_p + n_f, &cv_c.ty).ok_or(j(J, "strip"))?;
    let args = expr::get_app_args(&cbody);
    need(
        *expr::get_app_fn(&cbody) == head
            && len(args.len()) == sh.n_p + ms.n_idx
            && take(&args, sh.n_p) == struct_ps_at(n_f, sh.n_p),
        J,
        "strip",
    )?;
    let (ps, rest) = expr::open_pis_at_fvars(sh.n_p, &cv_c.ty, 0).ok_or(j(J, "opened"))?;
    let (ps2, _) = expr::open_pis_at_fvars(sh.n_p, &ms.cv_t.ty, 0).ok_or(j(J, "opened"))?;
    need(ps == ps2, J, "opened")?;
    let (xs, resid) = expr::open_pis_at_fvars(n_f, &rest, sh.n_p).ok_or(j(J, "opened"))?;
    let rargs = expr::get_app_args(&resid);
    need(
        *expr::get_app_fn(&resid) == head
            && take(&rargs, sh.n_p) == ps
            && len(rargs.len()) == sh.n_p + ms.n_idx,
        J,
        "opened",
    )?;
    let idx = rargs[rargs.len().min(crate::count(sh.n_p))..].to_vec();
    fields_at(
        a,
        sh.is_prop,
        sh.large,
        &sh.res_sort,
        sh.n_p,
        &xs,
        &idx,
        &t.fields,
    )
}

/// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean PinsAt: for an outside class, each
/// parameter's type and typing, and the spine against the stored family.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PinsAt {
    Member,
    Outside(Vec<(Expr, InferAt)>, SpineAt),
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean PinsAt
pub fn pins_at(
    source: &Environment,
    b: &StageBundle,
    fe: &FEnv,
    d: Nat,
    m: &TargetMajor,
    t: &PinsAt,
) -> Check {
    const J: &str = "PinsAt";
    if m.member.is_some() {
        return Ok(());
    }
    let PinsAt::Outside(ds, spine) = t else {
        return need(false, J, "outside");
    };
    let a = at(source, b);
    need(ds.len() == m.ds.len(), J, "typed")?;
    for (x, (ty, inf)) in m.ds.iter().zip(ds) {
        infer_at(a, d, x, ty, inf)?;
    }
    let Some(ConstantInfo::IndInfo(cv, _)) = fe.find(m.ind) else {
        return need(false, J, "stored");
    };
    need(m.lvls.len() == cv.level_params.len(), J, "arity")?;
    need(!expr::former_def_headed(&cv), J, "literal")?;
    spine_at(
        a,
        d,
        &expr::instantiate_level_params(&cv.level_params, &m.lvls, &cv.ty),
        &m.ds,
        spine,
    )
}

fn closed(lps: &[crate::Name], s: &Expr, g: &Expr) -> bool {
    expr::loose_bvars_bounded(0, s)
        && !expr::has_fvar(s)
        && !expr::has_fvar(g)
        && expr::all_level_params_defined(lps, s)
}

/// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean RecTypeAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RecTypeAt {
    pub u: Level,
    pub typed: InferAt,
    pub domains: Vec<StreamCompareAt>,
    pub rest: StreamCompareAt,
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean RecTypeAt
#[allow(clippy::too_many_arguments)]
pub fn rec_type_at(
    source: &Environment,
    b: &StageBundle,
    lps: &[crate::Name],
    n: Nat,
    s: &Expr,
    g: &Expr,
    t: &RecTypeAt,
) -> Check {
    const J: &str = "RecTypeAt";
    need(closed(lps, s, g), J, "closed")?;
    let a = at(source, b);
    infer_at(a, 0, s, &Expr::Sort(t.u.clone()), &t.typed)?;
    let (sfvs, srest) = expr::open_pis_at_fvars(n, s, 0).ok_or(j(J, "opened"))?;
    let (gfvs, grest) = expr::open_pis_at_fvars(n, g, 0).ok_or(j(J, "opened"))?;
    need(len(t.domains.len()) == n, J, "opened")?;
    for (k, d) in t.domains.iter().enumerate() {
        let (Some(x), Some(y)) = (sfvs.get(k), gfvs.get(k)) else {
            return need(false, J, "opened");
        };
        stream_compare_at(a, len(k), &expr::fvar_type_d(x), &expr::fvar_type_d(y), d)?;
    }
    stream_compare_at(a, n, &srest, &grest, &t.rest)
}

/// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean RuleAgreeAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RuleAgreeAt {
    pub ts: Expr,
    pub s_typed: InferAt,
    pub tg: Expr,
    pub g_typed: InferAt,
    pub types: StreamCompareAt,
    pub terms: StreamCompareAt,
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean RuleAgreeAt
pub fn rule_agree_at(
    source: &Environment,
    b: &StageBundle,
    lps: &[crate::Name],
    s: &Expr,
    g: &Expr,
    t: &RuleAgreeAt,
) -> Check {
    need(closed(lps, s, g), "RuleAgreeAt", "closed")?;
    let a = at(source, b);
    infer_at(a, 0, s, &t.ts, &t.s_typed)?;
    infer_at(a, 0, g, &t.tg, &t.g_typed)?;
    stream_compare_at(a, 0, &t.ts, &t.tg, &t.types)?;
    stream_compare_at(a, 0, s, g, &t.terms)
}

/// The derivations a relaxed certificate reads, field by field, in the Lean order of the
/// quantified lists.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Certificate {
    /// `auxRules`: per auxiliary, the group and the member it follows.
    pub aux_rules: Vec<(usize, usize)>,
    pub formers_typed: Vec<(Level, InferAt)>,
    pub indices: Vec<Vec<(Level, InferAt)>>,
    pub ctors: Vec<Vec<CtorCertAt>>,
    pub classes: Vec<(MajorLiteral, PinsAt)>,
    pub root_sites: Vec<Vec<Nat>>,
    pub root: RootCertAt,
    pub seeds: Vec<SeedCertAt>,
    pub stream_typed: Vec<(Level, InferAt)>,
    pub generated_types: Vec<(Level, InferAt, CompareAt)>,
    /// Per recursor and generated rule: the binders' readings, the rule's type and its typing.
    pub generated_rules: Vec<Vec<(Vec<ResolvesAt>, Expr, InferAt)>>,
    /// `None` where the stream type equals the generated one.
    pub stream_types: Vec<Option<RecTypeAt>>,
    /// `None` where the stream rule equals the generated one.
    pub stream_rules: Vec<Vec<Option<RuleAgreeAt>>>,
    pub projections: Vec<Vec<ResolvesAt>>,
    pub iota: Vec<Vec<IotaRelationAt>>,
}

fn field(f: &'static str, at_: Vec<Nat>, r: Check) -> Check {
    r.map_err(|e| PremiseId::C(f, at_, Some(Box::new(e))))
}

fn holds(ok: bool, f: &'static str, at_: Vec<Nat>) -> Check {
    if ok {
        Ok(())
    } else {
        Err(PremiseId::C(f, at_, None))
    }
}

fn nodup<T: PartialEq>(xs: &[T]) -> bool {
    xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))
}

/// fv/Spec/Rules/InductiveStructural.lean PiTail: the body after `n` leading Pis.
fn pi_tail(t: &VExpr, n: Nat) -> Option<&VExpr> {
    let mut cur = t;
    for _ in 0..n {
        match cur {
            VExpr::Pi(_, b) => cur = b,
            _ => return None,
        }
    }
    Some(cur)
}

/// `Spine e (const c us) args`: the head of the vlean spine and its arguments.
fn spine_const(e: &VExpr) -> Option<(Nat, Vec<vlean::Level>, Vec<VExpr>)> {
    let (h, args) = crate::judgment::norm::vspine(e);
    match h {
        VExpr::Const(c, us) => Some((*c, us.clone(), args.into_iter().cloned().collect())),
        _ => None,
    }
}

fn i(x: usize) -> Nat {
    len(x)
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean RelaxedCertificate
#[allow(clippy::too_many_arguments)]
pub fn check_certificate(
    roles: Roles,
    annotations: &Annotations,
    groups: &[SourceGroup],
    before: &Context,
    p: &PublicBlock,
    src: &Sources,
    w: &RelaxedWitness,
    t: &Certificate,
) -> Result<Context, PremiseId> {
    let b = &p.original;
    let source = &before.env;
    let nu = b.num_universes;
    let nul = nu + Nat::from(b.large);
    let consts = p.constants();
    // originals
    holds(!b.members.is_empty(), "originals", vec![])?;
    // nested
    holds(!p.auxiliary.is_empty(), "nested", vec![])?;
    // fresh
    let idx: Vec<Nat> = consts.iter().map(|c| c.index).collect();
    holds(nodup(&idx), "fresh", vec![])?;
    for (k, c) in consts.iter().enumerate() {
        holds(
            !source.slot_private.at(c.index) && !source.typed(c.index),
            "fresh",
            vec![i(k)],
        )?;
    }
    // names
    let names: Vec<&DeclName> = consts.iter().map(|c| &c.name).collect();
    holds(nodup(&names), "names", vec![])?;
    // originalNames
    for (k, m) in b.members.iter().enumerate() {
        holds(
            m.recursor.name == m.former.name.str("rec") && !m.is_k,
            "originalNames",
            vec![i(k)],
        )?;
    }
    // auxNames
    if let Some(first) = b.members.first() {
        for (k, a) in p.auxiliary.iter().enumerate() {
            let expected = first.former.name.str(&format!("rec_{}", k + 1));
            holds(a.constant.name == expected, "auxNames", vec![i(k)])?;
        }
    }
    // bounds
    let mut fc = b.formers();
    fc.extend(b.constructors());
    for (k, e) in fc.iter().enumerate() {
        holds(vlean::syntax(nu, &e.constant.ty), "bounds", vec![0, i(k)])?;
    }
    let recursors = p.recursors();
    for (k, r) in recursors.iter().enumerate() {
        holds(vlean::syntax(nul, &r.constant.ty), "bounds", vec![1, i(k)])?;
        for (l, row) in r.rules.iter().enumerate() {
            holds(vlean::syntax(nul, &row.rhs), "bounds", vec![1, i(k), i(l)])?;
        }
    }
    // formerTelescopes
    for (k, m) in b.members.iter().enumerate() {
        let (ds, res) = crate::block::field_pi_spine(&m.former.ty);
        holds(
            matches!(res, VExpr::Sort(_)) && len(ds.len()) == b.num_params + m.num_indices,
            "formerTelescopes",
            vec![i(k)],
        )?;
    }
    // recursiveFlag
    holds(
        b.recursive == layout::syntactic_recursive(b),
        "recursiveFlag",
        vec![],
    )?;
    // ctorHeads
    for (k, m) in b.members.iter().enumerate() {
        for (l, c) in m.ctors.iter().enumerate() {
            let ok = pi_tail(&c.constant.ty, b.num_params + c.num_fields)
                .and_then(spine_const)
                .is_some_and(|(h, us, _)| h == m.former.index && us == vlean::universes(nu, 0));
            holds(ok, "ctorHeads", vec![i(k), i(l)])?;
        }
    }
    // originalMajors
    let pre = p.rec_prefix();
    for (k, m) in b.members.iter().enumerate() {
        let ok = match pi_tail(&m.recursor.ty, pre + m.num_indices) {
            Some(VExpr::Pi(dom, _)) => spine_const(dom).is_some_and(|(h, us, args)| {
                let n = b.num_params as usize;
                h == m.former.index
                    && us == vlean::universes(nu, Nat::from(b.large))
                    && args[..args.len().min(n)]
                        == layout::leading_params(b.num_params, pre + m.num_indices)[..]
            }),
            _ => false,
        };
        holds(ok, "originalMajors", vec![i(k)])?;
    }
    // auxRules
    let original_formers: Vec<Nat> = b.members.iter().map(|m| m.former.index).collect();
    holds(t.aux_rules.len() == p.auxiliary.len(), "auxRules", vec![])?;
    for (k, (a, (gi, mi))) in p.auxiliary.iter().zip(&t.aux_rules).enumerate() {
        let at_ = vec![i(k)];
        let g = groups
            .get(*gi)
            .ok_or(PremiseId::C("auxRules", at_.clone(), None))?;
        let m = g
            .members
            .get(*mi)
            .ok_or(PremiseId::C("auxRules", at_.clone(), None))?;
        let ok = match pi_tail(&a.constant.ty, pre + a.num_indices) {
            Some(VExpr::Pi(dom, _)) => {
                spine_const(dom).is_some_and(|(h, _, _)| h == m.former.index)
            }
            _ => false,
        };
        holds(ok, "auxRules", at_.clone())?;
        holds(
            !original_formers.contains(&m.former.index),
            "auxRules",
            at_.clone(),
        )?;
        let rctors: Vec<Nat> = a.rules.iter().map(|r| r.ctor).collect();
        let mctors: Vec<Nat> = m.ctors.iter().map(|c| c.index).collect();
        holds(rctors == mctors, "auxRules", at_.clone())?;
        for (row, kc) in a.rules.iter().zip(&m.ctors) {
            holds(
                before
                    .decls
                    .has_ctor_data(kc.index, g.num_params, row.num_fields),
                "auxRules",
                at_.clone(),
            )?;
        }
    }
    // ruleKeys
    for (k, r) in recursors.iter().enumerate() {
        let keys: Vec<Nat> = r.rules.iter().map(|x| x.ctor).collect();
        holds(nodup(&keys), "ruleKeys", vec![i(k)])?;
    }

    // The bundles and the shape.
    let sh = layout::shape(p, &w.sort);
    let before_b = layout::before_bundle(before, src, p);
    let former_b = layout::former_bundle(before, roles, src, p);
    let row_b = layout::ctor_row_bundle(before, roles, src, p);
    let rec_b = layout::ctor_rec_bundle(before, roles, src, p);
    let rules_b = layout::rules_bundle(before, roles, src, p, w);
    let env = src.environment();
    let fe = crate::env::mk_fenv(&env);

    // formersTyped
    holds(
        t.formers_typed.len() == sh.members.len(),
        "formersTyped",
        vec![],
    )?;
    for (k, (m, (u, inf))) in sh.members.iter().zip(&t.formers_typed).enumerate() {
        field(
            "formersTyped",
            vec![i(k)],
            infer_at(
                at(source, &before_b),
                0,
                &m.cv_t.ty,
                &Expr::Sort(u.clone()),
                inf,
            ),
        )?;
    }
    // formersSort
    for (k, m) in sh.members.iter().enumerate() {
        let ok = matches!(expr::strip_pis(sh.n_p + m.n_idx, &m.cv_t.ty), Some((_, Expr::Sort(s))) if s == w.sort);
        holds(ok, "formersSort", vec![i(k)])?;
    }
    // parameters
    holds(len(w.params.len()) == sh.n_p, "parameters", vec![])?;
    // opened
    for (k, m) in sh.members.iter().enumerate() {
        let ok = matches!(expr::open_pis_at_fvars(sh.n_p, &m.cv_t.ty, 0), Some((ps, _)) if ps == w.params);
        holds(ok, "opened", vec![i(k)])?;
    }
    // indices
    holds(t.indices.len() == sh.members.len(), "indices", vec![])?;
    for (k, (m, ts)) in sh.members.iter().zip(&t.indices).enumerate() {
        let (tfvs, _) = expr::open_pis_at_fvars(sh.n_p + m.n_idx, &m.cv_t.ty, 0)
            .ok_or(PremiseId::C("indices", vec![i(k)], None))?;
        let fvs = &tfvs[tfvs.len().min(sh.n_p as usize)..];
        holds(ts.len() == fvs.len(), "indices", vec![i(k)])?;
        for (l, (fv, (u, inf))) in fvs.iter().zip(ts).enumerate() {
            field(
                "indices",
                vec![i(k), i(l)],
                infer_at(
                    at(source, &former_b),
                    sh.n_p + i(l),
                    &expr::fvar_type_d(fv),
                    &Expr::Sort(u.clone()),
                    inf,
                ),
            )?;
        }
    }
    // ctors
    holds(t.ctors.len() == sh.members.len(), "ctors", vec![])?;
    for (k, (m, ts)) in sh.members.iter().zip(&t.ctors).enumerate() {
        holds(ts.len() == m.ctors.len(), "ctors", vec![i(k)])?;
        for (l, (c, ct)) in m.ctors.iter().zip(ts).enumerate() {
            field(
                "ctors",
                vec![i(k), i(l)],
                ctor_cert_at(source, &former_b, &sh, m, &c.0, c.1, ct),
            )?;
        }
    }
    // classRead
    let n_pc = |c| classes::class_n_pc_of(&sh, &fe, c);
    holds(
        classes::class_read(sh.n_p, &n_pc, &sh.recs).as_ref() == Some(&w.read),
        "classRead",
        vec![],
    )?;
    // classScopes
    let keys = classes::classes(&w.read);
    for (k, key) in keys.iter().enumerate() {
        let canon = classes::class_key_canon(&w.params, key);
        let ok = canon
            .ds
            .iter()
            .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= sh.n_p);
        holds(ok, "classScopes", vec![i(k)])?;
    }
    // classCount
    holds(keys.len() == w.classes.len(), "classCount", vec![])?;
    // classes
    holds(
        t.classes.len() == keys.len().min(w.classes.len()),
        "classes",
        vec![],
    )?;
    for (k, ((key, m), (ml, pins))) in keys.iter().zip(&w.classes).zip(&t.classes).enumerate() {
        let canon = classes::class_key_canon(&w.params, key);
        field(
            "classes",
            vec![i(k)],
            major_literal(&fe, &sh, &w.params, &canon, m, *ml),
        )?;
        field(
            "classes",
            vec![i(k)],
            pins_at(source, &former_b, &fe, sh.n_p, m, pins),
        )?;
    }
    // memberClasses
    for m in 0..sh.k() {
        let hits = w.classes.iter().filter(|c| c.member == Some(m)).count();
        holds(hits == 1, "memberClasses", vec![m])?;
    }
    // rootSites
    let ctx = layout::relaxed_ctx(src, p, w);
    field(
        "rootSites",
        vec![],
        root_sites(&sh, &ctx, &w.holes, &t.root_sites),
    )?;
    // root
    let row_at = at(source, &row_b);
    let rows = |e: &crate::positivity::NestCtorNf, r: &RowSelectAt| {
        row_select_at(row_at, &sh, &w.gen, &w.read, &w.classes, e, r)
    };
    let walk = Walk {
        at: at(source, &former_b),
        rows: &rows,
        ctx: &ctx,
    };
    field(
        "root",
        vec![],
        root_cert_at(&walk, &sh, &w.params, &w.holes, &t.root),
    )?;
    // seeds
    let seeds = classes::class_seeds(&ctx, &w.holes, &w.classes);
    holds(t.seeds.len() == seeds.len(), "seeds", vec![])?;
    for (k, (s, st)) in seeds.iter().zip(&t.seeds).enumerate() {
        field("seeds", vec![i(k)], seed_cert_at(&walk, s, st))?;
    }
    // generated
    holds(
        pub_gen_with_data(&fe, &sh, &w.params, &w.read, &w.data).as_ref() == Some(&w.gen),
        "generated",
        vec![],
    )?;
    // nestedClass
    holds(
        sh.recs.iter().any(|rc| rc.tgt >= sh.k()),
        "nestedClass",
        vec![],
    )?;
    // largeAllowed
    holds(
        !sh.large || generator::block_large_elim_allowed(&sh, true),
        "largeAllowed",
        vec![],
    )?;
    // agree
    let s1: Vec<TargetMajor> = w.classes.iter().map(strip_m).collect();
    let s2: Vec<TargetMajor> = w.gen.cls.iter().map(strip_m).collect();
    holds(s1 == s2, "agree", vec![])?;
    // slots
    for (c, xs) in w.gen.ctors.iter().enumerate() {
        for (l, x) in xs.iter().enumerate() {
            holds(
                generator::class_minor_slot(&w.read, i(c), x.cv.name).is_ok(),
                "slots",
                vec![i(c), i(l)],
            )?;
        }
    }
    // kinds
    for (c, xs) in w.gen.ctors.iter().enumerate() {
        for (l, x) in xs.iter().enumerate() {
            holds(len(x.kinds.len()) == x.n_f, "kinds", vec![i(c), i(l)])?;
        }
    }
    // minors
    let minors = w
        .read
        .slots
        .iter()
        .filter(|s| generator::is_minor(s))
        .count();
    let ctors: usize = w.gen.ctors.iter().map(|xs| xs.len()).sum();
    holds(minors == ctors, "minors", vec![])?;
    // records
    holds(sh.recs.len() == w.read.rec_cls.len(), "records", vec![])?;
    // generatedLengths
    holds(
        w.gtys.len() == sh.recs.len() && w.gens.len() == sh.recs.len(),
        "generatedLengths",
        vec![],
    )?;
    // streamTyped
    holds(t.stream_typed.len() == sh.recs.len(), "streamTyped", vec![])?;
    for (k, (rc, (u, inf))) in sh.recs.iter().zip(&t.stream_typed).enumerate() {
        field(
            "streamTyped",
            vec![i(k)],
            infer_at(
                at(source, &rec_b),
                0,
                &rc.cv_r.ty,
                &Expr::Sort(u.clone()),
                inf,
            ),
        )?;
    }
    // generatedTypes
    let triples: Vec<(usize, &crate::classes::RecShape, Nat, &Expr)> = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((r, rc, *w.read.rec_cls.get(r)?, w.gtys.get(r)?)))
        .collect();
    holds(
        t.generated_types.len() == triples.len(),
        "generatedTypes",
        vec![],
    )?;
    for ((r, rc, c, ty), (u, inf, cmp)) in triples.iter().zip(&t.generated_types) {
        let at_ = vec![i(*r)];
        let cls = get(&w.gen.cls, *c).cloned().unwrap_or_default();
        holds(
            rc.tgt == cls.member.unwrap_or(sh.k())
                && rc.r_p == w.gen.n_p + len(w.gen.slots.len())
                && rc.m_i == rc.r_p + cls.n_idx,
            "generatedTypes",
            at_.clone(),
        )?;
        holds(
            generator::class_gen_rec_ty(&w.gen, *c).as_ref() == Some(*ty),
            "generatedTypes",
            at_.clone(),
        )?;
        holds(
            expr::loose_bvars_bounded(0, ty)
                && !expr::has_fvar(ty)
                && expr::all_level_params_defined(&rc.cv_r.level_params, ty),
            "generatedTypes",
            at_.clone(),
        )?;
        let ra = at(source, &rec_b);
        field(
            "generatedTypes",
            at_.clone(),
            infer_at(ra, 0, ty, &Expr::Sort(u.clone()), inf),
        )?;
        field(
            "generatedTypes",
            at_,
            compare_at(ra, 0, &rc.cv_r.ty, ty, cmp),
        )?;
    }
    // generatedRules
    let cvs = layout::generated_consts(&sh.recs, &w.gtys);
    let rec_of = |t_: Nat| generator::class_rec_of(&w.read.rec_cls, &cvs, t_);
    let quads: Vec<(usize, &crate::classes::RecShape, Nat, &Vec<Expr>)> = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((r, rc, *w.read.rec_cls.get(r)?, w.gens.get(r)?)))
        .collect();
    holds(
        t.generated_rules.len() == quads.len(),
        "generatedRules",
        vec![],
    )?;
    let cview = layout::ctor_view(src, p);
    for ((r, rc, c, gens), ts) in quads.iter().zip(&t.generated_rules) {
        let xs = get(&w.gen.ctors, *c).cloned().unwrap_or_default();
        holds(xs.len() == gens.len(), "generatedRules", vec![i(*r)])?;
        holds(ts.len() == xs.len(), "generatedRules", vec![i(*r)])?;
        let rlvls = lps_params(&rc.cv_r.level_params);
        for (l, ((x, g), (rbs_t, ty, inf))) in xs.iter().zip(gens.iter()).zip(ts).enumerate() {
            let at_ = vec![i(*r), i(l)];
            holds(
                generator::class_gen_rule(&w.gen, &rec_of, &rlvls, *c, x).as_ref() == Some(g),
                "generatedRules",
                at_.clone(),
            )?;
            holds(
                expr::loose_bvars_bounded(0, g)
                    && !expr::has_fvar(g)
                    && expr::all_level_params_defined(&rc.cv_r.level_params, g),
                "generatedRules",
                at_.clone(),
            )?;
            let (rbs, _) = expr::strip_lams(w.gen.n_p + len(w.gen.slots.len()) + x.n_f, g)
                .ok_or(PremiseId::C("generatedRules", at_.clone(), None))?;
            holds(rbs.len() == rbs_t.len(), "generatedRules", at_.clone())?;
            for (bx, rt) in rbs.iter().zip(rbs_t) {
                field(
                    "generatedRules",
                    at_.clone(),
                    resolves_at(source, &cview, bx, rt),
                )?;
            }
            field(
                "generatedRules",
                at_,
                infer_at(at(source, &rules_b), 0, g, ty, inf),
            )?;
        }
    }
    // recursorK, ruleShapes, majorsFire
    let pairs: Vec<(usize, &crate::classes::RecShape, Nat)> = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((r, rc, *w.read.rec_cls.get(r)?)))
        .collect();
    for (r, rc, c) in &pairs {
        let cls = get(&w.classes, *c).cloned().unwrap_or_default();
        holds(
            rc.is_k == generator::rec_k_expected(&sh, &cls),
            "recursorK",
            vec![i(*r)],
        )?;
    }
    for (r, rc, c) in &pairs {
        let cls = get(&w.classes, *c).cloned().unwrap_or_default();
        let a: Vec<(Nat, Nat)> = rc.rules.iter().map(|x| (x.ctor, x.nfields)).collect();
        let b2: Vec<(Nat, Nat)> = cls.ctors.iter().map(|x| (x.0.name, x.1)).collect();
        holds(a == b2, "ruleShapes", vec![i(*r)])?;
    }
    for (r, rc, c) in &pairs {
        let cls = get(&w.classes, *c).cloned().unwrap_or_default();
        holds(
            generator::stream_nested_ok(
                &rc.cv_r.ty,
                rc.m_i,
                rc.r_p,
                &generator::generated_fire(&cls, rc.r_p),
            ),
            "majorsFire",
            vec![i(*r)],
        )?;
    }
    // ruleBinders
    for (r, rc) in sh.recs.iter().enumerate() {
        for (l, x) in rc.rules.iter().enumerate() {
            holds(
                expr::strip_lams(rc.r_p + x.nfields, &x.rhs).is_some(),
                "ruleBinders",
                vec![i(r), i(l)],
            )?;
        }
    }
    // streamTypes
    let typed: Vec<(usize, &crate::classes::RecShape, &Expr)> = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((r, rc, w.gtys.get(r)?)))
        .collect();
    holds(t.stream_types.len() == typed.len(), "streamTypes", vec![])?;
    for ((r, rc, ty), st) in typed.iter().zip(&t.stream_types) {
        match st {
            None => holds(rc.cv_r.ty == **ty, "streamTypes", vec![i(*r)])?,
            Some(rt) => field(
                "streamTypes",
                vec![i(*r)],
                rec_type_at(
                    source,
                    &rules_b,
                    &rc.cv_r.level_params,
                    rc.m_i + 1,
                    &rc.cv_r.ty,
                    ty,
                    rt,
                ),
            )?,
        }
    }
    // streamRules
    let ruled: Vec<(usize, &crate::classes::RecShape, &Vec<Expr>)> = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((r, rc, w.gens.get(r)?)))
        .collect();
    holds(t.stream_rules.len() == ruled.len(), "streamRules", vec![])?;
    for ((r, rc, gens), ts) in ruled.iter().zip(&t.stream_rules) {
        holds(rc.rules.len() == gens.len(), "streamRules", vec![i(*r)])?;
        holds(ts.len() == gens.len(), "streamRules", vec![i(*r)])?;
        for (l, ((rule, g), st)) in rc.rules.iter().zip(gens.iter()).zip(ts).enumerate() {
            let at_ = vec![i(*r), i(l)];
            match st {
                None => holds(rule.rhs == *g, "streamRules", at_)?,
                Some(ra) => field(
                    "streamRules",
                    at_,
                    rule_agree_at(source, &rules_b, &rc.cv_r.level_params, &rule.rhs, g, ra),
                )?,
            }
        }
    }
    // tables
    holds(
        install::block_tables(&sh, &sh.members).as_ref() == Some(&w.tables),
        "tables",
        vec![],
    )?;
    // projections
    holds(t.projections.len() == w.tables.len(), "projections", vec![])?;
    for (k, (tb, rs)) in w.tables.iter().zip(&t.projections).enumerate() {
        field(
            "projections",
            vec![i(k)],
            projection_at(source, &cview, tb, rs),
        )?;
    }
    // iota
    let pushed = install::push_delta(&env, &install::block_constants(&sh), &w.tables);
    let find = |c| pushed.find(c);
    holds(t.iota.len() == sh.recs.len(), "iota", vec![])?;
    for (r, (rc, ts)) in sh.recs.iter().zip(&t.iota).enumerate() {
        holds(ts.len() == rc.rules.len(), "iota", vec![i(r)])?;
        for (l, (rl, it)) in rc.rules.iter().zip(ts).enumerate() {
            let rl = RecRule {
                fire: install::rec_fire(&sh, rc),
                ..rl.clone()
            };
            field(
                "iota",
                vec![i(r), i(l)],
                rule_parts_at(annotations, &find, &rc.cv_r, rc.m_i, rc.r_p, i(l), &rl, it),
            )?;
        }
    }
    // publication: `after` is the block's publication.
    Ok(p.published(before, roles))
}
