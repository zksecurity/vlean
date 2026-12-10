//! What a block installs: its constants, their capabilities and firing modes, and the projection
//! tables (`Kernel/Install.lean`, `Kernel/Inductives/BlockInstall.lean`,
//! `Kernel/Inductives/StructParts.lean`, `Kernel/CoreDefs.lean`).

use crate::classes::{self, BlockShape, MemberShape, RecShape};
use crate::env::{ConstantInfo, ConstantVal, Env, IndCaps, ProjTable, RecRule, RecRuleFire};
use crate::expr::{self, Expr};
use crate::level::{self, PropWhen};
use crate::positivity::{self, Find, NestCtx};
use crate::{add, count, len, sub, CheckError, Nat};

// Kernel/Install.lean Env.pushDelta
pub fn push_delta(env: &Env, l: &[ConstantInfo], q: &[ProjTable]) -> Env {
    let mut consts: Vec<ConstantInfo> = l.iter().rev().cloned().collect();
    consts.extend(env.consts.iter().cloned());
    let mut tables: Vec<ProjTable> = q.iter().rev().cloned().collect();
    tables.extend(env.tables.iter().cloned());
    Env { consts, tables }
}

// Kernel/CoreDefs.lean formerZ
pub fn former_z(cv_t: &ConstantVal) -> PropWhen {
    match expr::former_res_sort(&cv_t.ty) {
        Some(s) => level::zeroness_of(&s),
        None => PropWhen::IfAllZero(vec![]),
    }
}

// Kernel/Inductives/BlockInstall.lean blockCapsAt
pub fn block_caps_at(p: &BlockShape, mi: Nat, is_rec: bool) -> IndCaps {
    let ms = crate::get(&p.members, mi).cloned().unwrap_or_default();
    let never_zero = level::prop_when_is_never(&former_z(&ms.declared));
    match (ms.ctors.as_slice(), ms.n_idx) {
        ([c], n_idx) => IndCaps {
            eta: n_idx == 0 && !is_rec,
            all: p.member_names(),
            nparams: p.n_p,
            n_idx,
            ctors: vec![c.0.name],
            never_zero,
        },
        (cs, n_idx) => IndCaps {
            eta: false,
            all: p.member_names(),
            nparams: p.n_p,
            n_idx,
            ctors: cs.iter().map(|c| c.0.name).collect(),
            never_zero,
        },
    }
}

// Kernel/Inductives/BlockInstall.lean Expr.piDomsMentionAny
pub fn pi_doms_mention_any(names: &[crate::Name], e: &Expr) -> bool {
    match e {
        Expr::ForallE(ty, b) => {
            expr::mentions_any_const(names, ty) || pi_doms_mention_any(names, b)
        }
        _ => false,
    }
}

// Kernel/Inductives/BlockInstall.lean blockIsRec
pub fn block_is_rec(p: &BlockShape) -> bool {
    let names = p.member_names();
    p.members.iter().any(|ms| {
        ms.ctors
            .iter()
            .any(|c| pi_doms_mention_any(&names, &c.0.ty))
    })
}

// Kernel/Install.lean blockFormers
pub fn block_formers(p: &BlockShape, is_rec: bool) -> Vec<ConstantInfo> {
    p.members
        .iter()
        .enumerate()
        .map(|(i, ms)| ConstantInfo::IndInfo(ms.declared.clone(), block_caps_at(p, len(i), is_rec)))
        .collect()
}

// Kernel/Install.lean blockCtors
pub fn block_ctors(p: &BlockShape) -> Vec<ConstantInfo> {
    p.members
        .iter()
        .flat_map(|ms| {
            ms.ctors
                .iter()
                .map(|c| ConstantInfo::CtorInfo(c.0.clone(), p.n_p, c.1, ms.cv_t.name))
                .collect::<Vec<_>>()
        })
        .collect()
}

// Kernel/Install.lean recFire
pub fn rec_fire(p: &BlockShape, rc: &RecShape) -> RecRuleFire {
    if rc.tgt < p.k() {
        RecRuleFire::Plain
    } else {
        match expr::strip_pis(rc.m_i, &rc.cv_r.ty) {
            Some((_, Expr::ForallE(dom, _))) => match expr::get_app_fn(&dom) {
                Expr::Const(_, us) => {
                    let n_i = rc.m_i.saturating_sub(rc.r_p);
                    let args = expr::get_app_args(&dom);
                    let keep = args.len().saturating_sub(count(n_i));
                    RecRuleFire::Nested(
                        us.clone(),
                        args[..keep]
                            .iter()
                            .map(|a| expr::drop_vars(n_i, a))
                            .collect(),
                    )
                }
                _ => RecRuleFire::Plain,
            },
            _ => RecRuleFire::Plain,
        }
    }
}

// Kernel/Install.lean blockRecs
pub fn block_recs(p: &BlockShape, recs: &[RecShape]) -> Vec<ConstantInfo> {
    recs.iter()
        .map(|rc| {
            let fire = rec_fire(p, rc);
            let rules = rc
                .rules
                .iter()
                .map(|r| RecRule {
                    fire: fire.clone(),
                    ..r.clone()
                })
                .collect();
            ConstantInfo::RecInfo(rc.cv_r.clone(), rc.m_i, rc.r_p, rc.is_k, rules)
        })
        .collect()
}

// Kernel/Inductives/StructParts.lean structProjPs
pub fn struct_proj_ps(n_p: Nat) -> Vec<Expr> {
    (0..n_p).map(|k| expr::bvar(sub(n_p, k))).collect()
}

// Kernel/Inductives/StructParts.lean structProjArgP
pub fn struct_proj_arg_p(t: crate::Name, j: Nat) -> Expr {
    expr::proj(t, j, expr::bvar(0))
}

// Kernel/Inductives/StructParts.lean structProjBodiesGo
pub fn struct_proj_bodies_go(
    t: crate::Name,
    vs: &[Expr],
    k: Nat,
    i: Nat,
    e: &Expr,
) -> Option<Vec<Expr>> {
    match (k, e) {
        (0, _) => Some(vec![]),
        (k, Expr::ForallE(fdom, body)) => {
            let mut vs2 = vec![struct_proj_arg_p(t, i)];
            vs2.extend(vs.iter().cloned());
            struct_proj_bodies_go(t, &vs2, sub(k, 1), add(i, 1), body).map(|mut rest| {
                rest.insert(0, expr::instantiate_lift(fdom, vs, 0));
                rest
            })
        }
        _ => None,
    }
}

// Kernel/Inductives/StructParts.lean structProjBodies
pub fn struct_proj_bodies(t: crate::Name, n_p: Nat, n_f: Nat, cty: &Expr) -> Option<Vec<Expr>> {
    match expr::strip_pis(n_p, cty) {
        Some((_, r)) => {
            let mut ps = struct_proj_ps(n_p);
            ps.reverse();
            struct_proj_bodies_go(t, &ps, n_f, 0, &r)
        }
        None => None,
    }
}

// Kernel/Install.lean blockTables
pub fn block_tables(p: &BlockShape, members: &[MemberShape]) -> Option<Vec<ProjTable>> {
    match members.split_first() {
        None => Some(vec![]),
        Some((ms, rest)) => match classes::struct_ctor(ms) {
            Some(c) => {
                struct_proj_bodies(ms.declared.name, p.n_p, c.1, &c.0.ty).and_then(|bodies| {
                    block_tables(p, rest).map(|mut tables| {
                        tables.insert(
                            0,
                            ProjTable {
                                struct_name: ms.declared.name,
                                level_params: p.lps(),
                                num_params: p.n_p,
                                ctor: c.0.name,
                                num_fields: c.1,
                                bodies,
                            },
                        );
                        tables
                    })
                })
            }
            None => block_tables(p, rest),
        },
    }
}

// Kernel/Install.lean blockConstants
pub fn block_constants(p: &BlockShape) -> Vec<ConstantInfo> {
    let mut out = block_formers(p, block_is_rec(p));
    out.extend(block_ctors(p));
    out.extend(block_recs(p, &p.recs));
    out
}

// Kernel/Inductives/BlockInstall.lean BlockShape.nestCtx
pub fn block_shape_nest_ctx(p: &BlockShape, fvs_p: &[Expr], find: Find) -> NestCtx {
    NestCtx {
        names: p.member_names(),
        lps: p.lps(),
        n_p: p.n_p,
        n_idxs: p.n_idxs(),
        params: fvs_p.to_vec(),
        sort: p.res_sort.clone(),
        find,
        formers: p.formers(),
    }
}

// Kernel/Inductives/BlockInstall.lean blockNestCtx
pub fn block_nest_ctx(p: &BlockShape, find: Find) -> Result<(NestCtx, Vec<Expr>), CheckError> {
    let cv_ta0 = p
        .formers()
        .first()
        .cloned()
        .ok_or_else(|| CheckError::Internal("direct rec: no type former".into()))?;
    let pq = expr::open_pis_at_fvars(p.n_p, &cv_ta0.ty, 0)
        .ok_or_else(|| CheckError::Internal("direct rec: type former telescope".into()))?;
    let ctx = block_shape_nest_ctx(p, &pq.0, find);
    let holes = positivity::nest_holes(&ctx).ok_or_else(|| {
        CheckError::Internal("direct rec: a member is not a stored former".into())
    })?;
    Ok((ctx, holes))
}
