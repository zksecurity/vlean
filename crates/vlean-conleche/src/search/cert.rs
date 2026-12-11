//! Search for a whole certificate, after `fv/Proof/Families/NestedRelaxedGate.lean` and
//! `NestedRelaxedValidator.lean`. The result is total: where a field's search fails it holds a
//! placeholder the checker rejects at that field.

use super::core::{compare_at, infer, spine, Fuel};
use super::readings::{projection, resolves, rule_parts, stream_compare};
use super::select::row_select;
use super::walk::WalkSearch;
use crate::arm::History;
use crate::block::{PublicBlock, Roles};
use crate::cert::{Certificate, CtorCertAt, PinsAt, RecTypeAt, RuleAgreeAt};
use crate::classes;
use crate::context::Context;
use crate::env::{ConstantInfo, RecRule};
use crate::expr::{self, Expr};
use crate::install;
use crate::judgment::compare::{CompareAt, CompareDerivation, LevelShape, ScalarCompare};
use crate::judgment::infer::{InferAt, SpineAt};
use crate::judgment::readings::IotaRelationAt;
use crate::judgment::select::MajorLiteral;
use crate::judgment::stream::StreamCompareAt;
use crate::judgment::walk::{RootCertAt, SeedCertAt, WalkAt};
use crate::judgment::At;
use crate::layout::{self, RelaxedWitness, Sources, StageBundle};
use crate::level::Level;
use crate::vlean::Expr as VExpr;
use crate::{get, len, Nat};

/// The search's fuels (the Lean gate's `GateCfg`).
#[derive(Clone, Copy, Debug)]
pub struct Gate {
    pub nfuel: Nat,
    pub ifuel: Nat,
    pub wfuel: Nat,
    pub tfuel: Nat,
    pub afuel: Nat,
    pub gas: Nat,
    pub mfuel: Nat,
    pub site_fuel: Nat,
    pub iota_fuel: Nat,
}

impl Default for Gate {
    fn default() -> Gate {
        Gate {
            nfuel: 32,
            ifuel: 32,
            wfuel: 8,
            tfuel: 8,
            afuel: 8,
            gas: 1024,
            mfuel: 1024,
            site_fuel: 8,
            iota_fuel: 8,
        }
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

/// A placeholder sort derivation: `InferAt.sort` at level zero, which no non-sort term has.
fn bad_sort() -> (Level, InferAt) {
    (Level::Zero, InferAt::Sort)
}

fn sort_of(a: At, fuel: Fuel, d: Nat, e: &Expr) -> (Level, InferAt) {
    match infer(a, fuel, fuel.infer, d, e) {
        Some((Expr::Sort(u), t)) => (u, t),
        _ => bad_sort(),
    }
}

fn bad_compare() -> CompareAt {
    CompareAt {
        fuel: 0,
        deriv: CompareDerivation::Scalar(ScalarCompare::Levels(LevelShape::Refl)),
    }
}

fn bad_stream() -> StreamCompareAt {
    StreamCompareAt::Compare(bad_compare())
}

/// The certificate's derivations for `p` with witness `w`.
#[allow(clippy::too_many_arguments)]
pub fn certificate(
    roles: Roles,
    h: &History,
    before: &Context,
    p: &PublicBlock,
    src: &Sources,
    w: &RelaxedWitness,
    g: Gate,
) -> Certificate {
    let sh = layout::shape(p, &w.sort);
    let fuel = Fuel {
        norm: g.nfuel,
        infer: g.ifuel,
        apart: g.afuel,
    };
    let row_fuel = Fuel {
        norm: g.nfuel,
        infer: g.tfuel,
        apart: g.afuel,
    };
    let before_b = layout::before_bundle(before, src, p);
    let former_b = layout::former_bundle(before, roles, src, p);
    let row_b = layout::ctor_row_bundle(before, roles, src, p);
    let rec_b = layout::ctor_rec_bundle(before, roles, src, p);
    let rules_b = layout::rules_bundle(before, roles, src, p, w);
    let env = src.environment();
    let fe = crate::env::mk_fenv(&env);
    let source = &before.env;
    let fa = at(before, &former_b);

    // auxRules: the first group member each auxiliary's major names.
    let pre = p.rec_prefix();
    let aux_rules = p
        .auxiliary
        .iter()
        .map(|a| {
            let mut cur = &a.constant.ty;
            for _ in 0..pre + a.num_indices {
                if let VExpr::Pi(_, body) = cur {
                    cur = body;
                }
            }
            let head = match cur {
                VExpr::Pi(dom, _) => match crate::judgment::norm::vspine(dom).0 {
                    VExpr::Const(c, _) => Some(*c),
                    _ => None,
                },
                _ => None,
            };
            h.groups
                .iter()
                .enumerate()
                .find_map(|(gi, grp)| {
                    grp.members
                        .iter()
                        .position(|m| Some(m.former.index) == head)
                        .map(|mi| (gi, mi))
                })
                .unwrap_or((usize::MAX, 0))
        })
        .collect();

    let formers_typed = sh
        .members
        .iter()
        .map(|m| sort_of(at(before, &before_b), fuel, 0, &m.cv_t.ty))
        .collect();
    let indices = sh
        .members
        .iter()
        .map(
            |m| match expr::open_pis_at_fvars(sh.n_p + m.n_idx, &m.cv_t.ty, 0) {
                Some((tfvs, _)) => tfvs[tfvs.len().min(sh.n_p as usize)..]
                    .iter()
                    .enumerate()
                    .map(|(k, fv)| sort_of(fa, fuel, sh.n_p + len(k), &expr::fvar_type_d(fv)))
                    .collect(),
                None => vec![],
            },
        )
        .collect();
    let ctors = sh
        .members
        .iter()
        .map(|m| {
            m.ctors
                .iter()
                .map(|(cv, n_f)| {
                    let (u, typed) = sort_of(fa, fuel, 0, &cv.ty);
                    let fields = expr::open_pis_at_fvars(sh.n_p, &cv.ty, 0)
                        .and_then(|(_, rest)| expr::open_pis_at_fvars(*n_f, &rest, sh.n_p))
                        .map(|(xs, _)| {
                            xs.iter()
                                .enumerate()
                                .map(|(k, fv)| {
                                    sort_of(fa, fuel, sh.n_p + len(k), &expr::fvar_type_d(fv))
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    CtorCertAt { u, typed, fields }
                })
                .collect()
        })
        .collect();
    let classes = w
        .classes
        .iter()
        .map(|m| {
            if m.member.is_some() {
                return (MajorLiteral::Member, PinsAt::Member);
            }
            let ds = m
                .ds
                .iter()
                .map(|x| {
                    infer(fa, fuel, fuel.infer, sh.n_p, x).unwrap_or((Expr::BVar(0), InferAt::Sort))
                })
                .collect();
            let sp = match fe.find(m.ind) {
                Some(ConstantInfo::IndInfo(cv, _)) => spine(
                    fa,
                    fuel,
                    sh.n_p,
                    &expr::instantiate_level_params(&cv.level_params, &m.lvls, &cv.ty),
                    &m.ds,
                ),
                _ => None,
            };
            (
                MajorLiteral::Outside,
                PinsAt::Outside(ds, sp.unwrap_or(SpineAt::Nil)),
            )
        })
        .collect();
    let root_sites = sh
        .members
        .iter()
        .map(|m| vec![g.site_fuel; m.ctors.len()])
        .collect();

    let ctx = layout::relaxed_ctx(src, p, w);
    let ra = at(before, &row_b);
    let row = |e: &crate::positivity::NestCtorNf| row_select(ra, row_fuel, &sh, &w.classes, e);
    let ws = WalkSearch {
        at: fa,
        fuel,
        wfuel: g.wfuel,
        ctx: &ctx,
        row: &row,
    };
    let root = ws
        .root(g.gas, g.mfuel, &sh, &w.params, &w.holes)
        .unwrap_or(RootCertAt {
            walks: vec![],
            fields: vec![],
        });
    let seeds = classes::class_seeds(&ctx, &w.holes, &w.classes)
        .iter()
        .map(|s| {
            ws.seed(g.gas, s).unwrap_or(SeedCertAt {
                n_i: 0,
                cty: Expr::BVar(0),
                n: 0,
                grp: vec![],
                walk: WalkAt::CtorsNil,
            })
        })
        .collect();

    let reca = at(before, &rec_b);
    let stream_typed = sh
        .recs
        .iter()
        .map(|rc| sort_of(reca, fuel, 0, &rc.cv_r.ty))
        .collect();
    let generated_types = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((rc, w.read.rec_cls.get(r)?, w.gtys.get(r)?)))
        .map(|(rc, _, t)| {
            let (u, inf) = sort_of(reca, fuel, 0, t);
            (
                u,
                inf,
                compare_at(reca, 0, &rc.cv_r.ty, t).unwrap_or_else(bad_compare),
            )
        })
        .collect();
    let rua = at(before, &rules_b);
    let cview = layout::ctor_view(src, p);
    let generated_rules = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, _)| Some((*w.read.rec_cls.get(r)?, w.gens.get(r)?)))
        .map(|(c, gens)| {
            let xs = get(&w.gen.ctors, c).cloned().unwrap_or_default();
            xs.iter()
                .zip(gens)
                .map(|(x, gx)| {
                    let rbs = expr::strip_lams(w.gen.n_p + len(w.gen.slots.len()) + x.n_f, gx)
                        .map(|(rbs, _)| {
                            rbs.iter()
                                .map(|bx| {
                                    resolves(source, &cview, bx)
                                        .unwrap_or(crate::judgment::readings::ResolvesAt::Sort)
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let (ty, inf) = infer(rua, fuel, fuel.infer, 0, gx)
                        .unwrap_or((Expr::BVar(0), InferAt::Sort));
                    (rbs, ty, inf)
                })
                .collect()
        })
        .collect();
    let stream_types = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((rc, w.gtys.get(r)?)))
        .map(|(rc, t)| {
            if rc.cv_r.ty == *t {
                return None;
            }
            let n = rc.m_i + 1;
            let (u, typed) = sort_of(rua, fuel, 0, &rc.cv_r.ty);
            let opened =
                expr::open_pis_at_fvars(n, &rc.cv_r.ty, 0).zip(expr::open_pis_at_fvars(n, t, 0));
            let (domains, rest) = match opened {
                Some(((sfvs, srest), (gfvs, grest))) => (
                    sfvs.iter()
                        .zip(&gfvs)
                        .enumerate()
                        .map(|(k, (x, y))| {
                            stream_compare(
                                rua,
                                fuel,
                                len(k),
                                &expr::fvar_type_d(x),
                                &expr::fvar_type_d(y),
                            )
                            .unwrap_or_else(bad_stream)
                        })
                        .collect(),
                    stream_compare(rua, fuel, n, &srest, &grest).unwrap_or_else(bad_stream),
                ),
                None => (vec![], bad_stream()),
            };
            Some(RecTypeAt {
                u,
                typed,
                domains,
                rest,
            })
        })
        .collect();
    let stream_rules = sh
        .recs
        .iter()
        .enumerate()
        .filter_map(|(r, rc)| Some((rc, w.gens.get(r)?)))
        .map(|(rc, gens)| {
            rc.rules
                .iter()
                .zip(gens)
                .map(|(rule, gx)| {
                    if rule.rhs == *gx {
                        return None;
                    }
                    let (ts, s_typed) = infer(rua, fuel, fuel.infer, 0, &rule.rhs)
                        .unwrap_or((Expr::BVar(0), InferAt::Sort));
                    let (tg, g_typed) = infer(rua, fuel, fuel.infer, 0, gx)
                        .unwrap_or((Expr::BVar(0), InferAt::Sort));
                    let types = stream_compare(rua, fuel, 0, &ts, &tg).unwrap_or_else(bad_stream);
                    let terms =
                        stream_compare(rua, fuel, 0, &rule.rhs, gx).unwrap_or_else(bad_stream);
                    Some(RuleAgreeAt {
                        ts,
                        s_typed,
                        tg,
                        g_typed,
                        types,
                        terms,
                    })
                })
                .collect()
        })
        .collect();
    let projections = w
        .tables
        .iter()
        .map(|t| projection(source, &cview, &t.bodies).unwrap_or_default())
        .collect();
    let pushed = install::push_delta(&env, &install::block_constants(&sh), &w.tables);
    let find = |c| pushed.find(c);
    let iota = sh
        .recs
        .iter()
        .map(|rc| {
            rc.rules
                .iter()
                .enumerate()
                .map(|(i, rl)| {
                    let rl = RecRule {
                        fire: install::rec_fire(&sh, rc),
                        ..rl.clone()
                    };
                    rule_parts(
                        &h.annotations,
                        g.iota_fuel,
                        &find,
                        &rc.cv_r,
                        rc.m_i,
                        rc.r_p,
                        len(i),
                        &rl,
                    )
                    .unwrap_or(IotaRelationAt::Levels)
                })
                .collect()
        })
        .collect();
    Certificate {
        aux_rules,
        formers_typed,
        indices,
        ctors,
        classes,
        root_sites,
        root,
        seeds,
        stream_typed,
        generated_types,
        generated_rules,
        stream_types,
        stream_rules,
        projections,
        iota,
    }
}
