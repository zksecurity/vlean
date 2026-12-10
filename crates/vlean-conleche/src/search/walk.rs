//! Search for the positivity walk, the root frame and the seeds, after
//! `fv/Proof/Families/NestedPublicWalkProducer.lean` (`fieldP`, `teleP`, `ctorsP`, `frameP`) and
//! `NestedPublicRootProducer.lean` (`rootCertB`, `seedB`).

use super::core::{encoded_rigid, head_norm, head_reduce, infer, spine, Fuel};
use crate::classes::BlockShape;
use crate::env::{ConstantInfo, ConstantVal};
use crate::expr::{self, Expr};
use crate::judgment::norm::{DefinitionPath, NormalAt, NORMALIZATION_LIMIT};
use crate::judgment::select::RowSelectAt;
use crate::judgment::walk::{
    prog_scoped, wscoped, ContLiteral, FieldsAt, RootCertAt, RootTeleAt, SeedCertAt, WalkAt,
};
use crate::judgment::At;
use crate::level::{self, Level};
use crate::positivity::{self as pos, NestCtorNf, NestCtx, NestFieldKind, NestHole, NestKey};
use crate::{count, get, len, Name, Nat};

/// The walk search's parameters.
pub struct WalkSearch<'a> {
    pub at: At<'a>,
    pub fuel: Fuel,
    /// The walk's head normalization fuel (`wfuel`).
    pub wfuel: Nat,
    pub ctx: &'a NestCtx,
    pub row: &'a dyn Fn(&NestCtorNf) -> Option<RowSelectAt>,
}

fn take(xs: &[Expr], n: Nat) -> Vec<Expr> {
    xs[..xs.len().min(count(n))].to_vec()
}

// fv/Proof/Families/NestedPublicNormalCertificate.lean chainNormAt
fn chain(at: At, fuel: Nat, e: &Expr) -> Option<(Nat, Expr, DefinitionPath)> {
    if fuel == 0 {
        return None;
    }
    let (h, steps) = head_reduce(fuel - 1, e)?;
    if let Some(rigid) = encoded_rigid(at.stage, at.ps, &h) {
        return Some((0, h, DefinitionPath::Stop { steps, rigid }));
    }
    let Expr::Const(c, us) = expr::get_app_fn(&h) else {
        return None;
    };
    let Some(ConstantInfo::DefnInfo(cv, value, hint)) = at.view.find(*c) else {
        return None;
    };
    if us.len() != cv.level_params.len() {
        return None;
    }
    let args = expr::get_app_args(&h);
    let next = expr::mk_app_n(
        expr::instantiate_level_params(&cv.level_params, us, &value),
        &args,
    );
    let (n, nf, rest) = chain(at, fuel - 1, &next)?;
    Some((
        n + 1,
        nf,
        DefinitionPath::Delta {
            h: h.clone(),
            steps,
            c: *c,
            us: us.clone(),
            args,
            cv,
            value,
            hint,
            rest: Box::new(rest),
        },
    ))
}

// fv/Proof/Families/NestedPublicNormalCertificate.lean normAt
pub fn norm_at(at: At, fuel: Nat, e: &Expr) -> Option<(Expr, NormalAt)> {
    if fuel > NORMALIZATION_LIMIT {
        return None;
    }
    if let Some((nf, h)) = head_norm(at.stage, at.ps, fuel, e) {
        return Some((nf, NormalAt::Head(h)));
    }
    let (n, nf, p) = chain(at, fuel, e)?;
    Some((nf, NormalAt::Path(n, p)))
}

/// `instLitOf`: the container reading of a key, `(nI, cty)`.
pub fn inst_lit_of(ctx: &NestCtx, hi: Nat, key: &NestKey) -> Option<(Nat, Expr)> {
    let Some(ConstantInfo::IndInfo(cv, _)) = (ctx.find)(key.cname) else {
        return None;
    };
    if key.lvls.len() != cv.level_params.len() || expr::former_def_headed(&cv) {
        return None;
    }
    expr::strip_pis(len(key.ds.len()), &cv.ty)?;
    let cty = expr::inst_pis_with(
        &key.ds,
        &expr::instantiate_level_params(&cv.level_params, &key.lvls, &cv.ty),
    )?;
    let (bs, res) = expr::pi_binders(&cty);
    let Expr::Sort(s) = res else { return None };
    if bs
        .iter()
        .any(|b| expr::nest_occ(&ctx.names, ctx.n_p, hi, b))
        || level::is_equiv(&s, &ctx.sort) != Some(true)
    {
        return None;
    }
    Some((len(bs.len()), cty))
}

fn grp_types(
    ctx: &NestCtx,
    hi: Nat,
    us: &[Level],
    ds: &[Expr],
    names: &[Name],
) -> Option<Vec<(Name, Expr)>> {
    names
        .iter()
        .map(|c| {
            let key = NestKey {
                cname: *c,
                lvls: us.to_vec(),
                ds: ds.to_vec(),
            };
            inst_lit_of(ctx, hi, &key).map(|q| (*c, q.1))
        })
        .collect()
}

impl WalkSearch<'_> {
    fn occ(&self, hi: Nat, e: &Expr) -> bool {
        expr::nest_occ(&self.ctx.names, self.ctx.n_p, hi, e)
    }

    // fieldP
    #[allow(clippy::too_many_arguments)]
    fn field(
        &self,
        g: Nat,
        n: Nat,
        act: &[NestKey],
        prog: &[NestHole],
        dep: Nat,
        kb: Nat,
        e: &Expr,
    ) -> Option<(NestFieldKind, Expr, WalkAt)> {
        if g == 0 || n == 0 {
            return None;
        }
        let ctx = self.ctx;
        let hi = pos::hi_at(ctx, len(prog.len()));
        // fieldConst
        if let Some((w, hw)) = norm_at(self.at, self.wfuel, e) {
            if !self.occ(hi, &w) {
                let nf = if self.occ(hi, e) {
                    w.clone()
                } else {
                    e.clone()
                };
                return Some((NestFieldKind::Ordinary, nf, WalkAt::Const { w, hw }));
            }
        }
        // piPre
        if let Expr::ForallE(a, b) = e {
            if let Some((w, hw)) = head_norm(self.at.stage, self.at.ps, self.wfuel, e) {
                if w == *e && self.occ(hi, e) && !self.occ(hi, a) {
                    let inner = expr::instantiate1(b, &expr::fvar(dep, (**a).clone()), 0);
                    let (k, nb, hb) =
                        self.field(g - 1, n - 1, act, prog, dep + 1, kb + 1, &inner)?;
                    let nf = expr::pi((**a).clone(), expr::abstract1(&nb, dep, 0));
                    return Some((
                        k,
                        nf,
                        WalkAt::Pi {
                            m: n - 1,
                            nb,
                            hw,
                            hb: Box::new(hb),
                        },
                    ));
                }
            }
        }
        let hn = head_norm(self.at.stage, self.at.ps, self.wfuel, e);
        if let Some((w, hw)) = &hn {
            if let Expr::FVar(i, _) = expr::get_app_fn(w) {
                let i = *i;
                let args = expr::get_app_args(w);
                let free = args.iter().all(|x| !self.occ(hi, x));
                let h0 = pos::hi_at(ctx, 0);
                // holePre
                if self.occ(hi, w) && ctx.n_p <= i && i < h0 && free {
                    let n_idx = get(&ctx.n_idxs, i - ctx.n_p).copied().unwrap_or(0);
                    if len(args.len()) == n_idx {
                        let k = if kb == 0 {
                            NestFieldKind::Recursive(i - ctx.n_p)
                        } else {
                            NestFieldKind::Reflexive(i - ctx.n_p)
                        };
                        return Some((
                            k,
                            w.clone(),
                            WalkAt::Hole {
                                w: w.clone(),
                                hw: hw.clone(),
                            },
                        ));
                    }
                }
                // frameHolePre
                let rev: Vec<&NestHole> = prog.iter().rev().collect();
                if self.occ(hi, w) && h0 <= i && i < hi && free {
                    if let Some(h) = get(&rev, i - h0) {
                        if len(args.len()) == h.n_idx {
                            let fh = WalkAt::FrameHole {
                                w: w.clone(),
                                hw: hw.clone(),
                            };
                            return Some((NestFieldKind::InProgress, w.clone(), fh));
                        }
                    }
                }
            }
        }
        // contPre
        let (c, us, literal) = match expr::get_app_fn(e) {
            Expr::Const(c, us) => (*c, us.clone(), ContLiteral::Head),
            _ => match e {
                Expr::LetE(_, v, b) if act.is_empty() && **b == Expr::BVar(0) => {
                    match expr::get_app_fn(v) {
                        Expr::Const(c, us) => (*c, us.clone(), ContLiteral::Let),
                        _ => return None,
                    }
                }
                _ => return None,
            },
        };
        let (w, hw) = hn?;
        let (n_pc, _) = pos::nest_container(ctx, c)?;
        let args = expr::get_app_args(&w);
        let ds = take(&args, n_pc);
        let key = NestKey {
            cname: c,
            lvls: us.clone(),
            ds: ds.clone(),
        };
        let (n_i, cty) = inst_lit_of(ctx, hi, &key)?;
        let ok = *expr::get_app_fn(&w) == Expr::Const(c, us.clone())
            && self.occ(hi, &w)
            && !ctx.names.contains(&c)
            && len(args.len()) == n_pc + n_i
            && args[count(n_pc).min(args.len())..]
                .iter()
                .all(|x| !self.occ(hi, x))
            && ds
                .iter()
                .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= hi)
            && ds.iter().all(|x| wscoped(hi, x))
            && prog_scoped(ctx, prog)
            && !act.contains(&key);
        if !ok {
            return None;
        }
        let stack = pos::nest_walk_stack(ctx, prog, &ds);
        let mut names = vec![c];
        names.extend(pos::nest_frame_mates(ctx, c));
        let grp = grp_types(ctx, pos::hi_at(ctx, len(stack.len())), &us, &ds, &names)?;
        let hfr = self.frame(g - 1, n - 1, act, &stack, &us, &ds, &grp)?;
        let t = WalkAt::Cont {
            m: n - 1,
            w: w.clone(),
            n_i,
            cty,
            grp,
            literal,
            hw,
            hfr: Box::new(hfr),
        };
        Some((NestFieldKind::Nested(kb != 0), w, t))
    }

    // teleP
    #[allow(clippy::too_many_arguments)]
    fn tele(
        &self,
        g: Nat,
        n: Nat,
        act: &[NestKey],
        prog: &[NestHole],
        base: Nat,
        n_f: Nat,
        j: Nat,
        cur: &Expr,
    ) -> Option<(Vec<NestFieldKind>, Vec<Expr>, Expr, WalkAt)> {
        if g == 0 {
            return None;
        }
        if n_f == 0 {
            return Some((vec![], vec![], cur.clone(), WalkAt::TeleNil));
        }
        let Expr::ForallE(a, b) = cur else {
            return None;
        };
        let (k, nd, ha) = self.field(g - 1, n, act, prog, base + j, 0, a)?;
        let next = expr::instantiate1(b, &expr::fvar(base + j, (**a).clone()), 0);
        let (mut ks, mut nds, res, hb) =
            self.tele(g - 1, n, act, prog, base, n_f - 1, j + 1, &next)?;
        ks.insert(0, k);
        nds.insert(0, nd);
        Some((
            ks,
            nds,
            res,
            WalkAt::TeleCons {
                m1: n,
                m3: n,
                ha: Box::new(ha),
                hb: Box::new(hb),
            },
        ))
    }

    // ctorsP
    #[allow(clippy::too_many_arguments)]
    pub fn ctors(
        &self,
        g: Nat,
        n: Nat,
        act: &[NestKey],
        prog: &[NestHole],
        hi: Nat,
        us: &[Level],
        ds: &[Expr],
        names: &[Name],
        holes: &[Expr],
        cs: &[(ConstantVal, Nat)],
    ) -> Option<WalkAt> {
        if g == 0 {
            return None;
        }
        let Some(((cv, n_f), rest)) = cs.split_first() else {
            return Some(WalkAt::CtorsNil);
        };
        if !level::name_nodup(&cv.level_params) {
            return None;
        }
        let crest = pos::nest_crest(
            names,
            us,
            ds,
            holes,
            &expr::instantiate_level_params(&cv.level_params, us, &cv.ty),
        )?;
        let (Expr::Sort(sv), hty) = infer(self.at, self.fuel, self.fuel.infer, hi, &crest)? else {
            return None;
        };
        let (ks, nds, cur, htele) = self.tele(g - 1, n, act, prog, hi, *n_f, 0, &crest)?;
        let closed = expr::close_telescope(&nds, hi, &cur);
        let u4 = (0..*n_f).any(|i| {
            get(&ks, i).cloned().unwrap_or(NestFieldKind::Ordinary) != NestFieldKind::Ordinary
                && expr::struct_used_later(&closed, 0, i)
        });
        let ok = !u4
            && pos::nest_res_head(&cur)
            && expr::get_app_args(&cur)
                .iter()
                .all(|x| !expr::nest_occ(&self.ctx.names, self.ctx.n_p, hi, x));
        if !ok {
            return None;
        }
        let row = pos::nest_ctor_nf(self.ctx, prog, hi, us, ds, cv, &nds, &cur);
        let hrow = (self.row)(&row)?;
        let hrest = self.ctors(g - 1, n, act, prog, hi, us, ds, names, holes, rest)?;
        Some(WalkAt::CtorsCons {
            m1: n,
            m2: n,
            sv,
            ks,
            nds,
            cur,
            hty,
            hrow,
            htele: Box::new(htele),
            hrest: Box::new(hrest),
        })
    }

    // frameP
    #[allow(clippy::too_many_arguments)]
    pub fn frame(
        &self,
        g: Nat,
        n: Nat,
        act: &[NestKey],
        prog: &[NestHole],
        us: &[Level],
        ds: &[Expr],
        grp: &[(Name, Expr)],
    ) -> Option<WalkAt> {
        if g == 0 {
            return None;
        }
        let ctx = self.ctx;
        let hi = pos::hi_at(ctx, len(prog.len()));
        let names: Vec<Name> = grp.iter().map(|p| p.0).collect();
        let ctors = pos::group_ctors(ctx, len(ds.len()), &names)?;
        let mut entries = vec![];
        for (name, _) in grp {
            let key = NestKey {
                cname: *name,
                lvls: us.to_vec(),
                ds: ds.to_vec(),
            };
            let (n_i, _) = inst_lit_of(ctx, hi, &key)?;
            let Some(ConstantInfo::IndInfo(cv, _)) = (ctx.find)(*name) else {
                return None;
            };
            let ty = expr::instantiate_level_params(&cv.level_params, us, &cv.ty);
            entries.push((n_i, spine(self.at, self.fuel, hi, &ty, ds)?));
        }
        let mut keys = pos::grp_keys(us, ds, grp);
        keys.extend(act.iter().cloned());
        let mut news: Vec<NestHole> = pos::grp_news(us, ds, hi, grp).into_iter().rev().collect();
        news.extend(prog.iter().cloned());
        let hwalk = self.ctors(
            g - 1,
            n,
            &keys,
            &news,
            hi + len(grp.len()),
            us,
            ds,
            &names,
            &pos::grp_holes(hi, grp),
            &ctors,
        )?;
        Some(WalkAt::Frame {
            m: n,
            entries,
            hwalk: Box::new(hwalk),
        })
    }

    /// `fieldsAtB` for `AbsCtorAt`.
    fn fields(&self, n_p: Nat, fvs: &[Expr]) -> Option<FieldsAt> {
        fvs.iter()
            .enumerate()
            .map(|(k, fv)| {
                match infer(
                    self.at,
                    self.fuel,
                    self.fuel.infer,
                    n_p + len(k),
                    &expr::fvar_type_d(fv),
                )? {
                    (Expr::Sort(u), t) => Some((u, t)),
                    _ => None,
                }
            })
            .collect()
    }

    // rootTeleB
    fn root_tele(
        &self,
        gas: Nat,
        m: Nat,
        holes: &[Expr],
        ctor: &(ConstantVal, Nat),
    ) -> Option<RootTeleAt> {
        let ctx = self.ctx;
        let lps: Vec<Level> = ctx.lps.iter().map(|n| Level::Param(*n)).collect();
        let crest = pos::nest_crest(
            &ctx.names,
            &lps,
            &ctx.params,
            holes,
            &expr::instantiate_level_params(&ctor.0.level_params, &lps, &ctor.0.ty),
        )?;
        let h0 = pos::hi_at(ctx, 0);
        let (ks, nds, cur, walk) = self.tele(gas, m, &[], &[], h0, ctor.1, 0, &crest)?;
        let nf = expr::close_telescope(&nds, h0, &cur);
        let (xs, _) = expr::open_pis_at_fvars(ctor.1, &nf, h0)?;
        let fields = self.fields(h0, &xs)?;
        Some(RootTeleAt {
            m,
            ks,
            nds,
            cur,
            walk,
            fields,
        })
    }

    // rootCertB (with the gate's `nselOf` fuels and `mfuel`)
    pub fn root(
        &self,
        gas: Nat,
        mfuel: Nat,
        p: &BlockShape,
        params: &[Expr],
        holes: &[Expr],
    ) -> Option<RootCertAt> {
        let lps: Vec<Level> = p.lps().into_iter().map(Level::Param).collect();
        let names = p.member_names();
        let nsel = |cs: &[(ConstantVal, Nat)]| {
            cs.iter()
                .filter_map(|x| {
                    let inst = expr::instantiate_level_params(&x.0.level_params, &lps, &x.0.ty);
                    pos::nest_crest(&names, &lps, params, holes, &inst)
                        .map(|c| expr::whnf_walk_fuel(&c))
                })
                .fold(expr::FUEL_SLACK, |a, b| a.min(b))
        };
        let mut walks = vec![];
        for m in &p.members {
            let n = nsel(&m.ctors);
            let walk = self.ctors(
                gas,
                n,
                &[],
                &[],
                pos::hi_at(self.ctx, 0),
                &lps,
                params,
                &names,
                holes,
                &m.ctors,
            )?;
            walks.push((n, walk));
        }
        let fields = p
            .members
            .iter()
            .map(|m| {
                m.ctors
                    .iter()
                    .map(|c| self.root_tele(gas, mfuel, holes, c))
                    .collect()
            })
            .collect::<Option<Vec<Vec<_>>>>()?;
        Some(RootCertAt { walks, fields })
    }

    // seedB (at the gate's `seedFuelOf`)
    pub fn seed(&self, gas: Nat, s: &(NestKey, Nat)) -> Option<SeedCertAt> {
        let ctx = self.ctx;
        let h0 = pos::hi_at(ctx, 0);
        let (n_i, cty) = inst_lit_of(ctx, h0, &s.0)?;
        let n =
            s.0.ds
                .iter()
                .fold(expr::FUEL_SLACK, |a, d| a.max(expr::whnf_walk_fuel(d)));
        let mut names = vec![s.0.cname];
        names.extend(pos::nest_frame_mates(ctx, s.0.cname));
        let grp = grp_types(ctx, h0, &s.0.lvls, &s.0.ds, &names)?;
        let walk = self.frame(gas, n, &[], &[], &s.0.lvls, &s.0.ds, &grp)?;
        Some(SeedCertAt {
            n_i,
            cty,
            n,
            grp,
            walk,
        })
    }
}
