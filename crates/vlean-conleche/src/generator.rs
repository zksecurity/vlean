//! The recursor generator and the recursor checks' pure parts
//! (`Kernel/Inductives/GenRec.lean`, `Kernel/Inductives/RecCheck.lean`,
//! `Kernel/Inductives/StreamRecs.lean`, `Kernel/Inductives/StructParts.lean`,
//! `Kernel/Inductives/BlockRec.lean`).

use crate::classes::{self, BlockShape, ClassRead, ClassSlot, TargetMajor};
use crate::env::{ConstantVal, RecRuleFire};
use crate::expr::{self, Expr};
use crate::level::{self, Level};
use crate::{add, count, len, sub, CheckError, Name, Nat};

/// `Kernel/Inductives/GenRec.lean` `ClassField`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClassField {
    Ordinary,
    Recursive(Nat, Nat),
}

/// `Kernel/Inductives/GenRec.lean` `ClassCtor`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct ClassCtor {
    pub cv: ConstantVal,
    pub n_f: Nat,
    pub kinds: Vec<ClassField>,
    pub ty_d: Expr,
    pub ty_n: Expr,
}

/// `Kernel/Inductives/GenRec.lean` `ClassGen`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ClassGen {
    pub n_p: Nat,
    pub params: Vec<Expr>,
    pub cls: Vec<TargetMajor>,
    pub former_tys: Vec<Expr>,
    pub slots: Vec<ClassSlot>,
    pub ctors: Vec<Vec<ClassCtor>>,
    pub elim: Level,
    pub pre: Vec<Expr>,
}

fn kind_at(kinds: &[ClassField], i: usize) -> ClassField {
    kinds.get(i).cloned().unwrap_or(ClassField::Ordinary)
}

fn get_d<T: Clone + Default>(xs: &[T], i: usize) -> T {
    xs.get(i).cloned().unwrap_or_default()
}

/// Lean's `xs.getD n default` at a `Nat` position.
fn get_n<T: Clone + Default>(xs: &[T], n: Nat) -> T {
    crate::get(xs, n).cloned().unwrap_or_default()
}

// Kernel/Inductives/GenRec.lean classBinder
pub fn class_binder(x: &Expr) -> Expr {
    expr::fvar_type_d(x)
}

impl ClassGen {
    // Kernel/Inductives/GenRec.lean ClassGen.binder
    pub fn binder(&self, x: &Expr) -> Expr {
        expr::fvar_type_d(x)
    }

    // Kernel/Inductives/GenRec.lean ClassGen.slotVar
    pub fn slot_var(&self, s: Nat) -> Expr {
        expr::fvar(add(self.n_p, s), expr::sort0())
    }

    // Kernel/Inductives/GenRec.lean ClassGen.motVar
    pub fn mot_var(&self, c: Nat) -> Expr {
        let rd = ClassRead {
            slots: self.slots.clone(),
            rec_cls: vec![],
        };
        self.slot_var(classes::motive_slot(&rd, c).unwrap_or(0))
    }

    // Kernel/Inductives/GenRec.lean ClassGen.major
    pub fn major(&self, c: Nat, d: Nat) -> Option<(Vec<Expr>, Expr)> {
        let ci = get_n(&self.cls, c);
        let ty = expr::inst_pis_with(&ci.ds, &get_n(&self.former_tys, c))?;
        let (ifs, _) = expr::open_pis_at_fvars(ci.n_idx, &ty, d)?;
        let mut args = ci.ds.clone();
        args.extend(ifs.iter().cloned());
        Some((ifs, expr::mk_app_n(expr::cnst(ci.ind, ci.lvls), &args)))
    }

    // Kernel/Inductives/GenRec.lean ClassGen.motiveTy
    pub fn motive_ty(&self, c: Nat, d: Nat) -> Option<Expr> {
        let (ifs, maj) = self.major(c, d)?;
        let doms: Vec<Expr> = ifs.iter().map(class_binder).collect();
        Some(expr::close_telescope(
            &doms,
            d,
            &expr::pi(maj, expr::sort(self.elim.clone())),
        ))
    }

    // Kernel/Inductives/GenRec.lean ClassGen.ihParts
    pub fn ih_parts(&self, t: Nat, tele: Nat, w: &Expr, d: Nat) -> Option<(Vec<Expr>, Vec<Expr>)> {
        let (xs, leaf) = expr::open_pis_at_fvars(tele, w, d)?;
        let n_pc = count(get_n(&self.cls, t).n_pc);
        let args = expr::get_app_args(&leaf);
        Some((xs, args.into_iter().skip(n_pc).collect()))
    }

    // Kernel/Inductives/GenRec.lean ClassGen.minorTy
    pub fn minor_ty(&self, c: Nat, x: &ClassCtor, d: Nat) -> Option<Expr> {
        let ci = get_n(&self.cls, c);
        let (fvs, res) = expr::open_pis_at_fvars(x.n_f, &x.ty_d, d)?;
        let ws = expr::target_pi_doms_with(&fvs, &x.ty_n)?;
        let recs: Vec<(usize, Nat, Nat)> = (0..count(x.n_f))
            .filter_map(|i| match kind_at(&x.kinds, i) {
                ClassField::Recursive(t, tele) => Some((i, t, tele)),
                ClassField::Ordinary => None,
            })
            .collect();
        let ihs = (0..recs.len())
            .map(|l| {
                let (i, t, tele) = recs[l];
                let e = add(add(d, x.n_f), len(l));
                let (xs, idx) = self.ih_parts(t, tele, &get_d(&ws, i), e)?;
                let doms: Vec<Expr> = xs.iter().map(|v| self.binder(v)).collect();
                let mut args = idx;
                args.push(expr::mk_app_n(get_d(&fvs, i), &xs));
                Some(expr::close_telescope(
                    &doms,
                    e,
                    &expr::mk_app_n(self.mot_var(t), &args),
                ))
            })
            .collect::<Option<Vec<Expr>>>()?;
        let mut concl_args: Vec<Expr> = expr::get_app_args(&res)
            .into_iter()
            .skip(count(ci.n_pc))
            .collect();
        let mut ctor_args = ci.ds.clone();
        ctor_args.extend(fvs.iter().cloned());
        concl_args.push(expr::mk_app_n(
            expr::cnst(x.cv.name, ci.lvls.clone()),
            &ctor_args,
        ));
        let concl = expr::mk_app_n(self.mot_var(c), &concl_args);
        let mut doms: Vec<Expr> = fvs.iter().map(|v| self.binder(v)).collect();
        doms.extend(ihs);
        Some(expr::close_telescope(&doms, d, &concl))
    }

    // Kernel/Inductives/GenRec.lean ClassGen.prefixBinders
    pub fn prefix_binders(&self) -> Option<Vec<Expr>> {
        let slot_bs = (0..self.slots.len())
            .map(|s| {
                let d = add(self.n_p, len(s));
                match get_d(&self.slots, s) {
                    ClassSlot::Motive(_) => {
                        let c = (0..s)
                            .filter(|s2| matches!(get_d(&self.slots, *s2), ClassSlot::Motive(_)))
                            .count();
                        let c = len(c);
                        self.motive_ty(c, d)
                    }
                    ClassSlot::Minor(c, ctor, _) => {
                        let ctors: Vec<ClassCtor> = get_n(&self.ctors, c);
                        let x = ctors.into_iter().find(|x| x.cv.name == ctor)?;
                        self.minor_ty(c, &x, d)
                    }
                }
            })
            .collect::<Option<Vec<Expr>>>()?;
        let mut out: Vec<Expr> = self.params.iter().map(|v| self.binder(v)).collect();
        out.extend(slot_bs);
        Some(out)
    }
}

// Kernel/Inductives/GenRec.lean classGenRecTy
pub fn class_gen_rec_ty(g: &ClassGen, c: Nat) -> Option<Expr> {
    let pre = &g.pre;
    let r_p = len(pre.len());
    let (ifs, maj) = g.major(c, r_p)?;
    let t = expr::fvar(add(r_p, len(ifs.len())), maj.clone());
    let mut doms = pre.clone();
    doms.extend(ifs.iter().map(|v| g.binder(v)));
    doms.push(maj);
    let mut args = ifs;
    args.push(t);
    Some(expr::close_telescope(
        &doms,
        0,
        &expr::mk_app_n(g.mot_var(c), &args),
    ))
}

// Kernel/Inductives/GenRec.lean classGenRule
pub fn class_gen_rule(
    g: &ClassGen,
    rec_of: &dyn Fn(Nat) -> Option<Name>,
    rlvls: &[Level],
    c: Nat,
    x: &ClassCtor,
) -> Option<Expr> {
    let pre = &g.pre;
    let r_p = len(pre.len());
    let s = g.slots.iter().position(|sl| match sl {
        ClassSlot::Minor(c2, ctor, _) => *c2 == c && *ctor == x.cv.name,
        _ => false,
    })?;
    let s = len(s);
    let (fvs, _) = expr::open_pis_at_fvars(x.n_f, &x.ty_d, r_p)?;
    let ws = expr::target_pi_doms_with(&fvs, &x.ty_n)?;
    let pvars: Vec<Expr> = (0..r_p)
        .map(|i| {
            if i < g.n_p {
                get_n(&g.params, i)
            } else {
                g.slot_var(sub(i, g.n_p))
            }
        })
        .collect();
    let mut ihs = Vec::new();
    for i in 0..count(x.n_f) {
        match kind_at(&x.kinds, i) {
            ClassField::Ordinary => {}
            ClassField::Recursive(t, tele) => {
                let f = get_d(&fvs, i);
                let (xs, idx) = g.ih_parts(t, tele, &get_d(&ws, i), add(r_p, x.n_f))?;
                let r = rec_of(t)?;
                let mut args = pvars.clone();
                args.extend(idx);
                args.push(expr::mk_app_n(f, &xs));
                let doms: Vec<Expr> = xs.iter().map(|v| g.binder(v)).collect();
                let body = expr::mk_app_n(expr::cnst(r, rlvls.to_vec()), &args);
                ihs.push(expr::close_lams(&doms, add(r_p, x.n_f), &body));
            }
        }
    }
    let mut doms = pre.clone();
    doms.extend(fvs.iter().map(|v| g.binder(v)));
    let mut args = fvs;
    args.extend(ihs);
    Some(expr::close_lams(
        &doms,
        0,
        &expr::mk_app_n(g.slot_var(s), &args),
    ))
}

// Kernel/Inductives/GenRec.lean ClassSlot.isMinor
pub fn is_minor(s: &ClassSlot) -> bool {
    match s {
        ClassSlot::Minor(..) => true,
        ClassSlot::Motive(_) => false,
    }
}

// Kernel/Inductives/GenRec.lean classMinorSlot
pub fn class_minor_slot(
    rd: &ClassRead,
    c: Nat,
    ctor: Name,
) -> Result<(Nat, Vec<(Nat, Nat)>), CheckError> {
    let hits: Vec<(Nat, Vec<(Nat, Nat)>)> = (0..rd.slots.len())
        .filter_map(|s| match rd.slots.get(s) {
            Some(ClassSlot::Minor(c2, ctor2, ihs)) => {
                if *c2 == c && *ctor2 == ctor {
                    Some((len(s), ihs.clone()))
                } else {
                    None
                }
            }
            _ => None,
        })
        .collect();
    match hits.as_slice() {
        [x] => Ok(x.clone()),
        _ => Err(CheckError::Invalid(format!(
            "generated recursor: the recursors' prefix does not have exactly one minor premise \
             for {ctor} (official: invalid recursor)"
        ))),
    }
}

// Kernel/Inductives/GenRec.lean classFieldsOf
pub fn class_fields_of(
    p: &BlockShape,
    ctor: Name,
    ihs: &[(Nat, Nat)],
    i: Nat,
    fs: &[Expr],
) -> Result<Vec<ClassField>, CheckError> {
    let Some((f, fs)) = fs.split_first() else {
        return Ok(vec![]);
    };
    let w = expr::fvar_type_d(f);
    let hits: Vec<&(Nat, Nat)> = ihs.iter().filter(|h| h.0 == i).collect();
    let k = match (expr::nest_occ(&p.member_names(), 0, 0, &w), hits.as_slice()) {
        (false, []) => ClassField::Ordinary,
        (true, [(_, t)]) => ClassField::Recursive(*t, len(expr::pi_binders(&w).0.len())),
        _ => {
            return Err(CheckError::Invalid(format!(
                "generated recursor: the inductive hypotheses of {ctor}'s minor premise are not \
                 its recursive fields (official: invalid recursor)"
            )))
        }
    };
    let mut ks = class_fields_of(p, ctor, ihs, add(i, 1), fs)?;
    ks.insert(0, k);
    Ok(ks)
}

// Kernel/Inductives/GenRec.lean classRecOf
pub fn class_rec_of(rec_cls: &[Nat], cv_gs: &[ConstantVal], t: Nat) -> Option<Name> {
    (0..cv_gs.len())
        .find(|r| rec_cls.get(*r).copied().unwrap_or(0) == t)
        .map(|r| get_d(cv_gs, r).name)
}

// Kernel/Inductives/StructParts.lean structElimLevel
pub fn struct_elim_level(elim: Name, large: bool) -> Level {
    if large {
        Level::Param(elim)
    } else {
        Level::Zero
    }
}

// Kernel/Inductives/RecCheck.lean recKExpected
pub fn rec_k_expected(p: &BlockShape, m: &TargetMajor) -> bool {
    match (m.member, m.ctors.as_slice()) {
        (Some(_), [c]) => p.k() == 1 && p.is_prop && c.1 == 0,
        _ => false,
    }
}

// Kernel/Inductives/RecCheck.lean auxRuleFire
pub fn aux_rule_fire(m: &TargetMajor, r_p: Nat) -> RecRuleFire {
    RecRuleFire::Nested(
        m.lvls.clone(),
        m.ds.iter()
            .map(|x| expr::abstract_prefix(r_p, 0, x))
            .collect(),
    )
}

// Kernel/Inductives/StreamRecs.lean generatedFire
pub fn generated_fire(m: &TargetMajor, r_p: Nat) -> RecRuleFire {
    match m.member {
        None => aux_rule_fire(m, r_p),
        Some(_) => RecRuleFire::Plain,
    }
}

// Kernel/Inductives/StreamRecs.lean streamNestedOk
pub fn stream_nested_ok(ty: &Expr, m_i: Nat, r_p: Nat, fire: &RecRuleFire) -> bool {
    match fire {
        RecRuleFire::Plain => true,
        RecRuleFire::Levels(_) => true,
        RecRuleFire::Nested(lvls, pins) => match expr::strip_pis(m_i, ty) {
            Some((_, Expr::ForallE(dom, _))) => {
                let heads = match expr::get_app_fn(&dom) {
                    Expr::Const(_, us) => us == lvls,
                    _ => false,
                };
                let n = m_i.saturating_sub(r_p);
                let mut want: Vec<Expr> = pins
                    .iter()
                    .map(|x| expr::lift_loose_bvars(n, 0, x))
                    .collect();
                want.extend((0..n).map(|i| expr::bvar(sub(sub(n, 1), i))));
                heads && expr::get_app_args(&dom) == want
            }
            _ => false,
        },
    }
}

// Kernel/Inductives/BlockRec.lean blockLargeElimAllowed
pub fn block_large_elim_allowed(p: &BlockShape, nested: bool) -> bool {
    level::is_never_zero(&p.res_sort)
        || (p.large && p.k() == 1 && !nested && (p.num_ctors() == 0 || p.num_ctors() == 1))
}
