//! The block's shape and the class reader (`Kernel/Inductives/BlockShape.lean`,
//! `Kernel/Inductives/ClassRead.lean`, the class helpers of `Kernel/Inductives/GenRec.lean` and
//! `Kernel/Inductives/RecCheck.lean`).

use crate::env::{ConstantInfo, ConstantVal, FEnv, RecRule};
use crate::expr::{self, Expr};
use crate::level::Level;
use crate::positivity::{self, NestCtorNf, NestCtx, NestKey};
use crate::{add, count, len, CheckError, Name, Nat, ANONYMOUS};

/// `Kernel/Inductives/BlockShape.lean` `MemberShape`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct MemberShape {
    pub cv_t: ConstantVal,
    pub declared: ConstantVal,
    pub n_idx: Nat,
    pub ctors: Vec<(ConstantVal, Nat)>,
}

/// `Kernel/Inductives/BlockShape.lean` `RecShape`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct RecShape {
    pub cv_r: ConstantVal,
    pub r_p: Nat,
    pub m_i: Nat,
    pub tgt: Nat,
    pub rules: Vec<RecRule>,
    pub is_k: bool,
}

/// `Kernel/Inductives/BlockShape.lean` `BlockShape`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BlockShape {
    pub members: Vec<MemberShape>,
    pub recs: Vec<RecShape>,
    pub n_p: Nat,
    pub elim: Name,
    pub res_sort: Level,
    pub large: bool,
    pub is_prop: bool,
}

impl BlockShape {
    // Kernel/Inductives/BlockShape.lean BlockShape.k
    pub fn k(&self) -> Nat {
        len(self.members.len())
    }

    // Kernel/Inductives/BlockShape.lean BlockShape.numCtors (numCtorsOf)
    pub fn num_ctors(&self) -> Nat {
        self.members
            .iter()
            .fold(0, |n, m| add(n, len(m.ctors.len())))
    }

    // Kernel/Inductives/BlockShape.lean BlockShape.memberNames
    pub fn member_names(&self) -> Vec<Name> {
        self.members.iter().map(|m| m.cv_t.name).collect()
    }

    // Kernel/Inductives/BlockShape.lean BlockShape.nIdxs
    pub fn n_idxs(&self) -> Vec<Nat> {
        self.members.iter().map(|m| m.n_idx).collect()
    }

    // Kernel/Inductives/BlockShape.lean BlockShape.lps
    pub fn lps(&self) -> Vec<Name> {
        self.members
            .first()
            .map(|m| m.cv_t.level_params.clone())
            .unwrap_or_default()
    }

    // Kernel/Inductives/BlockShape.lean BlockShape.formers
    pub fn formers(&self) -> Vec<ConstantVal> {
        self.members.iter().map(|m| m.cv_t.clone()).collect()
    }
}

// Kernel/Inductives/BlockShape.lean MemberShape.structCtor?
pub fn struct_ctor(ms: &MemberShape) -> Option<(ConstantVal, Nat)> {
    match ms.ctors.as_slice() {
        [c] => {
            if ms.n_idx == 0 {
                Some(c.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `Kernel/Inductives/ClassRead.lean` `ClassKey`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ClassKey {
    pub ind: Name,
    pub lvls: Vec<Level>,
    pub ds: Vec<Expr>,
}

/// `Inhabited ClassKey`.
impl Default for ClassKey {
    fn default() -> ClassKey {
        ClassKey {
            ind: ANONYMOUS,
            lvls: vec![],
            ds: vec![],
        }
    }
}

/// `Kernel/Inductives/ClassRead.lean` `ClassSlot`; `Inhabited` is `motive default`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClassSlot {
    Motive(ClassKey),
    Minor(Nat, Name, Vec<(Nat, Nat)>),
}

impl Default for ClassSlot {
    fn default() -> ClassSlot {
        ClassSlot::Motive(ClassKey::default())
    }
}

/// `Kernel/Inductives/ClassRead.lean` `ClassRead`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct ClassRead {
    pub slots: Vec<ClassSlot>,
    pub rec_cls: Vec<Nat>,
}

/// `Kernel/Inductives/RecCheck.lean` `TargetMajor`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TargetMajor {
    pub ind: Name,
    pub lvls: Vec<Level>,
    pub ds: Vec<Expr>,
    pub n_pc: Nat,
    pub n_idx: Nat,
    pub ctors: Vec<(ConstantVal, Nat)>,
    pub member: Option<Nat>,
    pub nfs: Vec<NestCtorNf>,
    pub pfvs: Vec<Expr>,
}

/// `Inhabited TargetMajor`.
impl Default for TargetMajor {
    fn default() -> TargetMajor {
        TargetMajor {
            ind: ANONYMOUS,
            lvls: vec![],
            ds: vec![],
            n_pc: 0,
            n_idx: 0,
            ctors: vec![],
            member: None,
            nfs: vec![],
            pfvs: vec![],
        }
    }
}

fn is_motive(s: Option<&ClassSlot>) -> bool {
    matches!(s, Some(ClassSlot::Motive(_)))
}

// Kernel/Inductives/ClassRead.lean ClassRead.classes
pub fn classes(r: &ClassRead) -> Vec<ClassKey> {
    r.slots
        .iter()
        .filter_map(|s| match s {
            ClassSlot::Motive(k) => Some(k.clone()),
            _ => None,
        })
        .collect()
}

// Kernel/Inductives/ClassRead.lean ClassRead.motiveSlot
pub fn motive_slot(r: &ClassRead, c: Nat) -> Option<Nat> {
    let ms: Vec<Nat> = (0..r.slots.len())
        .filter(|s| is_motive(r.slots.get(*s)))
        .map(len)
        .collect();
    crate::get(&ms, c).copied()
}

// Kernel/Inductives/ClassRead.lean classOfMotiveVar
pub fn class_of_motive_var(n_p: Nat, mot_pos: &[Nat], p: Nat) -> Option<Nat> {
    if n_p <= p {
        mot_pos
            .iter()
            .position(|x| *x == crate::sub(p, n_p))
            .map(len)
    } else {
        None
    }
}

// Kernel/Inductives/ClassRead.lean classReadMinor
pub fn class_read_minor(n_p: Nat, mot_pos: &[Nat], d: Nat, dom: &Expr) -> Option<ClassSlot> {
    let n = len(expr::pi_binders(dom).0.len());
    let (fvs, concl) = expr::open_pis_at_fvars(n, dom, d)?;
    let Expr::FVar(p, _) = expr::get_app_fn(&concl) else {
        return None;
    };
    let c = class_of_motive_var(n_p, mot_pos, *p)?;
    let last = expr::get_app_args(&concl).last()?.clone();
    let Expr::Const(ctor, _) = expr::get_app_fn(&last) else {
        return None;
    };
    let ihs = (0..fvs.len())
        .filter_map(|q| {
            let ty = expr::fvar_type_d(&fvs.get(q).cloned().unwrap_or_default());
            let res = expr::pi_result(&ty);
            match expr::get_app_fn(res) {
                Expr::FVar(p2, _) => match class_of_motive_var(n_p, mot_pos, *p2) {
                    Some(t) => match expr::get_app_args(res).last() {
                        Some(a) => match expr::get_app_fn(a) {
                            Expr::FVar(f, _) => {
                                if d <= *f {
                                    Some((crate::sub(*f, d), t))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        },
                        None => None,
                    },
                    None => None,
                },
                _ => None,
            }
        })
        .collect();
    Some(ClassSlot::Minor(c, *ctor, ihs))
}

// Kernel/Inductives/ClassRead.lean classReadSlots
pub fn class_read_slots(
    n_pc: &dyn Fn(Name) -> Nat,
    np: Nat,
    n: Nat,
    mot_pos: &[Nat],
    d: Nat,
    e: &Expr,
) -> Option<Vec<ClassSlot>> {
    match (n, e) {
        (0, _) => Some(vec![]),
        (n, Expr::ForallE(dom, body)) => {
            let slot = match expr::pi_result(dom) {
                Expr::Sort(_) => {
                    let (bs, _) = expr::pi_binders(dom);
                    let mdom = bs.last()?;
                    let Expr::Const(i, us) = expr::get_app_fn(mdom) else {
                        return None;
                    };
                    let args = expr::get_app_args(mdom);
                    let take = count(n_pc(*i)).min(args.len());
                    ClassSlot::Motive(ClassKey {
                        ind: *i,
                        lvls: us.clone(),
                        ds: args[..take].to_vec(),
                    })
                }
                _ => class_read_minor(np, mot_pos, d, dom)?,
            };
            let mut mot_pos2 = mot_pos.to_vec();
            if let ClassSlot::Motive(_) = slot {
                mot_pos2.push(d.saturating_sub(np));
            }
            let body = expr::instantiate1(body, &expr::fvar(d, (**dom).clone()), 0);
            let mut rest =
                class_read_slots(n_pc, np, crate::sub(n, 1), &mot_pos2, add(d, 1), &body)?;
            rest.insert(0, slot);
            Some(rest)
        }
        _ => None,
    }
}

// Kernel/Inductives/ClassRead.lean classRead
pub fn class_read(n_p: Nat, n_pc: &dyn Fn(Name) -> Nat, recs: &[RecShape]) -> Option<ClassRead> {
    let rc0 = recs.first()?;
    let (_, body) = expr::open_pis_at_fvars(n_p, &rc0.cv_r.ty, 0)?;
    let slots = class_read_slots(n_pc, n_p, rc0.r_p.saturating_sub(n_p), &[], n_p, &body)?;
    let mot_pos: Vec<Nat> = (0..slots.len())
        .filter(|s| is_motive(slots.get(*s)))
        .map(len)
        .collect();
    let rec_cls = recs
        .iter()
        .map(|rc| {
            let (_, concl) = expr::open_pis_at_fvars(add(rc.m_i, 1), &rc.cv_r.ty, 0)?;
            let Expr::FVar(p, _) = expr::get_app_fn(&concl) else {
                return None;
            };
            class_of_motive_var(n_p, &mot_pos, *p)
        })
        .collect::<Option<Vec<Nat>>>()?;
    Some(ClassRead { slots, rec_cls })
}

// Kernel/Inductives/RecCheck.lean targetCanonParams
pub fn target_canon_params(pfvs: &[Expr], e: &Expr) -> Expr {
    expr::replace_fvars(&|i| crate::get(pfvs, i).cloned(), e)
}

// Kernel/Inductives/GenRec.lean classKeyCanon
pub fn class_key_canon(params: &[Expr], k: &ClassKey) -> ClassKey {
    ClassKey {
        ds: k
            .ds
            .iter()
            .map(|x| target_canon_params(params, x))
            .collect(),
        ..k.clone()
    }
}

// Kernel/Inductives/GenRec.lean classNPcOf
pub fn class_n_pc_of(p: &BlockShape, fe: &FEnv, i: Name) -> Nat {
    if p.member_names().contains(&i) {
        p.n_p
    } else {
        match fe.find(i) {
            Some(ConstantInfo::IndInfo(_, caps)) => caps.nparams,
            _ => 0,
        }
    }
}

// Kernel/Inductives/GenRec.lean classKeyOf
pub fn class_key_of(n_p: Nat, params: &[Expr], k: &ClassKey) -> Result<ClassKey, CheckError> {
    let k = class_key_canon(params, k);
    if !k
        .ds
        .iter()
        .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= n_p)
    {
        return Err(CheckError::Invalid(
            "target rec: the major's parameters mention more than the recursor's parameters".into(),
        ));
    }
    Ok(k)
}

// Kernel/Inductives/GenRec.lean classSeeds
pub fn class_seeds(ctx: &NestCtx, holes: &[Expr], ms: &[TargetMajor]) -> Vec<(NestKey, Nat)> {
    ms.iter()
        .filter_map(|m| {
            if m.member.is_none() {
                Some(positivity::nest_seed_of(
                    ctx, holes, m.ind, &m.lvls, &m.ds, m.n_pc,
                ))
            } else {
                None
            }
        })
        .collect()
}

// Kernel/Inductives/RecCheck.lean targetAbs
pub fn target_abs(names: &[Name], lvls: &[Level], holes: &[Expr], e: &Expr) -> Expr {
    let go = |x: &Expr| target_abs(names, lvls, holes, x);
    match e {
        Expr::BVar(_) | Expr::FVar(..) | Expr::Sort(_) | Expr::Lit(_) => e.clone(),
        Expr::Const(n, us) => {
            if us.as_slice() == lvls {
                match names.iter().position(|x| x == n) {
                    Some(t) => holes.get(t).cloned().unwrap_or_else(|| e.clone()),
                    None => e.clone(),
                }
            } else {
                e.clone()
            }
        }
        Expr::App(a, b) => expr::app(go(a), go(b)),
        Expr::Lam(ty, body) => expr::lam(go(ty), go(body)),
        Expr::ForallE(ty, body) => expr::pi(go(ty), go(body)),
        Expr::LetE(ty, v, body) => expr::let_e(go(ty), go(v), go(body)),
        Expr::Proj(s, i, sub) => expr::proj(*s, *i, go(sub)),
    }
}

// Kernel/Inductives/RecCheck.lean targetHoles
pub fn target_holes(former_tys: &[Expr], base: Nat) -> Vec<Expr> {
    (0..former_tys.len())
        .map(|t| {
            expr::fvar(
                add(base, len(t)),
                former_tys.get(t).cloned().unwrap_or_default(),
            )
        })
        .collect()
}

// Kernel/Inductives/RecCheck.lean targetCtorAt
pub fn target_ctor_at(m: &TargetMajor, c: &ConstantVal) -> Expr {
    match m.member {
        Some(_) => c.ty.clone(),
        None => expr::instantiate_level_params(&c.level_params, &m.lvls, &c.ty),
    }
}
