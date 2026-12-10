//! A recursor rule's iota readings (`Kernel/Inductives/IotaEq.lean`,
//! `Kernel/Inductives/IotaRead.lean`).

use crate::env::{ConstantVal, RecRule, RecRuleFire};
use crate::expr::{self, Expr};
use crate::level::Level;
use crate::{Name, Nat};

// Kernel/Inductives/IotaEq.lean motiveLevel?
#[allow(clippy::int_plus_one)] // the source's guard, `nIdx + 1 ≤ k`
pub fn motive_level(pre: &[Expr], n_idx: Nat, body: &Expr) -> Option<Level> {
    match expr::get_app_fn(body) {
        Expr::BVar(k) => {
            let k = *k;
            let len = pre.len() as Nat;
            if n_idx + 1 <= k && k < n_idx + 1 + len {
                let at = (len.saturating_sub(1)).saturating_sub(k - (n_idx + 1));
                match expr::pi_result(&pre.get(at as usize).cloned().unwrap_or_default()) {
                    Expr::Sort(u) => Some(u.clone()),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

/// A recursor's frame: the rule prefix, the index and major domains, the body and the motive's
/// sort level.
pub type IotaFrame = (Vec<Expr>, Vec<Expr>, Expr, Level);

// Kernel/Inductives/IotaEq.lean iotaFrame
pub fn iota_frame(cv: &ConstantVal, m_i: Nat, r_p: Nat) -> Option<IotaFrame> {
    let (pre, rest) = expr::strip_pis(r_p, &cv.ty)?;
    let (doms, body) = expr::strip_pis(m_i.saturating_sub(r_p) + 1, &rest)?;
    let u = motive_level(&pre, m_i.saturating_sub(r_p), &body)?;
    Some((pre, doms, body, u))
}

/// `Kernel/Inductives/IotaEq.lean` `IotaParts`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct IotaParts {
    pub field_doms: Vec<Expr>,
    pub idx: Vec<Expr>,
    pub us: Vec<Level>,
    pub params: Vec<Expr>,
}

// Kernel/Inductives/IotaEq.lean Expr.piTele
pub fn pi_tele(e: &Expr) -> (Nat, Expr) {
    match e {
        Expr::ForallE(_, b) => {
            let (n, body) = pi_tele(b);
            (n + 1, body)
        }
        e => (0, e.clone()),
    }
}

// Kernel/Inductives/IotaEq.lean minorsOf
pub fn minors_of(pre: &[Expr], mot: Nat) -> Vec<Nat> {
    (0..pre.len() as Nat)
        .filter(|q| {
            let (n, body) = pi_tele(&pre.get(*q as usize).cloned().unwrap_or_default());
            match expr::get_app_fn(&body) {
                Expr::BVar(m) => mot < *q && *m == n + (q.saturating_sub(1)).saturating_sub(mot),
                _ => false,
            }
        })
        .collect()
}

// Kernel/Inductives/IotaEq.lean iotaPartsOf
pub fn iota_parts_of(
    cv: &ConstantVal,
    m_i: Nat,
    r_p: Nat,
    i: Nat,
    rl: &RecRule,
) -> Option<IotaParts> {
    let n_f = rl.nfields;
    let n_idx = m_i.saturating_sub(r_p);
    let (pre, doms, body, _) = iota_frame(cv, m_i, r_p)?;
    let Expr::BVar(k) = expr::get_app_fn(&body) else {
        return None;
    };
    let q = *minors_of(&pre, (r_p + n_idx).saturating_sub(*k)).get(i as usize)?;
    let (fd, inner) = expr::strip_pis(n_f, &pre.get(q as usize).cloned().unwrap_or_default())?;
    let dom = doms.get(n_idx as usize).cloned().unwrap_or_default();
    let Expr::Const(_, us) = expr::get_app_fn(&dom) else {
        return None;
    };
    let args = expr::get_app_args(&dom);
    let lift = r_p.saturating_sub(q);
    let (n_ih, concl) = pi_tele(&inner);
    let idx = expr::get_app_args(&concl)
        .into_iter()
        .take(n_idx as usize)
        .map(|a| expr::lift_loose_bvars(lift, n_f, &expr::drop_vars(n_ih, &a)))
        .collect();
    let keep = args.len().saturating_sub(n_idx as usize);
    Some(IotaParts {
        field_doms: fd
            .iter()
            .enumerate()
            .map(|(j, d)| expr::lift_loose_bvars(lift, j as Nat, d))
            .collect(),
        idx,
        us: us.clone(),
        params: args[..keep]
            .iter()
            .map(|a| expr::drop_vars(n_idx, a))
            .collect(),
    })
}

// Kernel/Inductives/IotaRead.lean RecRule.ctorLevels
pub fn rec_rule_ctor_levels(rl: &RecRule, ctor_lps: &[Name]) -> Vec<Level> {
    match &rl.fire {
        RecRuleFire::Nested(lvls, _) => lvls.clone(),
        RecRuleFire::Levels(lvls) => lvls.clone(),
        RecRuleFire::Plain => ctor_lps.iter().map(|n| Level::Param(*n)).collect(),
    }
}

// Kernel/Inductives/IotaRead.lean RecRule.iotaParams
pub fn rec_rule_iota_params(rl: &RecRule, r_p: Nat, cn_p: Nat) -> Vec<Expr> {
    match &rl.fire {
        RecRuleFire::Nested(_, pins) => pins.clone(),
        _ => (0..cn_p.min(r_p))
            .map(|i| expr::bvar(r_p - 1 - i))
            .collect(),
    }
}

// Kernel/Inductives/IotaRead.lean iotaPartsAt
pub fn iota_parts_at(
    cvj: &ConstantVal,
    cn_p: Nat,
    m_i: Nat,
    r_p: Nat,
    rl: &RecRule,
) -> Option<IotaParts> {
    let lvls = rec_rule_ctor_levels(rl, &cvj.level_params);
    let params = rec_rule_iota_params(rl, r_p, cn_p);
    let (_, ctor_body) = expr::strip_pis(
        cn_p,
        &expr::instantiate_level_params(&cvj.level_params, &lvls, &cvj.ty),
    )?;
    let rev: Vec<Expr> = params.iter().rev().cloned().collect();
    let (field_doms, concl) =
        expr::strip_pis(rl.nfields, &expr::instantiate_lift(&ctor_body, &rev, 0))?;
    let indices: Vec<Expr> = expr::get_app_args(&concl)
        .into_iter()
        .skip(cn_p as usize)
        .collect();
    if !(params.len() as Nat == cn_p
        && r_p <= m_i
        && indices.len() as Nat == m_i.saturating_sub(r_p))
    {
        return None;
    }
    Some(IotaParts {
        field_doms,
        idx: indices,
        us: lvls,
        params,
    })
}
