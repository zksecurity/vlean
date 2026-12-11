//! Resolution, projection tables and iota readings
//! (`fv/Spec/Rules/Families/NestedPublicReadings.lean`).

use std::collections::BTreeMap;

use super::infer::{nat_slots, string_slots, LitSlot};
use super::{need, Check};
use crate::context::{Environment, StringPin};
use crate::env::{ConstantInfo, ConstantVal, Env, ProjTable, RecRule, RecRuleFire};
use crate::expr::{self, Expr, Literal};
use crate::iota::{self, IotaParts};
use crate::{len, Name, Nat};

/// fv/Spec/Rules/Families/NestedPublicReadings.lean ResolvesAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ResolvesAt {
    Sort,
    Bvar,
    Const,
    App(Box<ResolvesAt>, Box<ResolvesAt>),
    Pi(Box<ResolvesAt>, Box<ResolvesAt>),
    Lam(Box<ResolvesAt>, Box<ResolvesAt>),
    LetE(Box<ResolvesAt>, Box<ResolvesAt>, Box<ResolvesAt>),
    Proj(Box<ResolvesAt>),
    Nat(LitSlot),
    String(LitSlot),
}

// fv/Spec/Rules/Families/NestedPublicReadings.lean ResolvesAt
pub fn resolves_at(source: &Environment, view: &Env, e: &Expr, t: &ResolvesAt) -> Check {
    const J: &str = "ResolvesAt";
    let r = |e, t| resolves_at(source, view, e, t);
    match (t, e) {
        (ResolvesAt::Sort, Expr::Sort(_)) => Ok(()),
        (ResolvesAt::Bvar, Expr::BVar(_)) => Ok(()),
        (ResolvesAt::Const, Expr::Const(c, _)) => {
            need(view.find(*c).is_some(), J, "const", "stored")
        }
        (ResolvesAt::App(x, y), Expr::App(a, b))
        | (ResolvesAt::Pi(x, y), Expr::ForallE(a, b))
        | (ResolvesAt::Lam(x, y), Expr::Lam(a, b)) => {
            r(a, x)?;
            r(b, y)
        }
        (ResolvesAt::LetE(x, y, z), Expr::LetE(a, b, c)) => {
            r(a, x)?;
            r(b, y)?;
            r(c, z)
        }
        (ResolvesAt::Proj(x), Expr::Proj(c, _, a)) => {
            need(view.find(*c).is_some(), J, "proj", "stored")?;
            r(a, x)
        }
        (ResolvesAt::Nat(l), Expr::Lit(Literal::NatVal(_))) => {
            need(source.nat_address.at(l.slot), J, "nat", "address")?;
            need(
                source.const_type_at(l.slot, 0, &l.ty, l.provider),
                J,
                "nat",
                "stored",
            )?;
            need(nat_slots(source), J, "nat", "support")
        }
        (ResolvesAt::String(l), Expr::Lit(Literal::StrVal(_))) => {
            need(
                source.string_address.at(l.slot) == Some(StringPin::StringType),
                J,
                "string",
                "address",
            )?;
            need(
                source.const_type_at(l.slot, 0, &l.ty, l.provider),
                J,
                "string",
                "stored",
            )?;
            need(string_slots(source), J, "string", "support")
        }
        (t, _) => need(false, J, resolves_rule(t), "conclusion"),
    }
}

fn resolves_rule(t: &ResolvesAt) -> &'static str {
    match t {
        ResolvesAt::Sort => "sort",
        ResolvesAt::Bvar => "bvar",
        ResolvesAt::Const => "const",
        ResolvesAt::App(..) => "app",
        ResolvesAt::Pi(..) => "pi",
        ResolvesAt::Lam(..) => "lam",
        ResolvesAt::LetE(..) => "letE",
        ResolvesAt::Proj(..) => "proj",
        ResolvesAt::Nat(_) => "nat",
        ResolvesAt::String(_) => "string",
    }
}

// fv/Spec/Rules/Families/NestedPublicReadings.lean ProjectionAt (one `ResolvesAt` per body)
pub fn projection_at(
    source: &Environment,
    view: &Env,
    t: &ProjTable,
    bodies: &[ResolvesAt],
) -> Check {
    const J: &str = "ProjectionAt";
    need(len(t.bodies.len()) == t.num_fields, J, "", "bodies")?;
    need(bodies.len() == t.bodies.len(), J, "", "scopes")?;
    for (b, r) in t.bodies.iter().zip(bodies) {
        need(!expr::has_fvar(b), J, "", "scopes")?;
        need(
            expr::all_level_params_defined(&t.level_params, b),
            J,
            "",
            "scopes",
        )?;
        need(
            expr::loose_bvars_bounded(t.num_params + 1, b),
            J,
            "",
            "scopes",
        )?;
        resolves_at(source, view, b, r)?;
    }
    need(view.find(t.struct_name).is_some(), J, "", "former")
}

/// fv/Spec/Rules/Families/NestedPublicReadings.lean AnnotationEqAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AnnotationEqAt {
    Levels,
    Unary(Box<AnnotationEqAt>),
    Binary(Box<AnnotationEqAt>),
}

/// The annotation roles: `annotations slot`, `none` off the map.
pub type Annotations = BTreeMap<Nat, Nat>;

/// The slot a constant name encodes (`indexNames.constant slot`), if any.
fn slot_of(n: Name) -> Option<Nat> {
    (n < crate::MOTIVE).then_some(n)
}

// fv/Spec/Rules/Families/NestedPublicReadings.lean AnnotationEqAt
pub fn annotation_eq_at(ann: &Annotations, s: &Expr, c: &Expr, t: &AnnotationEqAt) -> Check {
    const J: &str = "AnnotationEqAt";
    match t {
        AnnotationEqAt::Levels => need(expr::lvl_eq(s, c), J, "levels", "same"),
        AnnotationEqAt::Unary(inner) => {
            let Expr::App(h, a) = c else {
                return need(false, J, "unary", "conclusion");
            };
            let Expr::Const(n, us) = &**h else {
                return need(false, J, "unary", "conclusion");
            };
            let slot = slot_of(*n).filter(|_| us.len() == 1);
            let slot = slot.ok_or(crate::premise::PremiseId::J(J, "unary", "conclusion"))?;
            need(ann.get(&slot) == Some(&1), J, "unary", "role")?;
            annotation_eq_at(ann, s, a, inner)
        }
        AnnotationEqAt::Binary(inner) => {
            let Expr::App(f, _) = c else {
                return need(false, J, "binary", "conclusion");
            };
            let Expr::App(h, a) = &**f else {
                return need(false, J, "binary", "conclusion");
            };
            let Expr::Const(n, us) = &**h else {
                return need(false, J, "binary", "conclusion");
            };
            let slot = slot_of(*n).filter(|_| us.len() == 1);
            let slot = slot.ok_or(crate::premise::PremiseId::J(J, "binary", "conclusion"))?;
            need(ann.get(&slot) == Some(&2), J, "binary", "role")?;
            annotation_eq_at(ann, s, a, inner)
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicReadings.lean AnnotationListAt
pub fn annotation_list_at(
    ann: &Annotations,
    ss: &[Expr],
    cs: &[Expr],
    t: &[AnnotationEqAt],
) -> Check {
    need(ss.len() == cs.len(), "AnnotationListAt", "", "length")?;
    need(t.len() == ss.len(), "AnnotationListAt", "", "pointwise")?;
    for ((s, c), x) in ss.iter().zip(cs).zip(t) {
        annotation_eq_at(ann, s, c, x)?;
    }
    Ok(())
}

// fv/Spec/Rules/Families/NestedPublicReadings.lean ParamsAnnotationAt
pub fn params_annotation_at(
    ann: &Annotations,
    cvj: &ConstantVal,
    cn_p: Nat,
    cv: &ConstantVal,
    rl: &RecRule,
    t: &[AnnotationEqAt],
) -> Check {
    const J: &str = "ParamsAnnotationAt";
    let (rd, _) =
        expr::strip_pis(cn_p, &cv.ty).ok_or(crate::premise::PremiseId::J(J, "", "strip"))?;
    let inst = expr::instantiate_level_params(
        &cvj.level_params,
        &iota::rec_rule_ctor_levels(rl, &cvj.level_params),
        &cvj.ty,
    );
    let (pd, _) =
        expr::strip_pis(cn_p, &inst).ok_or(crate::premise::PremiseId::J(J, "", "strip"))?;
    annotation_list_at(ann, &rd, &pd, t)
}

/// fv/Spec/Rules/Families/NestedPublicReadings.lean IotaRelationAt: which disjunct holds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum IotaRelationAt {
    Levels,
    /// The parameter annotations and the field-domain annotations.
    Annotated(Vec<AnnotationEqAt>, Vec<AnnotationEqAt>),
}

// fv/Spec/Rules/Families/NestedPublicReadings.lean IotaRelationAt
#[allow(clippy::too_many_arguments)]
pub fn iota_relation_at(
    ann: &Annotations,
    cvj: &ConstantVal,
    cn_p: Nat,
    cv: &ConstantVal,
    rl: &RecRule,
    minor: &IotaParts,
    ctor: &IotaParts,
    t: &IotaRelationAt,
) -> Check {
    const J: &str = "IotaRelationAt";
    need(minor.idx == ctor.idx, J, "", "idx")?;
    need(minor.us == ctor.us, J, "", "us")?;
    need(minor.params == ctor.params, J, "", "params")?;
    match t {
        IotaRelationAt::Levels => need(
            expr::list_rel(
                &|a, b| expr::lvl_eq(a, b),
                &minor.field_doms,
                &ctor.field_doms,
            ),
            J,
            "",
            "fieldDoms",
        ),
        IotaRelationAt::Annotated(params, fields) => {
            need(rl.fire == RecRuleFire::Plain, J, "", "plain")?;
            params_annotation_at(ann, cvj, cn_p, cv, rl, params)?;
            annotation_list_at(ann, &minor.field_doms, &ctor.field_doms, fields)
        }
    }
}

/// A lookup, the `find` of `RulePartsAt`.
pub type Find<'a> = &'a dyn Fn(Name) -> Option<ConstantInfo>;

// fv/Spec/Rules/Families/NestedPublicReadings.lean RulePartsAt
#[allow(clippy::too_many_arguments)]
pub fn rule_parts_at(
    ann: &Annotations,
    find: Find,
    cv: &ConstantVal,
    major: Nat,
    pre: Nat,
    i: Nat,
    rl: &RecRule,
    t: &IotaRelationAt,
) -> Check {
    const J: &str = "RulePartsAt";
    let minor = iota::iota_parts_of(cv, major, pre, i, rl)
        .ok_or(crate::premise::PremiseId::J(J, "", "minor"))?;
    let Some(ConstantInfo::CtorInfo(cvj, np, _, _)) = find(rl.ctor) else {
        return need(false, J, "", "ctor");
    };
    let ctor = iota::iota_parts_at(&cvj, np, major, pre, rl)
        .ok_or(crate::premise::PremiseId::J(J, "", "ctorParts"))?;
    iota_relation_at(ann, &cvj, np, cv, rl, &minor, &ctor, t)
}
