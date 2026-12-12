//! Inference and spines (`fv/Spec/Rules/Families/NestedPublicInference.lean`) and the literal
//! support they read (`fv/Spec/Rules/Strings.lean`, `Environment.lean` `natBounded`).

use super::compare::{compare_at, CompareAt};
use super::norm::{head_normal, HeadNormal};
use super::{need, At, Check};
use crate::context::{Environment, StringPin};
use crate::expr::{self, Expr, Literal, NatLit};
use crate::level::{self, Level};
use crate::vlean::Expr as VExpr;
use crate::{add, Nat};

// fv/Spec/Rules/Strings.lean NatCtorSlot
pub fn nat_ctor_slot(s: &Environment, succ: bool) -> bool {
    s.const_type
        .iter()
        .any(|(c, n, _, _)| *n == 0 && s.nat_ctor_address.at(*c) == Some(succ))
}

// fv/Spec/Rules/Strings.lean NatSlots
pub fn nat_slots(s: &Environment) -> bool {
    nat_ctor_slot(s, false) && nat_ctor_slot(s, true)
}

// fv/Spec/Rules/Strings.lean StringSlot (stringConstant)
pub fn string_slot(s: &Environment, pin: StringPin, arity: Nat) -> bool {
    s.const_type.iter().any(|(c, n, t, _)| {
        *n == arity && s.string_address.at(*c) == Some(pin) && *t == s.slot_type.at(*c)
    })
}

// fv/Spec/Rules/Strings.lean StringSlots
pub fn string_slots(s: &Environment) -> bool {
    nat_slots(s)
        && string_slot(s, StringPin::OfList, 0)
        && string_slot(s, StringPin::ListNil, 1)
        && string_slot(s, StringPin::ListCons, 1)
        && string_slot(s, StringPin::CharOfNat, 0)
}

// fv/Spec/Rules/NatLiteral.lean literalWordCount (with Nat.log2)
pub fn literal_word_count(n: &NatLit) -> Nat {
    let log2 = match n.limbs().last() {
        None => 0,
        Some(top) => {
            let bits = crate::len(n.limbs().len() - 1) * 32;
            add(bits, Nat::from(31 - top.leading_zeros()))
        }
    };
    // `(log2 / 8 + 1 + 7) / 8`
    (log2 / 8 + 1).div_ceil(8)
}

// fv/Spec/Rules/Environment.lean natBounded (Arithmetic.base = 2^24)
pub fn nat_bounded(n: &NatLit) -> bool {
    literal_word_count(n) <= 16_777_216
}

/// A literal's slot, provider and the slot's declared type: `constType slot 0 type provider`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LitSlot {
    pub slot: Nat,
    pub provider: Nat,
    pub ty: VExpr,
}

/// fv/Spec/Rules/Families/NestedPublicInference.lean InferAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum InferAt {
    Sort,
    Fvar,
    Const,
    App {
        tf: Expr,
        dom: Expr,
        body: Expr,
        ta: Expr,
        fun: Box<InferAt>,
        norm: HeadNormal,
        arg: Box<InferAt>,
        agree: CompareAt,
    },
    Pi {
        td: Expr,
        tr: Expr,
        u: Level,
        v: Level,
        domain: Box<InferAt>,
        dn: HeadNormal,
        range: Box<InferAt>,
        rn: HeadNormal,
    },
    Lam {
        td: Expr,
        ty: Expr,
        u: Level,
        domain: Box<InferAt>,
        dn: HeadNormal,
        range: Box<InferAt>,
    },
    LetE {
        tty: Expr,
        tv: Expr,
        u: Level,
        annot: Box<InferAt>,
        tn: HeadNormal,
        value: Box<InferAt>,
        agree: CompareAt,
        body: Box<InferAt>,
    },
    Nat(LitSlot),
    String(LitSlot),
}

const J: &str = "InferAt";

fn lit_type(slot: Nat) -> Expr {
    Expr::Const(crate::layout::constant_name(slot), vec![])
}

// fv/Spec/Rules/Families/NestedPublicInference.lean InferAt
pub fn infer_at(at: At, d: Nat, e: &Expr, ty: &Expr, t: &InferAt) -> Check {
    super::observe::judge(super::observe::Seen::Infer { at, d, e, ty, t }, || {
        infer_at_unobserved(at, d, e, ty, t)
    })
}

fn infer_at_unobserved(at: At, d: Nat, e: &Expr, ty: &Expr, t: &InferAt) -> Check {
    match t {
        InferAt::Sort => match e {
            Expr::Sort(u) => need(
                *ty == Expr::Sort(level::succ(u.clone())),
                J,
                "sort",
                "conclusion",
            ),
            _ => need(false, J, "sort", "conclusion"),
        },
        InferAt::Fvar => match e {
            Expr::FVar(i, t2) => {
                need(**t2 == *ty, J, "fvar", "conclusion")?;
                need(*i < d, J, "fvar", "scope")
            }
            _ => need(false, J, "fvar", "conclusion"),
        },
        InferAt::Const => match e {
            Expr::Const(c, us) => {
                let ci = at
                    .view
                    .find(*c)
                    .ok_or(crate::premise::PremiseId::J(J, "const", "stored"))?;
                let cv = ci.to_constant_val();
                need(us.len() == cv.level_params.len(), J, "const", "arity")?;
                need(
                    *ty == expr::instantiate_level_params(&cv.level_params, us, &cv.ty),
                    J,
                    "const",
                    "conclusion",
                )
            }
            _ => need(false, J, "const", "conclusion"),
        },
        InferAt::App {
            tf,
            dom,
            body,
            ta,
            fun,
            norm,
            arg,
            agree,
        } => match e {
            Expr::App(f, a) => {
                need(
                    *ty == expr::instantiate1(body, a, 0),
                    J,
                    "app",
                    "conclusion",
                )?;
                infer_at(at, d, f, tf, fun)?;
                head_normal(
                    at.stage,
                    at.ps,
                    tf,
                    &expr::pi(dom.clone(), body.clone()),
                    norm,
                )?;
                infer_at(at, d, a, ta, arg)?;
                compare_at(at, d, ta, dom, agree)
            }
            _ => need(false, J, "app", "conclusion"),
        },
        InferAt::Pi {
            td,
            tr,
            u,
            v,
            domain,
            dn,
            range,
            rn,
        } => match e {
            Expr::ForallE(dom, body) => {
                need(
                    *ty == Expr::Sort(level::imax(u.clone(), v.clone())),
                    J,
                    "pi",
                    "conclusion",
                )?;
                infer_at(at, d, dom, td, domain)?;
                head_normal(at.stage, at.ps, td, &Expr::Sort(u.clone()), dn)?;
                let opened = expr::instantiate1(body, &expr::fvar(d, (**dom).clone()), 0);
                infer_at(at, add(d, 1), &opened, tr, range)?;
                head_normal(at.stage, at.ps, tr, &Expr::Sort(v.clone()), rn)
            }
            _ => need(false, J, "pi", "conclusion"),
        },
        InferAt::Lam {
            td,
            ty: bty,
            u,
            domain,
            dn,
            range,
        } => match e {
            Expr::Lam(dom, body) => {
                need(
                    *ty == expr::pi((**dom).clone(), expr::abstract1(bty, d, 0)),
                    J,
                    "lam",
                    "conclusion",
                )?;
                infer_at(at, d, dom, td, domain)?;
                head_normal(at.stage, at.ps, td, &Expr::Sort(u.clone()), dn)?;
                let opened = expr::instantiate1(body, &expr::fvar(d, (**dom).clone()), 0);
                infer_at(at, add(d, 1), &opened, bty, range)
            }
            _ => need(false, J, "lam", "conclusion"),
        },
        InferAt::LetE {
            tty,
            tv,
            u,
            annot,
            tn,
            value,
            agree,
            body,
        } => match e {
            Expr::LetE(lty, v, b) => {
                infer_at(at, d, lty, tty, annot)?;
                head_normal(at.stage, at.ps, tty, &Expr::Sort(u.clone()), tn)?;
                infer_at(at, d, v, tv, value)?;
                compare_at(at, d, tv, lty, agree)?;
                infer_at(at, d, &expr::instantiate1(b, v, 0), ty, body)
            }
            _ => need(false, J, "letE", "conclusion"),
        },
        InferAt::Nat(l) => match e {
            Expr::Lit(Literal::NatVal(value)) => {
                need(*ty == lit_type(l.slot), J, "nat", "conclusion")?;
                need(at.source.nat_address.at(l.slot), J, "nat", "address")?;
                need(
                    at.source.const_type_at(l.slot, 0, &l.ty, l.provider),
                    J,
                    "nat",
                    "stored",
                )?;
                need(nat_slots(at.source), J, "nat", "support")?;
                need(nat_bounded(value), J, "nat", "bounded")
            }
            _ => need(false, J, "nat", "conclusion"),
        },
        InferAt::String(l) => match e {
            Expr::Lit(Literal::StrVal(_)) => {
                need(*ty == lit_type(l.slot), J, "string", "conclusion")?;
                need(
                    at.source.string_address.at(l.slot) == Some(StringPin::StringType),
                    J,
                    "string",
                    "address",
                )?;
                need(
                    at.source.const_type_at(l.slot, 0, &l.ty, l.provider),
                    J,
                    "string",
                    "stored",
                )?;
                need(string_slots(at.source), J, "string", "support")
            }
            _ => need(false, J, "string", "conclusion"),
        },
    }
}

/// fv/Spec/Rules/Families/NestedPublicInference.lean SpineAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SpineAt {
    Nil,
    /// The argument's type, its inference, the comparison with the binder and the rest.
    Cons(Expr, Box<InferAt>, CompareAt, Box<SpineAt>),
}

// fv/Spec/Rules/Families/NestedPublicInference.lean SpineAt
pub fn spine_at(at: At, d: Nat, ty: &Expr, args: &[Expr], t: &SpineAt) -> Check {
    super::observe::judge(super::observe::Seen::Spine { at, d, ty, args, t }, || {
        spine_at_unobserved(at, d, ty, args, t)
    })
}

fn spine_at_unobserved(at: At, d: Nat, ty: &Expr, args: &[Expr], t: &SpineAt) -> Check {
    const S: &str = "SpineAt";
    match t {
        SpineAt::Nil => need(args.is_empty(), S, "nil", "conclusion"),
        SpineAt::Cons(ta, arg, agree, rest) => match (ty, args.split_first()) {
            (Expr::ForallE(dom, body), Some((a, rest_args))) => {
                infer_at(at, d, a, ta, arg)?;
                compare_at(at, d, ta, dom, agree)?;
                spine_at(at, d, &expr::instantiate1(body, a, 0), rest_args, rest)
            }
            _ => need(false, S, "cons", "conclusion"),
        },
    }
}
