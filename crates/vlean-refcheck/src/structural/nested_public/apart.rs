//! Replay of the `apart` rules of the nested public certificate (`docs/nested-public/apart.md`):
//! the constructors of `ApartAt` and its helpers (`NestedPublicApartness.lean`) and of
//! `KeyApartAt`, `ParamsApartAt`, `ParamApartAt` (`NestedPublicSelection.lean`).

use vlean_cert::{ExprNode, LevelNode, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The ctorRow bundle (`docs/nested-public/contract.md` §0): `b = 2`, `stage(b) = 2`.
const CTOR_ROW: u64 = 2;

/// The fact a `apart` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let suffix = rule.strip_prefix("np-apart-")?;
    let k = || (n("block"), n("first"));
    Some(match suffix {
        "key-lv" | "key-params" => NpFact::NpKeyApart(k().0, k().1, n("c"), n("us"), n("ds")),
        "params-here" | "params-skip" | "params-shortl" | "params-shortr" => {
            NpFact::NpParamsApart(k().0, k().1, n("h"), n("d"), n("as"), n("bs"), n("j"))
        }
        "param-open-abvar" | "param-open-bbvar" | "param-open-afvar" | "param-open-bfvar"
        | "param-rigid" => NpFact::NpParamApart(k().0, k().1, n("h"), n("d"), n("a"), n("b")),
        "at-direct" | "at-spine" | "at-heads" => {
            NpFact::NpApart(k().0, k().1, n("h"), n("d"), n("x"), n("y"))
        }
        "args-here" | "args-skip" => {
            NpFact::NpApartArgs(k().0, k().1, n("h"), n("d"), n("as"), n("bs"), n("j"))
        }
        "pair-left" | "pair-right" => NpFact::NpApartPair(k().0, k().1, n("d"), n("x"), n("y")),
        "headsat-left" | "headsat-right" => {
            NpFact::NpApartHeads(k().0, k().1, n("d"), n("x"), n("y"))
        }
        "headdata" => NpFact::NpHeadData(k().0, k().1, n("d"), n("x")),
        s if s.starts_with("direct-") => NpFact::NpDirect(n("x"), n("y")),
        s if s.starts_with("inert-") => NpFact::NpApartInert(k().0, k().1, n("x")),
        _ => return None,
    })
}

/// The header arrays `NpHdrA(K, …)` named by a row's fields, read as a premise; returns
/// `(params, tHoles, shLv, names)`.
pub(crate) fn hdr_a(s: &Structural, row: &RuleInstance) -> Result<(u64, u64, u64, u64)> {
    let n = |name| number(&row.fields, name);
    s.np(NpFact::NpHdrA(
        n("block"),
        n("first"),
        n("params"),
        n("holes"),
        n("t_holes"),
        n("phs"),
        n("chs"),
        n("id_lv"),
        n("sh_lv"),
        n("rec_lv"),
        n("elim"),
        n("names"),
        n("recs"),
        n("member_apps"),
    ))?;
    Ok((n("params"), n("t_holes"), n("sh_lv"), n("names")))
}

/// A class row `NpCls(K, c, …)`.
pub(crate) struct Cls {
    pub ind: u64,
    pub lvls: u64,
    pub ds: u64,
    pub n_pc: u64,
    pub n_ctors: u64,
}

/// The class `NpCls(K, c, …)` of class `c`, from the row's fields `{prefix}ind`,
/// `{prefix}m_lvls`, …, read as a premise.
pub(crate) fn cls_of(s: &Structural, row: &RuleInstance, c: u64, prefix: &str) -> Result<Cls> {
    let n = |name: &str| number(&row.fields, &format!("{prefix}{name}"));
    let m = Cls {
        ind: n("ind"),
        lvls: n("m_lvls"),
        ds: n("m_ds"),
        n_pc: n("n_pc"),
        n_ctors: n("n_ctors"),
    };
    s.np(NpFact::NpCls(
        number(&row.fields, "block"),
        number(&row.fields, "first"),
        c,
        m.ind,
        m.lvls,
        m.ds,
        m.n_pc,
        n("n_idx"),
        n("member"),
        m.n_ctors,
        n("former_ty"),
    ))?;
    Ok(m)
}

/// The class `NpCls(K, c, …)` of the row's class `c`; returns `(M.lvls, M.ds)`.
pub(crate) fn cls(s: &Structural, row: &RuleInstance) -> Result<(u64, u64)> {
    let m = cls_of(s, row, number(&row.fields, "c"), "")?;
    Ok((m.lvls, m.ds))
}

/// Check an unranked `apart` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name| number(&row.fields, name);
    let rule = row.rule.as_str();
    let (block, first) = if rule.starts_with("np-apart-direct-") {
        (0, 0)
    } else {
        (n("block"), n("first"))
    };
    let node = |id| stores.expressions.get(id).map(|e| &e.node);
    let len = |id| stores.expression_arrays.get(id).map(|a| a.len);
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let height =
        |h2: u64, h: u64| require(h2 < h, &format!("{rule} premise height is not below h"));
    let get = |a, i, e| s.premise(Fact::Get(a, i, e));
    let spine = |e, h, args| s.premise(Fact::Spine(e, h, args));
    let inert = |x| s.np(NpFact::NpApartInert(block, first, x));
    let infer = |h, d, e, t| s.np(NpFact::NpInfer(block, first, CTOR_ROW, h, d, e, t));
    let non_proof_arm = |x, y| {
        if rule.ends_with("-right") {
            s.np(NpFact::NpNonProof(block, first, CTOR_ROW, x, 0))?;
            s.np(NpFact::NpNonProof(block, first, CTOR_ROW, y, 1))
        } else {
            s.np(NpFact::NpNonProof(block, first, CTOR_ROW, x, 1))
        }
    };
    let is_sort = |t| Ok::<_, Error>(matches!(node(t)?, ExprNode::Sort { .. }));
    let is_app = |t| Ok::<_, Error>(matches!(node(t)?, ExprNode::App { .. }));
    match rule.strip_prefix("np-apart-").unwrap_or_default() {
        "key-lv" => {
            let (lvls, _) = cls(s, row)?;
            s.np(NpFact::ClEqL(lvls, n("us"), 0, 1))
        }
        "key-params" => {
            let (lvls, m_ds) = cls(s, row)?;
            s.np(NpFact::ClEqL(lvls, n("us"), 0, 2))?;
            let (params, t_holes, _, _) = hdr_a(s, row)?;
            let depth = len(params)? + len(t_holes)?;
            s.np(NpFact::NpParamsApart(
                block,
                first,
                n("h"),
                depth,
                m_ds,
                n("ds"),
                0,
            ))
        }
        "params-here" | "params-skip" | "args-here" | "args-skip" => {
            let [h, h2, d, as_, bs, j, a, b] =
                ["h", "h_prime", "d", "as", "bs", "j", "a", "b"].map(n);
            get(as_, j, a)?;
            get(bs, j, b)?;
            height(h2, h)?;
            match rule {
                "np-apart-params-here" => s.np(NpFact::NpParamApart(block, first, h2, d, a, b)),
                "np-apart-params-skip" => {
                    s.np(NpFact::NpPairLit(block, first, a, b))?;
                    s.np(NpFact::NpParamsApart(block, first, h2, d, as_, bs, j + 1))
                }
                "np-apart-args-here" => s.np(NpFact::NpApart(block, first, h2, d, a, b)),
                _ => {
                    s.np(NpFact::NpLS(a, b))?;
                    s.np(NpFact::NpApartArgs(block, first, h2, d, as_, bs, j + 1))
                }
            }
        }
        "params-shortl" => {
            let j = n("j");
            shape(len(n("as"))? <= j)?;
            get(n("bs"), j, n("b"))
        }
        "params-shortr" => {
            let j = n("j");
            shape(len(n("bs"))? <= j)?;
            get(n("as"), j, n("a"))
        }
        arm @ ("param-open-abvar" | "param-open-bbvar" | "param-open-afvar"
        | "param-open-bfvar") => {
            let (a, b) = (
                stores.expressions.get(n("a"))?,
                stores.expressions.get(n("b"))?,
            );
            let ok = match arm {
                "param-open-abvar" => a.lbr != 0,
                "param-open-bbvar" => a.lbr == 0 && b.lbr != 0,
                _ => {
                    let (params, ..) = hdr_a(s, row)?;
                    let pfvs = len(params)?;
                    a.lbr == 0
                        && b.lbr == 0
                        && if arm == "param-open-afvar" {
                            a.fvb > pfvs
                        } else {
                            a.fvb <= pfvs && pfvs < b.fvb
                        }
                }
            };
            require(ok, &format!("{rule}: the scope arm does not hold"))
        }
        "param-rigid" => {
            let (params, t_holes, sh_lv, names) = hdr_a(s, row)?;
            let pfvs = len(params)?;
            for (e, canon, image) in
                [("a", "ca", "xa"), ("b", "cb", "xb")].map(|(e, c, x)| (n(e), n(c), n(x)))
            {
                let expr = stores.expressions.get(e)?;
                require(
                    expr.lbr == 0 && expr.fvb <= pfvs,
                    "np-apart-param-rigid: a side is out of the parameter scope",
                )?;
                s.np(NpFact::NpRepF(e, params, canon))?;
                s.np(NpFact::NpRepConst(canon, names, sh_lv, t_holes, image))?;
            }
            let (h, h2) = (n("h"), n("h_prime"));
            height(h2, h)?;
            s.np(NpFact::NpApart(block, first, h2, n("d"), n("xa"), n("xb")))
        }
        "at-direct" => {
            let (d, x, y) = (n("d"), n("x"), n("y"));
            s.np(NpFact::NpApartPair(block, first, d, x, y))?;
            s.np(NpFact::NpDirect(x, y))
        }
        "at-spine" => {
            let [h, h2, d, x, y, f, xs, ys] =
                ["h", "h_prime", "d", "x", "y", "f", "xs", "ys"].map(n);
            s.np(NpFact::NpApartPair(block, first, d, x, y))?;
            spine(x, f, xs)?;
            spine(y, f, ys)?;
            shape(len(xs)? == len(ys)?)?;
            height(h2, h)?;
            s.np(NpFact::NpApartArgs(block, first, h2, d, xs, ys, 0))
        }
        "at-heads" => {
            let [d, x, y, f, g, xs, ys] = ["d", "x", "y", "f", "g", "xs", "ys"].map(n);
            shape(is_app(x)? && is_app(y)?)?;
            s.np(NpFact::NpApartPair(block, first, d, x, y))?;
            spine(x, f, xs)?;
            spine(y, g, ys)?;
            shape(len(xs)? == len(ys)?)?;
            s.np(NpFact::NpApartHeads(block, first, d, f, g))
        }
        "pair-left" | "pair-right" => {
            let [d, x, y, hx, hy, tx, ty] = ["d", "x", "y", "hx", "hy", "tx", "ty"].map(n);
            inert(x)?;
            inert(y)?;
            s.np(NpFact::NpNeq(x, y))?;
            shape(is_sort(tx)? && is_sort(ty)?)?;
            infer(hx, d, x, tx)?;
            infer(hy, d, y, ty)?;
            non_proof_arm(x, y)
        }
        "headsat-left" | "headsat-right" => {
            let [d, x, y] = ["d", "x", "y"].map(n);
            inert(x)?;
            inert(y)?;
            s.np(NpFact::NpNeq(x, y))?;
            s.np(NpFact::NpDirect(x, y))?;
            non_proof_arm(x, y)?;
            s.np(NpFact::NpHeadData(block, first, d, x))?;
            s.np(NpFact::NpHeadData(block, first, d, y))
        }
        "headdata" => {
            let [d, x, h1, t, h2, sort, u, z] = ["d", "x", "h1", "t", "h2", "s", "u", "z"].map(n);
            infer(h1, d, x, t)?;
            s.np(NpFact::NpEndsSort(t, 1))?;
            shape(*node(sort)? == ExprNode::Sort { level: u })?;
            infer(h2, d, t, sort)?;
            shape(stores.levels.get(z)?.node == LevelNode::Zero)?;
            s.np(NpFact::ClEq(u, z, 1))
        }
        "direct-fvars" => match (node(n("x"))?, node(n("y"))?) {
            (ExprNode::Fvar { level: i, .. }, ExprNode::Fvar { level: j, .. }) => {
                require(i != j, "np-apart-direct-fvars: equal free variables")
            }
            _ => shape(false),
        },
        "direct-consts" => match (node(n("x"))?, node(n("y"))?) {
            (ExprNode::Const { slot: c1, .. }, ExprNode::Const { slot: c2, .. }) => {
                require(c1 != c2, "np-apart-direct-consts: equal constants")
            }
            _ => shape(false),
        },
        "direct-lengths" => {
            let [x, y, f, g, xs, ys] = ["x", "y", "f", "g", "xs", "ys"].map(n);
            shape(is_app(x)? && is_app(y)?)?;
            spine(x, f, xs)?;
            spine(y, g, ys)?;
            require(
                len(xs)? != len(ys)?,
                "np-apart-direct-lengths: equal argument counts",
            )
        }
        shape_case @ ("direct-fvar-const" | "direct-const-fvar" | "direct-fvar-app"
        | "direct-app-fvar" | "direct-const-app" | "direct-app-const") => {
            let kind = |e: &ExprNode, name: &str| match name {
                "fvar" => matches!(e, ExprNode::Fvar { .. }),
                "const" => matches!(e, ExprNode::Const { .. }),
                _ => matches!(e, ExprNode::App { .. }),
            };
            let mut parts = shape_case["direct-".len()..].split('-');
            let (l, r) = (parts.next().unwrap(), parts.next().unwrap());
            shape(kind(node(n("x"))?, l) && kind(node(n("y"))?, r))
        }
        "inert-fvar" => shape(matches!(node(n("x"))?, ExprNode::Fvar { .. })),
        "inert-family" => match *node(n("x"))? {
            ExprNode::Const { slot, .. } => s.np(NpFact::NpStage(block, first, CTOR_ROW, slot, 1)),
            _ => shape(false),
        },
        "inert-app" => match *node(n("x"))? {
            ExprNode::App { function, .. } => inert(function),
            _ => shape(false),
        },
        _ => Err(Error(format!("unsupported apart rule {rule}"))),
    }
}
