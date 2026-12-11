//! Replay of the `select` rules of the nested public certificate (`docs/nested-public/select.md`):
//! `RowSelectAt`, `RowRefAt` (`NestedPublicSelection.lean`) and `KeyMatch`, `PairsLit`,
//! `ParamPairLit`, `AliasPair`, `teleRelB`, `fieldRelB`, `canonLeaf`, `RowMatch`
//! (`NestedPublicGenerator.lean`), with the negations of N2 §1.11.

use vlean_cert::{ArrayNode, ExprNode, Id, RuleInstance};

use super::apart::{cls, cls_of, hdr_a};
use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The view of the ctorRow bundle (`view(2) = C2`).
const VIEW_C2: u64 = 2;

/// The fact a `select` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let n = |name: &str| number(&row.fields, name);
    let suffix = row.rule.strip_prefix("np-select-")?;
    let k = || (n("block"), n("first"));
    let nf = || (n("ctor"), n("lvls"), n("ds"), n("ty"));
    Some(match suffix {
        "row" => {
            let (ctor, lvls, ds, ty) = nf();
            NpFact::NpRow(k().0, k().1, ctor, lvls, ds, ty)
        }
        "rowcls-nil" => {
            let (ctor, lvls, ds, ty) = nf();
            NpFact::NpRowCls(k().0, k().1, ctor, lvls, ds, ty, 0)
        }
        "rowcls-absent" | "rowcls-match" | "rowcls-apart" => {
            let (ctor, lvls, ds, ty) = nf();
            NpFact::NpRowCls(k().0, k().1, ctor, lvls, ds, ty, n("c") + 1)
        }
        "rowclsctor-nil" => NpFact::NpRowClsCtor(k().0, k().1, n("c"), n("ctor"), n("j"), 0, 0),
        "rowclsctor-hit" => {
            NpFact::NpRowClsCtor(k().0, k().1, n("c"), n("ctor"), n("j"), 1, n("j"))
        }
        "rowclsctor-miss" => {
            NpFact::NpRowClsCtor(k().0, k().1, n("c"), n("ctor"), n("j"), n("hit"), n("at"))
        }
        "keymatch" => NpFact::NpKeyMatch(k().0, k().1, n("c"), n("us"), n("ds")),
        "keymatchno-levels" | "keymatchno-pairs" => {
            NpFact::NpKeyMatchNo(k().0, k().1, n("c"), n("us"), n("ds"))
        }
        "pairs-nil" | "pairs-cons" => NpFact::NpPairs(k().0, k().1, n("as"), n("bs"), n("j")),
        "pairsno-len" | "pairsno-at" => NpFact::NpPairsNo(k().0, k().1, n("as"), n("bs"), n("j")),
        "pairlit-eq" | "pairlit-alias" => NpFact::NpPairLit(k().0, k().1, n("a"), n("b")),
        "pairno-scope"
        | "pairno-neq-form-form"
        | "pairno-neq-form-alias"
        | "pairno-neq-alias-form"
        | "pairno-neq-alias-alias" => NpFact::NpPairNo(k().0, k().1, n("a"), n("b")),
        "alias" => NpFact::NpAlias(k().0, k().1, n("n"), n("c")),
        "aliasno-same" => NpFact::NpAliasNo(k().0, k().1, n("n"), n("n")),
        s if s.starts_with("aliasno-") => NpFact::NpAliasNo(k().0, k().1, n("n"), n("c")),
        "rowref" => NpFact::NpRowRef(k().0, k().1, n("c"), n("j"), n("ty")),
        s if s.starts_with("rowrefleaf-") => {
            NpFact::NpRowRefLeaf(k().0, k().1, n("c"), n("j"), n("ty"), n("i"))
        }
        s if s.starts_with("telerel-") => {
            NpFact::NpTeleRel(k().0, k().1, n("c"), n("j"), n("i"), n("a"), n("b"))
        }
        "fieldrel-leaf" => NpFact::NpFieldRel(n("n"), 0, n("a"), n("b")),
        "fieldrel-pi" => NpFact::NpFieldRel(n("n"), n("k"), n("a"), n("b")),
        "canonleaf" => NpFact::NpCanonLeaf(
            n("d"),
            n("n_f"),
            n("ty"),
            n("i"),
            n("tele"),
            n("bs"),
            n("l"),
        ),
        s if s.starts_with("rowmatch-") => {
            NpFact::NpRowMatch(k().0, k().1, n("c"), n("j"), n("ty"), n("i"))
        }
        _ => return None,
    })
}

/// The scalar header `NpHdr(K, …)` named by a row's fields; returns `(nP, k, nCls)`.
fn hdr(s: &Structural, row: &RuleInstance) -> Result<(u64, u64, u64)> {
    let n = |name: &str| number(&row.fields, name);
    s.np(NpFact::NpHdr(
        n("block"),
        n("first"),
        n("q"),
        n("nu"),
        n("n_p"),
        n("large"),
        n("k"),
        n("n_recs"),
        n("n_aux"),
        n("n_slots"),
        n("n_cls"),
        n("n_minors"),
        n("n_rules_tot"),
        n("n_tbls"),
        n("rec_prefix"),
        n("sort"),
        n("is_prop"),
        n("recursive"),
    ))?;
    Ok((n("n_p"), n("k"), n("n_cls")))
}

/// The generated constructor `NpGenCtor(K, c, j, …)` named by a row's fields; returns
/// `(slot, nF, tyN, s)`.
fn gen_ctor(s: &Structural, row: &RuleInstance) -> Result<(u64, u64, u64, u64)> {
    let n = |name: &str| number(&row.fields, name);
    s.np(NpFact::NpGenCtor(
        n("block"),
        n("first"),
        n("c"),
        n("j"),
        n("slot"),
        n("n_f"),
        n("ty_d"),
        n("ty_n"),
        n("s"),
    ))?;
    Ok((n("slot"), n("n_f"), n("ty_n"), n("s")))
}

/// Whether the record of `e` is `const _ []`, with its slot.
fn const_nil(stores: &Stores<'_>, e: Id) -> Result<Option<Id>> {
    Ok(match stores.expressions.get(e)?.node {
        ExprNode::Const { slot, levels } => {
            (stores.level_arrays.get(levels)?.node == ArrayNode::Nil).then_some(slot)
        }
        _ => None,
    })
}

/// Check an unranked `select` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let n = |name: &str| number(&row.fields, name);
    let rule = row.rule.as_str();
    let suffix = rule.strip_prefix("np-select-").unwrap_or_default();
    let (block, first) = if suffix.starts_with("fieldrel-") || suffix == "canonleaf" {
        (0, 0)
    } else {
        (n("block"), n("first"))
    };
    let node = |id| stores.expressions.get(id).map(|e| &e.node);
    let len = |id| stores.expression_arrays.get(id).map(|a| a.len);
    let shape = |ok: bool| require(ok, &format!("{rule} shape mismatch"));
    let get = |a, i, e| s.premise(Fact::Get(a, i, e));
    let spine = |e, h, args| s.premise(Fact::Spine(e, h, args));
    // The scope conjuncts of `ParamPairLit` and the images `absM (targetCanonParams pfvs ·)`.
    let scope = |pfvs: u64| -> Result<bool> {
        let (a, b) = (
            stores.expressions.get(n("a"))?,
            stores.expressions.get(n("b"))?,
        );
        Ok(a.lbr == 0 && b.lbr == 0 && a.fvb <= pfvs && b.fvb <= pfvs)
    };
    let images = |pairs: [(&str, &str, &str); 2]| -> Result<()> {
        let (params, t_holes, sh_lv, names) = hdr_a(s, row)?;
        require(
            scope(len(params)?)?,
            &format!("{rule}: a side is out of the parameter scope"),
        )?;
        for (e, canon, image) in pairs {
            s.np(NpFact::NpRepF(n(e), params, n(canon)))?;
            s.np(NpFact::NpRepConst(
                n(canon),
                names,
                sh_lv,
                t_holes,
                n(image),
            ))?;
        }
        Ok(())
    };
    let row_cls = |c| {
        s.np(NpFact::NpRowCls(
            block,
            first,
            n("ctor"),
            n("lvls"),
            n("ds"),
            n("ty"),
            c,
        ))
    };
    let view_defn = |prefix: &str| -> Result<(u64, u64, u64)> {
        let f = |name: &str| n(&format!("{prefix}{name}"));
        require(f("lvl") <= VIEW_C2, &format!("{rule}: a view above C2"))?;
        s.np(NpFact::NpViewDefn(
            block,
            first,
            f("lvl"),
            n("n"),
            f("arity"),
            f("ty"),
            n("value"),
        ))?;
        Ok((f("arity"), f("ty"), n("value")))
    };
    let view_ind = |prefix: &str| -> Result<(u64, u64)> {
        let f = |name: &str| n(&format!("{prefix}{name}"));
        require(f("lvl") <= VIEW_C2, &format!("{rule}: a view above C2"))?;
        s.np(NpFact::NpViewInd(
            block,
            first,
            f("lvl"),
            n("c"),
            f("arity"),
            f("ty"),
            n("nparams"),
            n("n_idx"),
            n("all"),
            n("ctors"),
        ))?;
        Ok((f("arity"), f("ty")))
    };
    let is_sort = |e, level: Option<Id>| -> Result<bool> {
        Ok(match *node(e)? {
            ExprNode::Sort { level: l } => level.is_none_or(|level| level == l),
            _ => false,
        })
    };
    // The recursive-field leaf shared by `RowRefAt.leaf` and `RowMatch`: returns the head and
    // the first `nPc` arguments of the leaf.
    let leaf = || -> Result<(Id, Id)> {
        let [c, j, ty, i, t, tele] = ["c", "j", "ty", "i", "t", "tele"].map(n);
        s.np(NpFact::NpKind(block, first, c, j, i, 1, t, tele))?;
        let (_, n_f, _, _) = gen_ctor(s, row)?;
        let (n_p, k, _) = hdr(s, row)?;
        let [bs, l, head, us, largs, pre] = ["bs", "l", "head", "us", "largs", "pre"].map(n);
        s.np(NpFact::NpCanonLeaf(n_p + k, n_f, ty, i, tele, bs, l))?;
        spine(l, head, largs)?;
        let m = cls_of(s, row, t, "t_")?;
        shape(
            *node(head)?
                == ExprNode::Const {
                    slot: m.ind,
                    levels: us,
                },
        )?;
        s.np(NpFact::NpTake(largs, m.n_pc, pre))?;
        Ok((head, pre))
    };
    match suffix {
        "row" => {
            let (_, _, n_cls) = hdr(s, row)?;
            row_cls(n_cls)
        }
        "rowcls-nil" => Ok(()),
        "rowcls-absent" | "rowcls-match" | "rowcls-apart" => {
            let c = n("c");
            row_cls(c)?;
            let (hit, at) = match suffix {
                "rowcls-absent" => (0, 0),
                _ => (1, n("at")),
            };
            s.np(NpFact::NpRowClsCtor(block, first, c, n("ctor"), 0, hit, at))?;
            let (lvls, ds, ty) = (n("lvls"), n("ds"), n("ty"));
            match suffix {
                "rowcls-match" => {
                    s.np(NpFact::NpKeyMatch(block, first, c, lvls, ds))?;
                    s.np(NpFact::NpRowRef(block, first, c, at, ty))?;
                    s.np(NpFact::NpRowMatch(block, first, c, at, ty, 0))
                }
                "rowcls-apart" => {
                    s.np(NpFact::NpKeyMatchNo(block, first, c, lvls, ds))?;
                    s.np(NpFact::NpKeyApart(block, first, c, lvls, ds))
                }
                _ => Ok(()),
            }
        }
        "rowclsctor-nil" => {
            let m = cls_of(s, row, n("c"), "")?;
            shape(m.n_ctors <= n("j"))
        }
        "rowclsctor-hit" => {
            let [c, ctor, j] = ["c", "ctor", "j"].map(n);
            s.np(NpFact::NpClsCtor(block, first, c, j, ctor, n("n_f")))
        }
        "rowclsctor-miss" => {
            let [c, ctor, j, slot] = ["c", "ctor", "j", "slot"].map(n);
            s.np(NpFact::NpClsCtor(block, first, c, j, slot, n("n_f")))?;
            require(slot != ctor, &format!("{rule}: the constructor matches"))?;
            s.np(NpFact::NpRowClsCtor(
                block,
                first,
                c,
                ctor,
                j + 1,
                n("hit"),
                n("at"),
            ))
        }
        "keymatch" => {
            let (lvls, m_ds) = cls(s, row)?;
            s.np(NpFact::ClEqL(lvls, n("us"), 0, 2))?;
            s.np(NpFact::NpPairs(block, first, m_ds, n("ds"), 0))
        }
        "keymatchno-levels" => {
            let (lvls, _) = cls(s, row)?;
            require(n("res") <= 1, &format!("{rule}: the levels are equivalent"))?;
            s.np(NpFact::ClEqL(lvls, n("us"), 0, n("res")))
        }
        "keymatchno-pairs" => {
            let (_, m_ds) = cls(s, row)?;
            s.np(NpFact::NpPairsNo(block, first, m_ds, n("ds"), 0))
        }
        "pairs-nil" => {
            let j = n("j");
            shape(len(n("as"))? <= j && len(n("bs"))? <= j)
        }
        "pairs-cons" => {
            let [as_, bs, j, a, b] = ["as", "bs", "j", "a", "b"].map(n);
            get(as_, j, a)?;
            get(bs, j, b)?;
            s.np(NpFact::NpPairLit(block, first, a, b))?;
            s.np(NpFact::NpPairs(block, first, as_, bs, j + 1))
        }
        "pairsno-len" => {
            let (la, lb, j) = (len(n("as"))?, len(n("bs"))?, n("j"));
            require(
                la.saturating_sub(j) != lb.saturating_sub(j),
                &format!("{rule}: equal lengths"),
            )
        }
        "pairsno-at" => {
            let [as_, bs, j, i, a, b] = ["as", "bs", "j", "i", "a", "b"].map(n);
            shape(j <= i)?;
            get(as_, i, a)?;
            get(bs, i, b)?;
            s.np(NpFact::NpPairNo(block, first, a, b))
        }
        "pairlit-eq" => images([("a", "ca", "x"), ("b", "cb", "x")]),
        "pairlit-alias" => {
            images([("a", "ca", "xa"), ("b", "cb", "xb")])?;
            let (name, family) = (n("n"), n("c"));
            let (sa, sb) = match n("swap") {
                0 => (name, family),
                1 => (family, name),
                _ => return shape(false),
            };
            shape(
                const_nil(stores, n("xa"))? == Some(sa) && const_nil(stores, n("xb"))? == Some(sb),
            )?;
            s.np(NpFact::NpAlias(block, first, name, family))
        }
        "pairno-scope" => {
            let (params, ..) = hdr_a(s, row)?;
            let pfvs = len(params)?;
            let (a, b) = (
                stores.expressions.get(n("a"))?,
                stores.expressions.get(n("b"))?,
            );
            let failing = match n("w") {
                0 => a.lbr != 0,
                1 => b.lbr != 0,
                2 => a.fvb > pfvs,
                3 => b.fvb > pfvs,
                _ => false,
            };
            require(failing, &format!("{rule}: the named scope conjunct holds"))
        }
        arms @ ("pairno-neq-form-form"
        | "pairno-neq-form-alias"
        | "pairno-neq-alias-form"
        | "pairno-neq-alias-alias") => {
            images([("a", "ca", "xa"), ("b", "cb", "xb")])?;
            let (xa, xb) = (n("xa"), n("xb"));
            s.np(NpFact::NpNeq(xa, xb))?;
            let (first_alias, second_alias) = match arms {
                "pairno-neq-form-form" => (false, false),
                "pairno-neq-form-alias" => (false, true),
                "pairno-neq-alias-form" => (true, false),
                _ => (true, true),
            };
            let (na, nb) = (const_nil(stores, xa)?, const_nil(stores, xb)?);
            if !(first_alias && second_alias) {
                require(
                    na.is_none() || nb.is_none(),
                    &format!("{rule}: the images have the alias form"),
                )?;
            }
            if first_alias || second_alias {
                let (sa, sb) = (n("sa"), n("sb"));
                shape(na == Some(sa) && nb == Some(sb))?;
                if first_alias {
                    s.np(NpFact::NpAliasNo(block, first, sa, sb))?;
                }
                if second_alias {
                    s.np(NpFact::NpAliasNo(block, first, sb, sa))?;
                }
            }
            Ok(())
        }
        "alias" => {
            let (name, family, sort) = (n("n"), n("c"), Some(n("s")));
            require(name != family, &format!("{rule}: the names are equal"))?;
            let (arity, ty, value) = view_defn("n_")?;
            shape(arity == 0 && is_sort(ty, sort)?)?;
            shape(const_nil(stores, value)? == Some(family))?;
            let (arity, ty) = view_ind("c_")?;
            shape(arity == 0 && is_sort(ty, sort)?)
        }
        "aliasno-same" => Ok(()),
        "aliasno-notdefn" => s.np(NpFact::NpViewNot(block, first, n("n"), 3)),
        "aliasno-notind" => s.np(NpFact::NpViewNot(block, first, n("c"), 0)),
        "aliasno-badval" => {
            let (_, _, value) = view_defn("")?;
            let failing = match (n("w"), node(value)?) {
                (0, e) => !matches!(e, ExprNode::Const { .. }),
                (1, ExprNode::Const { slot, .. }) => *slot != n("c"),
                (2, ExprNode::Const { levels, .. }) => stores.level_arrays.get(*levels)?.len != 0,
                _ => false,
            };
            require(failing, &format!("{rule}: the named value check holds"))
        }
        "aliasno-arity-n" | "aliasno-arity-c" => {
            let (arity, ty) = if suffix == "aliasno-arity-c" {
                view_ind("")?
            } else {
                let (arity, ty, _) = view_defn("")?;
                (arity, ty)
            };
            let failing = match n("w") {
                0 => arity != 0,
                1 => !is_sort(ty, None)?,
                _ => false,
            };
            require(failing, &format!("{rule}: the named check holds"))
        }
        "aliasno-sort" => {
            let (ns, nt) = (n("s"), n("t"));
            let (_, ty, _) = view_defn("n_")?;
            shape(is_sort(ty, Some(ns))?)?;
            let (_, ty) = view_ind("c_")?;
            shape(is_sort(ty, Some(nt))?)?;
            s.np(NpFact::ClNeq(ns, nt))
        }
        "rowref" => {
            let [c, j, ty, a, b, fvs, body] = ["c", "j", "ty", "a", "b", "fvs", "body"].map(n);
            let (slot, n_f, ty_n, minor) = gen_ctor(s, row)?;
            s.np(NpFact::NpClsCtor(block, first, c, j, slot, n_f))?;
            s.np(NpFact::NpErase(ty_n, a))?;
            s.np(NpFact::NpErase(ty, b))?;
            s.np(NpFact::NpTeleRel(block, first, c, j, 0, a, b))?;
            let (n_p, k, _) = hdr(s, row)?;
            s.np(NpFact::NpOpen(ty, n_f, n_p + k, fvs, body))?;
            s.np(NpFact::NpFieldsOf(block, first, c, j, minor, fvs, 0))?;
            s.np(NpFact::NpRowRefLeaf(block, first, c, j, ty, 0))
        }
        "rowrefleaf-nil" | "rowmatch-nil" | "telerel-nil" => {
            let (_, n_f, _, _) = gen_ctor(s, row)?;
            shape(n_f <= n("i"))
        }
        "rowrefleaf-ord" | "rowmatch-ord" => {
            let [c, j, ty, i] = ["c", "j", "ty", "i"].map(n);
            s.np(NpFact::NpKind(block, first, c, j, i, 0, n("t"), n("tele")))?;
            s.np(if suffix == "rowmatch-ord" {
                NpFact::NpRowMatch(block, first, c, j, ty, i + 1)
            } else {
                NpFact::NpRowRefLeaf(block, first, c, j, ty, i + 1)
            })
        }
        "rowrefleaf-rec" => {
            let (head, pre) = leaf()?;
            let app = n("app");
            s.premise(Fact::Apps(head, pre, app))?;
            let (_, _, _, names) = hdr_a(s, row)?;
            s.np(NpFact::NpOcc(app, names, 0, 0, 1))?;
            s.np(NpFact::NpRowRefLeaf(
                block,
                first,
                n("c"),
                n("j"),
                n("ty"),
                n("i") + 1,
            ))
        }
        "rowmatch-rec" => {
            let (_, pre) = leaf()?;
            s.np(NpFact::NpKeyMatch(block, first, n("t"), n("us"), pre))?;
            s.np(NpFact::NpRowMatch(
                block,
                first,
                n("c"),
                n("j"),
                n("ty"),
                n("i") + 1,
            ))
        }
        "telerel-none" | "telerel-some" => {
            let [c, j, i, a, b, a1, a2, b1, b2, t, tele] =
                ["c", "j", "i", "a", "b", "a1", "a2", "b1", "b2", "t", "tele"].map(n);
            let some = suffix == "telerel-some";
            s.np(NpFact::NpKind(
                block,
                first,
                c,
                j,
                i,
                u64::from(some),
                t,
                tele,
            ))?;
            shape(
                *node(a)?
                    == ExprNode::Pi {
                        domain: a1,
                        body: a2,
                    }
                    && *node(b)?
                        == ExprNode::Pi {
                            domain: b1,
                            body: b2,
                        },
            )?;
            if some {
                let m = cls_of(s, row, t, "t_")?;
                s.np(NpFact::NpFieldRel(m.n_pc, tele, a1, b1))?;
            }
            s.np(NpFact::NpTeleRel(block, first, c, j, i + 1, a2, b2))
        }
        "fieldrel-leaf" => {
            let [nn, a, b, h, xs, ys, ds] = ["n", "a", "b", "h", "xs", "ys", "ds"].map(n);
            spine(a, h, xs)?;
            spine(b, h, ys)?;
            shape(len(xs)? == len(ys)?)?;
            s.np(NpFact::NpDropL(xs, nn, ds))?;
            s.np(NpFact::NpDropL(ys, nn, ds))
        }
        "fieldrel-pi" => {
            let [nn, k, a, b, a1, a2, b2] = ["n", "k", "a", "b", "a1", "a2", "b2"].map(n);
            shape(
                k > 0
                    && *node(a)?
                        == ExprNode::Pi {
                            domain: a1,
                            body: a2,
                        }
                    && *node(b)?
                        == ExprNode::Pi {
                            domain: a1,
                            body: b2,
                        },
            )?;
            s.np(NpFact::NpFieldRel(nn, k - 1, a2, b2))
        }
        "canonleaf" => {
            let [d, n_f, ty, i, tele, bs, l, te, cf, ws, rest, w] = [
                "d", "n_f", "ty", "i", "tele", "bs", "l", "te", "cf", "ws", "rest", "w",
            ]
            .map(n);
            s.np(NpFact::NpErase(ty, te))?;
            s.np(NpFact::NpFvarSeq(cf, d))?;
            shape(len(cf)? == n_f)?;
            s.np(NpFact::NpPiDomsWith(cf, te, ws, rest))?;
            get(ws, i, w)?;
            s.np(NpFact::NpStrip(w, tele, bs, l))
        }
        _ => Err(Error(format!("unsupported select rule {rule}"))),
    }
}
