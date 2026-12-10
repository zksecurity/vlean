//! Replay of the ranked `header` rules of the nested public certificate: the auxiliary
//! recursor premise `auxRules`, ranked at `first` (R@first).

use vlean_cert::ExprNode;

use crate::ranked::{Fact, Replay};
use crate::structural::Fact as SFact;
use crate::structural::NpFact;
use crate::{require, Error, Result};

/// Check a ranked `header` row; return the ranked fact it concludes, if any.
pub(super) fn replay(r: &Replay<'_, '_>) -> Result<Option<Fact>> {
    let n = |name| r.n(name);
    let rule = r.row.rule.as_str();
    let check = |ok: bool, what: &str| require(ok, &format!("{rule}: {what}"));
    let (b, f) = (n("block"), n("first"));
    check(r.rank == f, "R@first row is not ranked at first")?;
    let s = r.structural;
    s.np(NpFact::NpHdr(
        b,
        f,
        n("q"),
        n("nu"),
        n("np"),
        n("large"),
        n("k"),
        n("nrecs"),
        n("naux"),
        n("nslots"),
        n("ncls"),
        n("nminors"),
        n("nrulestot"),
        n("ntbls"),
        n("recprefix"),
        n("sort"),
        n("isprop"),
        n("recursive"),
    ))?;
    let expr = |name| r.stores.expressions.get(n(name)).map(|e| &e.node);
    // The provide-once tokens of the auxiliary table (tab 10) and of its rules (tab 13).
    let token = |tab, p1, i| NpFact::NpChain(b, f, tab, p1, 0, i, 0, 0);
    match rule {
        "np-header-aux" => {
            let [a, ty, nidx, m] = ["a", "type", "nidx", "m"].map(n);
            s.np(token(10, 0, a))?;
            s.np(token(13, a, n("nrules")))?;
            s.np(NpFact::NpRecE(
                b,
                f,
                n("k") + a,
                n("slot"),
                nidx,
                n("tgt"),
                n("nrules"),
                ty,
                n("cls"),
                n("gty"),
            ))?;
            s.premise(SFact::PiTail(ty, n("recprefix") + nidx, n("tail")))?;
            check(
                *expr("tail")?
                    == ExprNode::Pi {
                        domain: n("dom"),
                        body: n("body"),
                    },
                "the major premise is not a Pi",
            )?;
            s.premise(SFact::Spine(n("dom"), n("head"), n("args")))?;
            check(
                *expr("head")?
                    == ExprNode::Const {
                        slot: m,
                        levels: n("us"),
                    },
                "the major's head is not a constant",
            )?;
            check(
                r.stores.slots.get(m)?.role.admission_rank().unwrap_or(0) < f,
                "the container is not before first",
            )?;
            r.premise(
                0,
                Fact::IndData(m, [n("gnp"), n("gnidx"), n("gnctors"), n("grec")]),
            )?;
            s.premise(SFact::Member(m, b, 0))?;
            check(n("nrules") == n("gnctors"), "rule count is not |m.ctors|")?;
        }
        "np-header-auxrule" => {
            let [a, j, m, ctor, nf] = ["a", "j", "m", "ctor", "nf"].map(n);
            s.np(token(13, a, j))?;
            s.np(NpFact::NpAux(b, f, a, m, n("gnp"), n("gnctors")))?;
            s.np(NpFact::NpAuxRule(b, f, a, j))?;
            s.np(NpFact::NpRuleE(
                b,
                f,
                n("k") + a,
                j,
                ctor,
                nf,
                n("rhs"),
                n("gen"),
            ))?;
            s.premise(SFact::CtorOf(ctor, m, j))?;
            r.premise(0, Fact::CtorData(ctor, n("gnp"), nf))?;
        }
        _ => return Err(Error(format!("unsupported ranked header rule {rule}"))),
    }
    Ok(None)
}
