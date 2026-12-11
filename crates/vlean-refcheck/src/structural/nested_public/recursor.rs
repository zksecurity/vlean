//! Replay of the `recursor` rules of the nested public certificate (`docs/nested-public/recursor.md`).

use vlean_cert::{ExprNode, Id, RuleInstance};

use super::NpFact;
use crate::structural::{Fact, Structural};
use crate::{number, require, Error, Result, Stores};

/// The bundle codes of `docs/nested-public/contract.md` §0 and the view level of `ctorView`.
pub(crate) const CTOR_REC: u64 = 3;
pub(crate) const STREAM: u64 = 4;
pub(crate) const CTOR_VIEW: u64 = 2;

const HDR: [&str; 16] = [
    "q",
    "nu",
    "n_p",
    "large",
    "k",
    "n_recs",
    "n_aux",
    "n_slots",
    "n_cls",
    "n_minors",
    "n_rules_tot",
    "n_tbls",
    "rec_prefix",
    "sort",
    "is_prop",
    "recursive",
];
const HDR_A: [&str; 12] = [
    "params",
    "holes",
    "t_holes",
    "phs",
    "chs",
    "id_lv",
    "sh_lv",
    "rec_lv",
    "elim",
    "names",
    "recs",
    "member_apps",
];
const REC: [&str; 7] = ["slot", "n_idx", "tgt", "n_rules", "ty", "cls", "gty"];
const CLS: [&str; 8] = [
    "ind",
    "lvls",
    "ds",
    "n_pc",
    "n_idx",
    "member",
    "n_ctors",
    "former_ty",
];

/// The fields of one row by name, with the key `(block, first)`.
pub(crate) struct Row<'a>(pub &'a RuleInstance);

impl Row<'_> {
    pub(crate) fn n(&self, name: &str) -> u64 {
        number(&self.0.fields, name)
    }

    pub(crate) fn key(&self) -> [u64; 2] {
        [self.n("block"), self.n("first")]
    }

    /// The fact `bus(K, lead…, prefix+names…)`.
    pub(crate) fn fact(&self, bus: &str, lead: &[u64], prefix: &str, names: &[&str]) -> NpFact {
        let values: Vec<_> = self
            .key()
            .into_iter()
            .chain(lead.iter().copied())
            .chain(names.iter().map(|name| self.n(&format!("{prefix}{name}"))))
            .collect();
        NpFact::from_parts(bus, &values).unwrap_or_else(|| unreachable!("{bus} arity"))
    }

    /// `NpHdr(K, h_*)`.
    pub(crate) fn hdr(&self) -> NpFact {
        self.fact("NpHdr", &[], "h_", &HDR)
    }

    /// `NpHdrA(K, a_*)`.
    pub(crate) fn hdr_a(&self) -> NpFact {
        self.fact("NpHdrA", &[], "a_", &HDR_A)
    }

    /// `NpRecE(K, r, …)` from the unprefixed fields.
    pub(crate) fn rec_e(&self, r: u64) -> NpFact {
        self.fact("NpRecE", &[r], "", &REC)
    }

    /// `NpCls(K, c, c_*)`.
    pub(crate) fn cls(&self, class: u64) -> NpFact {
        self.fact("NpCls", &[class], "c_", &CLS)
    }

    /// `NpRuleE(K, r, j, ctor, nf, rhs, gen)`.
    pub(crate) fn rule_e(&self, r: u64, j: u64) -> NpFact {
        self.fact("NpRuleE", &[r, j], "", &["ctor", "nf", "rhs", "gen"])
    }
}

/// The fact a `recursor` row concludes.
pub(super) fn conclusion(row: &RuleInstance) -> Option<NpFact> {
    let w = Row(row);
    let n = |name| w.n(name);
    let [b, f] = w.key();
    Some(match row.rule.as_str() {
        rule if rule.starts_with("np-recursor-rec-") => NpFact::NpRecOk(b, f, n("r")),
        "np-recursor-shape-nil" => NpFact::NpShape(b, f, n("r"), 0),
        "np-recursor-shape-step" => NpFact::NpShape(b, f, n("r"), n("j").checked_add(1)?),
        "np-recursor-keys-nil" => NpFact::NpKeys(b, f, n("r"), n("j"), 0),
        "np-recursor-keys-step" => NpFact::NpKeys(b, f, n("r"), n("j"), n("j2").checked_add(1)?),
        "np-recursor-nested-plain" | "np-recursor-nested-aux" => NpFact::NpNestedOk(b, f, n("r")),
        "np-recursor-recty" => NpFact::NpRecTy(b, f, n("r")),
        "np-recursor-rectydom-nil" => NpFact::NpRecTyDom(b, f, n("r"), 0),
        "np-recursor-rectydom-step" => NpFact::NpRecTyDom(b, f, n("r"), n("j").checked_add(1)?),
        "np-recursor-rule-eq" | "np-recursor-rule-at" => NpFact::NpRuleOk(b, f, n("r"), n("j")),
        "np-recursor-resall-nil" => NpFact::NpResAll(b, f, n("r"), n("j"), n("rbs"), n("len")),
        "np-recursor-resall-step" => NpFact::NpResAll(b, f, n("r"), n("j"), n("rbs"), n("i")),
        "np-recursor-agree" => NpFact::NpRuleAgree(b, f, n("r"), n("j")),
        "np-recursor-recsstep-nil" => NpFact::NpRecsStep(b, f, 0, 0),
        "np-recursor-recsstep-rule" => NpFact::NpRecsStep(b, f, n("r"), n("j").checked_add(1)?),
        "np-recursor-recsstep-next" => NpFact::NpRecsStep(b, f, n("r").checked_add(1)?, 0),
        "np-recursor-done" => NpFact::NpRecsDone(b, f),
        _ => return None,
    })
}

/// `e.looseBVarsBounded 0 ∧ e.hasFvar = false ∧ e.allLevelParamsDefined (recursorFormals)`.
fn closed(s: &Structural, row: &Row<'_>, e: Id) -> Result<()> {
    s.np(NpFact::NpLBB(e, 0))?;
    s.np(NpFact::NpNoFv(e))?;
    s.np(NpFact::NpLpIn(e, 0, row.n("h_nu") + row.n("h_large")))
}

/// Check an unranked `recursor` row.
pub(super) fn validate(s: &Structural, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
    let w = Row(row);
    let n = |name| w.n(name);
    let [b, f] = w.key();
    let np = |fact| s.np(fact);
    let shape = |ok: bool| require(ok, &format!("{} shape mismatch", row.rule));
    let expr = |id| stores.expressions.get(id).map(|e| &e.node);
    match row.rule.as_str() {
        whole if whole.starts_with("np-recursor-rec-") => {
            let (rule, eq) = match (whole.strip_suffix("-eq"), whole.strip_suffix("-at")) {
                (Some(case), _) => (case, true),
                (_, Some(case)) => (case, false),
                _ => return Err(Error(format!("unsupported recursor rule {whole}"))),
            };
            let (r, cls, ty, gty) = (n("r"), n("cls"), n("ty"), n("gty"));
            np(w.rec_e(r))?;
            np(w.hdr())?;
            np(w.cls(cls))?;
            require(cls < n("h_n_cls"), "np-recursor-rec class out of range")?;
            shape(matches!(expr(n("inf_ty"))?, ExprNode::Sort { .. }))?;
            np(NpFact::NpInfer(
                b,
                f,
                CTOR_REC,
                n("inf_h"),
                0,
                ty,
                n("inf_ty"),
            ))?;
            let (member, n_ctors, k, rule) = (n("c_member"), n("c_n_ctors"), n("h_k"), rule);
            if rule == "np-recursor-rec-outside" {
                require(member == 0, "np-recursor-rec-outside member class")?;
                require(
                    n("tgt") == k,
                    "np-recursor-rec target is not the class member",
                )?;
            } else {
                require(member != 0, &format!("{rule} outside class"))?;
                require(
                    n("tgt") == member - 1,
                    "np-recursor-rec target is not the class member",
                )?;
                let (one, prop) = (n_ctors == 1, n("h_is_prop"));
                let sole = || require(one, &format!("{rule} not one constructor"));
                let single = || require(k == 1, &format!("{rule} not one member"));
                match rule {
                    "np-recursor-rec-many" => {
                        require(!one, "np-recursor-rec-many one constructor")?
                    }
                    "np-recursor-rec-k" => {
                        sole()?;
                        require(k != 1, "np-recursor-rec-k K-shaped block")?
                    }
                    "np-recursor-rec-prop" => {
                        sole()?;
                        single()?;
                        require(prop == 0, "np-recursor-rec-prop not a type")?
                    }
                    "np-recursor-rec-fields" => {
                        sole()?;
                        single()?;
                        require(prop == 1, "np-recursor-rec-fields not a proposition")?;
                        np(NpFact::NpClsCtor(b, f, cls, 0, n("k0_slot"), n("k0_nf")))?;
                        require(
                            n("k0_nf") != 0,
                            "np-recursor-rec-fields recursor is a K target",
                        )?;
                    }
                    _ => return Err(Error(format!("unsupported recursor rule {whole}"))),
                }
            }
            require(
                n("h_rec_prefix") == n("h_n_p") + n("h_n_slots"),
                "np-recursor-rec prefix is not nP + |slots|",
            )?;
            require(
                n("n_idx") == n("c_n_idx"),
                "np-recursor-rec major is not rP + nIdx",
            )?;
            np(NpFact::NpGenRecTy(b, f, cls, gty))?;
            closed(s, &w, gty)?;
            shape(matches!(expr(n("g_ty"))?, ExprNode::Sort { .. }))?;
            np(NpFact::NpInfer(b, f, CTOR_REC, n("g_h"), 0, gty, n("g_ty")))?;
            np(NpFact::NpCmpAt(b, f, CTOR_REC, 0, ty, gty))?;
            require(
                n("n_rules") == n("c_n_ctors"),
                "np-recursor-rec rule count is not the class's constructor count",
            )?;
            np(NpFact::NpShape(b, f, r, n("n_rules")))?;
            np(NpFact::NpNestedOk(b, f, r))?;
            if eq {
                require(
                    ty == gty,
                    "np-recursor-rec-eq stream type is not the generated one",
                )
            } else {
                np(NpFact::NpRecTy(b, f, r))
            }
        }
        "np-recursor-shape-nil"
        | "np-recursor-keys-nil"
        | "np-recursor-rectydom-nil"
        | "np-recursor-recsstep-nil" => Ok(()),
        "np-recursor-shape-step" => {
            let (r, j) = (n("r"), n("j"));
            np(w.rule_e(r, j))?;
            np(w.rec_e(r))?;
            np(NpFact::NpShape(b, f, r, j))?;
            np(NpFact::NpClsCtor(b, f, n("cls"), j, n("ctor"), n("nf")))
        }
        "np-recursor-keys-step" => {
            let (r, j, j2) = (n("r"), n("j"), n("j2"));
            np(w.rule_e(r, j))?;
            np(NpFact::NpRuleE(
                b,
                f,
                r,
                j2,
                n("ctor2"),
                n("nf2"),
                n("rhs2"),
                n("gen2"),
            ))?;
            np(NpFact::NpKeys(b, f, r, j, j2))?;
            require(
                n("ctor") != n("ctor2"),
                "np-recursor-keys-step repeats a constructor",
            )
        }
        "np-recursor-nested-plain" => {
            np(w.rec_e(n("r")))?;
            np(w.cls(n("cls")))?;
            require(n("c_member") != 0, "np-recursor-nested-plain outside class")
        }
        "np-recursor-nested-aux" => {
            np(w.rec_e(n("r")))?;
            np(w.hdr())?;
            np(w.cls(n("cls")))?;
            require(n("c_member") == 0, "np-recursor-nested-aux member class")?;
            let rp = n("h_rec_prefix");
            let mi = rp + n("n_idx");
            let (pins, lifted, bv) = (n("pins"), n("lifted"), n("bv"));
            np(NpFact::NpMap(
                6,
                rp,
                0,
                0,
                n("ea"),
                n("la"),
                n("c_ds"),
                pins,
            ))?;
            np(NpFact::NpStrip(n("ty"), mi, n("pre"), n("body")))?;
            let dom = n("dom");
            shape(matches!(*expr(n("body"))?, ExprNode::Pi { domain, .. } if domain == dom))?;
            s.premise(Fact::Spine(n("dom"), n("head"), n("args")))?;
            let ExprNode::Const { levels, .. } = *expr(n("head"))? else {
                return shape(false);
            };
            require(
                levels == n("c_lvls"),
                "np-recursor-nested-aux levels differ",
            )?;
            np(NpFact::NpMap(
                2,
                mi - rp,
                0,
                0,
                n("ea"),
                n("la"),
                pins,
                lifted,
            ))?;
            shape(stores.expression_arrays.get(bv)?.len == mi - rp)?;
            np(NpFact::NpBvarSeq(bv, mi - rp))?;
            s.premise(Fact::Concat(lifted, bv, n("args")))
        }
        "np-recursor-recty" => {
            let (r, ty, gty) = (n("r"), n("ty"), n("gty"));
            np(w.rec_e(r))?;
            np(w.hdr())?;
            closed(s, &w, ty)?;
            np(NpFact::NpNoFv(gty))?;
            shape(matches!(expr(n("inf_ty"))?, ExprNode::Sort { .. }))?;
            np(NpFact::NpInfer(
                b,
                f,
                STREAM,
                n("inf_h"),
                0,
                ty,
                n("inf_ty"),
            ))?;
            let depth = n("h_rec_prefix") + n("n_idx") + 1;
            np(NpFact::NpOpen(ty, depth, 0, n("sfvs"), n("srest")))?;
            np(NpFact::NpOpen(gty, depth, 0, n("gfvs"), n("grest")))?;
            np(NpFact::NpRecTyDom(b, f, r, depth))?;
            np(NpFact::NpStream(
                b,
                f,
                STREAM,
                n("st_h"),
                depth,
                n("srest"),
                n("grest"),
            ))
        }
        "np-recursor-rectydom-step" => {
            let (r, j) = (n("r"), n("j"));
            np(NpFact::NpRecTyDom(b, f, r, j))?;
            np(w.rec_e(r))?;
            np(w.hdr())?;
            let depth = n("h_rec_prefix") + n("n_idx") + 1;
            np(NpFact::NpOpen(n("ty"), depth, 0, n("sfvs"), n("srest")))?;
            np(NpFact::NpOpen(n("gty"), depth, 0, n("gfvs"), n("grest")))?;
            s.premise(Fact::Get(n("sfvs"), j, n("x")))?;
            s.premise(Fact::Get(n("gfvs"), j, n("y")))?;
            let (ExprNode::Fvar { ty: xt, .. }, ExprNode::Fvar { ty: yt, .. }) =
                (expr(n("x"))?.clone(), expr(n("y"))?.clone())
            else {
                return shape(false);
            };
            np(NpFact::NpStream(b, f, STREAM, n("st_h"), j, xt, yt))
        }
        "np-recursor-rule-eq" | "np-recursor-rule-at" => {
            let (r, j, cls, rhs, gen) = (n("r"), n("j"), n("cls"), n("rhs"), n("gen"));
            np(w.rule_e(r, j))?;
            np(w.rec_e(r))?;
            np(w.hdr())?;
            np(w.hdr_a())?;
            np(NpFact::NpGenCtor(
                b,
                f,
                cls,
                j,
                n("x_slot"),
                n("x_nf"),
                n("x_ty_d"),
                n("x_ty_n"),
                n("x_s"),
            ))?;
            np(NpFact::NpGenRule(b, f, cls, j, n("a_rec_lv"), gen))?;
            closed(s, &w, gen)?;
            let binders = n("h_n_p") + n("h_n_slots") + n("x_nf");
            np(NpFact::NpStripL(gen, binders, n("rbs"), n("gbody")))?;
            np(NpFact::NpResAll(b, f, r, j, n("rbs"), 0))?;
            np(NpFact::NpInfer(
                b,
                f,
                STREAM,
                n("inf_h"),
                0,
                gen,
                n("inf_ty"),
            ))?;
            let binders = n("h_rec_prefix") + n("nf");
            np(NpFact::NpStripL(rhs, binders, n("rds"), n("rbody")))?;
            if row.rule == "np-recursor-rule-eq" {
                require(
                    rhs == gen,
                    "np-recursor-rule-eq rule is not the generated one",
                )?;
            } else {
                np(NpFact::NpRuleAgree(b, f, r, j))?;
            }
            np(NpFact::NpKeys(b, f, r, j, j))
        }
        "np-recursor-resall-nil" => shape(stores.expression_arrays.get(n("rbs"))?.len == n("len")),
        "np-recursor-resall-step" => {
            let (r, j, rbs, i) = (n("r"), n("j"), n("rbs"), n("i"));
            np(NpFact::NpResAll(b, f, r, j, rbs, i + 1))?;
            s.premise(Fact::Get(rbs, i, n("b")))?;
            np(NpFact::NpRes(b, f, CTOR_VIEW, n("b")))
        }
        "np-recursor-agree" => {
            let (r, j, rhs, gen) = (n("r"), n("j"), n("rhs"), n("gen"));
            np(w.rule_e(r, j))?;
            np(w.hdr())?;
            closed(s, &w, rhs)?;
            np(NpFact::NpNoFv(gen))?;
            let (ts, tg) = (n("ts"), n("tg"));
            np(NpFact::NpInfer(b, f, STREAM, n("h1"), 0, rhs, ts))?;
            np(NpFact::NpInfer(b, f, STREAM, n("h2"), 0, gen, tg))?;
            np(NpFact::NpStream(b, f, STREAM, n("h3"), 0, ts, tg))?;
            np(NpFact::NpStream(b, f, STREAM, n("h4"), 0, rhs, gen))
        }
        "np-recursor-recsstep-rule" => {
            let (r, j) = (n("r"), n("j"));
            np(NpFact::NpRecsStep(b, f, r, j))?;
            np(NpFact::NpRuleOk(b, f, r, j))
        }
        "np-recursor-recsstep-next" => {
            let (r, j) = (n("r"), n("j"));
            np(w.rec_e(r))?;
            np(NpFact::NpRecsStep(b, f, r, j))?;
            require(
                j == n("n_rules"),
                "np-recursor-recsstep-next before the last rule",
            )?;
            np(NpFact::NpRecOk(b, f, r))
        }
        "np-recursor-done" => {
            np(w.hdr())?;
            np(NpFact::NpRecsStep(b, f, n("h_n_recs"), 0))
        }
        _ => Err(Error(format!("unsupported recursor rule {}", row.rule))),
    }
}
