//! The `walk` rules of the nested public certificate (`docs/nested-public/walk.md`): the positivity
//! walk of `fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean`, the sites of
//! `NestedPublicSites.lean`, and the con-leche helpers they call (`docs/nested-public/contract.md`
//! §1.10).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-walk-const" => walk_const(r),
        "np-walk-pi" => walk_pi(r),
        "np-walk-hole" => walk_hole(r),
        "np-walk-frame-hole" => walk_frame_hole(r),
        "np-walk-cont-app-flat"
        | "np-walk-cont-app-stack"
        | "np-walk-cont-let-flat"
        | "np-walk-cont-let-stack" => walk_cont(r, rule),
        "np-walk-fvball-nil" | "np-walk-fvball-cons" => fvball(r, rule),
        "np-walk-frame" => walk_frame(r),
        "np-walk-ctors-nil" => walk_ctors_nil(r),
        "np-walk-ctors-cons" => walk_ctors_cons(r),
        "np-walk-tele-nil" => walk_tele_nil(r),
        "np-walk-tele-cons" => walk_tele_cons(r),
        "np-walk-notin-nil" | "np-walk-notin-cons" => notin(r, rule),
        "np-walk-uniform" => uniform(r),
        "np-walk-rootfuel-nil"
        | "np-walk-rootfuel-step"
        | "np-walk-rootwalk"
        | "np-walk-rootwalkall-nil"
        | "np-walk-rootwalkall-step"
        | "np-walk-rootloop-nil"
        | "np-walk-rootloop-step"
        | "np-walk-rootloop-next"
        | "np-walk-root" => root(r, rule),
        "np-walk-absctor" => absctor(r),
        "np-walk-roottele" => roottele(r),
        "np-walk-fields-nil"
        | "np-walk-fields-step-type"
        | "np-walk-fields-step-small"
        | "np-walk-fields-step-zero"
        | "np-walk-fields-step-index" => fields(r, rule),
        "np-walk-holes-nil" | "np-walk-holes-step" => holes(r, rule),
        "np-walk-seedfuel-nil" | "np-walk-seedfuel-step" => seedfuel(r, rule),
        "np-walk-seedmap-nil" | "np-walk-seedmap-cons" => seedmap(r, rule),
        "np-walk-seed" => seed(r),
        "np-walk-crest" => crest(r),
        "np-walk-img-nil" | "np-walk-img-member" | "np-walk-img-frame" | "np-walk-img-none" => {
            img(r, rule)
        }
        "np-walk-ctornf" => ctornf(r),
        "np-walk-groupctors-nil"
        | "np-walk-groupctors-cons-eq"
        | "np-walk-groupctors-cons-empty" => groupctors(r, rule),
        "np-walk-filterne-nil" | "np-walk-filterne-keep" | "np-walk-filterne-drop" => {
            filterne(r, rule)
        }
        "np-walk-mates-start" | "np-walk-mates-keep" | "np-walk-mates-dup" => mates(r, rule),
        "np-walk-instlit" => instlit(r),
        "np-walk-instbind-nil" | "np-walk-instbind-step" => instbind(r, rule),
        "np-walk-keyat" => keyat(r),
        "np-walk-site-none" | "np-walk-site-pi" | "np-walk-site-let" | "np-walk-site-fvar"
        | "np-walk-site-ind" => site(r, rule),
        "np-walk-sites-nil" | "np-walk-sites-step" => sites(r, rule),
        "np-walk-grpcheck-nil" | "np-walk-grpcheck-step-head" | "np-walk-grpcheck-step-tail" => {
            grpcheck(r, rule)
        }
        "np-walk-grpnews-nil" | "np-walk-grpnews-cons" => grpnews(r, rule),
        "np-walk-u4-nil" | "np-walk-u4-ord" | "np-walk-u4-rec" | "np-walk-u4-rec-short" => {
            u4(r, rule)
        }
        "np-walk-progscoped-nil" | "np-walk-progscoped-cons" => progscoped(r, rule),
        "np-walk-entry-ok"
        | "np-walk-entry-none-name"
        | "np-walk-entry-none-head"
        | "np-walk-entry-none-short"
        | "np-walk-entry-none-kind" => entry(r, rule),
        "np-walk-container-nil"
        | "np-walk-container-keep"
        | "np-walk-container-skip"
        | "np-walk-container-res-empty"
        | "np-walk-container-res-some" => container(r, rule),
        _ => unreachable!("{rule} has no walk implementation"),
    }
}

/// The certificate key `K = (block, first)`.
fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The view level of `ctx.find?`: the positivity context looks outside containers up in the
/// source view (`NestedPublicRelaxedCertificate.lean` `relaxedCtx`).
const SOURCE: u32 = 0;

/// The bound on `t` of a kind code `c + 8t` (`NestFieldKind`, `docs/nested-public/contract.md` §0):
/// `c + 8t < 2^28`.
const KIND_INDEX_BOUND: u32 = 1 << 25;

/// `nestCtorEntry C (ctx.find? k)` (con-leche `Kernel/Inductives/Positivity.lean:422–432`), one
/// rule per case; `none` is `ok = nPc = nF = 0`.
fn entry(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let (container, ctor) = (r.n("container"), r.n("k"));
    let none = |r: &mut Rule<'_>| {
        r.give_fact(np_ctor_entry(
            &k,
            container.clone(),
            ctor.clone(),
            c(0),
            c(0),
            c(0),
        ));
    };
    if rule == "np-walk-entry-none-kind" {
        // `| _ => none`: `k` has no constructor record.
        r.need_fact(np_view_not(&k, ctor.clone(), c(2)));
        return none(r);
    }
    // `| .ctorInfo cv nPc nF _ => match cv.type.stripPis (nPc + nF) with`.
    let [arity, ty, np, nf, parent] = ["arity", "ty", "np", "nf", "parent"].map(|f| r.n(f));
    r.need_fact(np_view_ctor(
        &k,
        c(SOURCE),
        ctor.clone(),
        arity,
        ty.clone(),
        np.clone(),
        nf.clone(),
        parent,
    ));
    if rule == "np-walk-entry-none-short" {
        // `| none => none`: fewer than `nPc + nF` leading `Π` (`docs/nested-public/contract.md` §0,
        // decision 2).
        let [n, ds, res] = ["n", "ds", "res"].map(|f| r.n(f));
        r.need_fact(np_pi_all(ty, n.clone(), ds, res));
        r.lt(n, np + nf);
        return none(r);
    }
    // `| some (_, body) => match body.getAppFn with`.
    let [ds, body, head, args] = ["ds", "body", "head", "args"].map(|f| r.n(f));
    r.need_fact(np_strip(ty, np.clone() + nf.clone(), ds, body.clone()));
    r.need(Bus::Spine, [body, head.clone(), args]);
    match rule {
        // `| .const n _ => if n == C then some (cv, nPc, nF)`.
        "np-walk-entry-ok" => {
            r.ex(head, CONST, std::slice::from_ref(&container));
            r.give_fact(np_ctor_entry(&k, container, ctor, c(1), np, nf));
        }
        // `… else none`.
        "np-walk-entry-none-name" => {
            let [slot, ..] = r.ex(head, CONST, &[]).fields;
            let same = r.s.is_zero(&r.g, slot - container.clone());
            r.eq(same, c(0));
            none(r);
        }
        // `| _ => none`: the head is no constant.
        _ => {
            let node = expression(&mut r.s, &r.g, head);
            let is_const = r.s.is_zero(&r.g, node.kind - c(CONST));
            r.eq(is_const, c(0));
            none(r);
        }
    }
}

/// `nestContainer ctx C` (con-leche `Kernel/Inductives/Positivity.lean:440–447`): `nil`, `keep`
/// and `skip` are core `filterMap`'s equations over `caps.ctors.drop i` (`[] => []`, `a :: as =>
/// match f a with | none => filterMap f as | some b => b :: filterMap f as`; `NpContainer`, with
/// the head's `nPc`), `res-empty` and `res-some` the two cases of `match cs with`, read at `i = 0`.
/// The following `cs.map fun c => (c.1, c.2.2)` (`:446`) leaves the array unchanged: each entry
/// is `const(k)`, and every component of the tuple is a function of `k` (`NpCtorEntry`).
fn container(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cc = r.n("container");
    // `match ctx.find? C with | some (.indInfo _ caps) =>`.
    let [arity, ty, nparams, n_idx, all, ctors] =
        ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(|f| r.n(f));
    r.need_fact(np_view_ind(
        &k,
        c(SOURCE),
        cc.clone(),
        arity,
        ty,
        nparams.clone(),
        n_idx,
        all,
        ctors.clone(),
    ));
    let acc = r.n("acc");
    match rule {
        // `[].filterMap f = []`.
        "np-walk-container-nil" => {
            let i = r.n("i");
            let [_, _, _, len, ..] = r.ea(ctors);
            r.eq(i.clone(), len);
            let [snoc, ..] = r.ea(acc.clone());
            r.eq(snoc, c(0));
            r.give_fact(np_container(&k, cc, i, acc, c(0)));
        }
        // `f n = (ctx.find? n).bind (nestCtorEntry C)` at entry `i`.
        "np-walk-container-keep" | "np-walk-container-skip" => {
            let [i, x, ctor] = ["i", "x", "k"].map(|f| r.n(f));
            r.need(Bus::Get, [ctors, i.clone(), x.clone()]);
            r.ex(x, CONST, std::slice::from_ref(&ctor));
            if rule == "np-walk-container-skip" {
                // `none => filterMap f as`.
                let first_pc = r.n("first_pc");
                r.need_fact(np_ctor_entry(&k, cc.clone(), ctor, c(0), c(0), c(0)));
                r.need_fact(np_container(
                    &k,
                    cc.clone(),
                    i.clone() + c(1),
                    acc.clone(),
                    first_pc.clone(),
                ));
                return r.give_fact(np_container(&k, cc, i, acc, first_pc));
            }
            // `some b => b :: filterMap f as`, `b`'s `nPc` the new head's.
            let [np, nf, entry, lnil, nil, sx, rest, first_rest] = [
                "np",
                "nf",
                "entry",
                "lnil",
                "nil",
                "sx",
                "acc_prime",
                "first_pc_prime",
            ]
            .map(|f| r.n(f));
            r.need_fact(np_ctor_entry(
                &k,
                cc.clone(),
                ctor.clone(),
                c(1),
                np.clone(),
                nf,
            ));
            r.ex(entry.clone(), CONST, &[ctor, lnil.clone()]);
            let [snoc, ..] = r.la(lnil);
            r.eq(snoc, c(0));
            r.need_fact(np_container(
                &k,
                cc.clone(),
                i.clone() + c(1),
                rest.clone(),
                first_rest,
            ));
            let [snoc, ..] = r.ea(nil.clone());
            r.eq(snoc, c(0));
            r.array(false, sx.clone(), nil, entry);
            r.need(Bus::Concat, [sx, rest, acc.clone()]);
            r.give_fact(np_container(&k, cc, i, acc, np));
        }
        // `match cs with | [] => some (caps.nparams, [])` and `| (_, nPc, _) :: _ => some (nPc,
        // cs.map fun c => (c.1, c.2.2))`, `cs` the whole list.
        _ => {
            let first_pc = r.n("first_pc");
            r.need_fact(np_container(
                &k,
                cc.clone(),
                c(0),
                acc.clone(),
                first_pc.clone(),
            ));
            let [snoc, ..] = r.ea(acc.clone());
            if rule == "np-walk-container-res-empty" {
                r.eq(snoc, c(0));
                r.give_fact(np_container_res(&k, cc, nparams, acc));
            } else {
                r.eq(snoc, c(1));
                r.give_fact(np_container_res(&k, cc, first_pc, acc));
            }
        }
    }
}

/// The fields of `NpHdr` and `NpHdrA` after the key.
const HDR: [&str; 16] = [
    "hq",
    "hnu",
    "n_p",
    "hlarge",
    "hk",
    "hnrecs",
    "hnaux",
    "hnslots",
    "hncls",
    "hnminors",
    "hnrules",
    "hntbls",
    "hrecpre",
    "hsort",
    "hisprop",
    "hrecursive",
];
const HDRA: [&str; 12] = [
    "hparams", "hholes", "hth", "hphs", "hchs", "hidlv", "hshlv", "hreclv", "helim", "names",
    "hrecs", "hmapps",
];

/// The positivity context the walk reads: `ctx.nP`, `ctx.names` and `ctx.hiAt 0`, from the
/// header (`NpHdr`, `NpHdrA`).
struct Ctx {
    n_p: E,
    names: E,
    hi0: E,
}

fn ctx(r: &mut Rule<'_>) -> Ctx {
    let k = key(r);
    let [q, nu, n_p, large, km, nrecs, naux, nslots, ncls, nminors, nrules, ntbls, recpre, sort, prop, rec] =
        HDR.map(|f| r.n(f));
    r.need_fact(np_hdr(
        &k,
        q,
        nu,
        n_p.clone(),
        large,
        km,
        nrecs,
        naux,
        nslots,
        ncls,
        nminors,
        nrules,
        ntbls,
        recpre,
        sort,
        prop,
        rec,
    ));
    let [params, holes, th, phs, chs, idlv, shlv, reclv, elim, names, recs, mapps] =
        HDRA.map(|f| r.n(f));
    r.need_fact(np_hdr_a(
        &k,
        params,
        holes,
        th,
        phs,
        chs,
        idlv,
        shlv,
        reclv,
        elim,
        names.clone(),
        recs,
        mapps,
    ));
    // `ctx.hiAt 0 = ctx.nP + ctx.names.length`.
    let [_, _, _, len, ..] = r.ea(names.clone());
    Ctx {
        hi0: n_p.clone() + len,
        n_p,
        names,
    }
}

/// The walk parameters `(h, n, act, pK, pH, pB)` of a row.
fn wp(r: &Rule<'_>) -> [E; 6] {
    ["h", "n", "act", "p_k", "p_h", "p_b"].map(|f| r.n(f))
}

impl Ctx {
    /// `ctx.hiAt prog.length`, with `prog` read as `pK`.
    fn hi_at(&self, r: &mut Rule<'_>, p_k: E) -> E {
        let [_, _, _, len, ..] = r.ea(p_k);
        self.hi0.clone() + len
    }

    /// `x.nestOcc ctx.names ctx.nP hi = bit`.
    fn occ(&self, r: &mut Rule<'_>, x: E, hi: E, bit: E) {
        r.need_fact(np_occ(x, self.names.clone(), self.n_p.clone(), hi, bit));
    }

    /// `∀ y ∈ xs, y.nestOcc ctx.names ctx.nP hi = false`.
    fn occ_none(&self, r: &mut Rule<'_>, xs: E, hi: E) {
        r.need_fact(np_occ_any(
            xs,
            self.names.clone(),
            self.n_p.clone(),
            hi,
            c(0),
            c(0),
        ));
    }
}

/// `WalkAt n (field act prog dep kb e code nf)` with the row's walk parameters.
fn field_fact(r: &Rule<'_>, [h, n, act, p_k, p_h, p_b]: [E; 6], code: E, nf: E) -> Fact<13> {
    let k = key(r);
    let [dep, kb, e] = ["dep", "kb", "e"].map(|f| r.n(f));
    np_walk_field(&k, h, n, act, p_k, p_h, p_b, dep, kb, e, code, nf)
}

/// `HeadNormalAt stage ps e w` at the former bundle (stage 1, `ps = formals`).
fn head_normal(r: &mut Rule<'_>, e: E, w: E) {
    let k = key(r);
    let hh = r.n("hh");
    r.need_fact(np_hn(&k, c(1), c(0), hh, e, w));
}

/// `WalkAt.const` (`NestedPublicPositiveWalk.lean:45–51`).
fn walk_const(r: &mut Rule<'_>) {
    let p = wp(r);
    let x = ctx(r);
    let hi = x.hi_at(r, p[3].clone());
    let k = key(r);
    let [e, w, hn, bit_e, nf] = ["e", "w", "hn", "bit_e", "nf"].map(|f| r.n(f));
    // The conclusion is at fuel `n + 1`.
    r.le(c(1), p[1].clone());
    // `hw : NormalAt stage ps view e w`.
    r.need_fact(np_norm(&k, c(1), hn, e.clone(), w.clone()));
    // `hocc : w.nestOcc … = false`.
    x.occ(r, w.clone(), hi.clone(), c(0));
    // The recorded form: `if e.nestOcc … then w else e`.
    x.occ(r, e.clone(), hi, bit_e.clone());
    let change = r.s.and(bit_e, w - e.clone());
    r.eq(nf.clone(), e + change);
    let fact = field_fact(r, p, c(0), nf);
    r.give_fact(fact);
}

/// `WalkAt.pi` (`NestedPublicPositiveWalk.lean:52–62`).
fn walk_pi(r: &mut Rule<'_>) {
    let p = wp(r);
    let x = ctx(r);
    let hi = x.hi_at(r, p[3].clone());
    let k = key(r);
    let [dep, kb, e, a, b, fv, b2, h2, m, code, nb, abs, nf] = [
        "dep", "kb", "e", "a", "b", "fv", "b_prime", "h_prime", "m", "code", "nb", "abs", "nf",
    ]
    .map(|f| r.n(f));
    // `literal : e = .forallE a b`.
    r.ex(e.clone(), PI, &[a.clone(), b.clone()]);
    // `hw : HeadNormalAt stage ps e (.forallE a b)`.
    head_normal(r, e.clone(), e.clone());
    // `hocc`, `ha`.
    x.occ(r, e, hi.clone(), c(1));
    x.occ(r, a.clone(), hi, c(0));
    // `hm : m < n`.
    r.lt(m.clone(), p[1].clone());
    // `hb : WalkAt m (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)`.
    r.ex(fv.clone(), FVAR, &[dep.clone(), a.clone()]);
    r.need_fact(np_inst1(b, fv, c(0), b2.clone()));
    let [h, _, act, p_k, p_h, p_b] = p.clone();
    r.lt(h2.clone(), h);
    r.need_fact(np_walk_field(
        &k,
        h2,
        m,
        act,
        p_k,
        p_h,
        p_b,
        dep.clone() + c(1),
        kb + c(1),
        b2,
        code.clone(),
        nb.clone(),
    ));
    // The conclusion's form `.forallE a (nb.abstract1 dep)`.
    r.need_fact(np_abs1(nb, dep, c(0), abs.clone()));
    r.ex(nf.clone(), PI, &[a, abs]);
    let fact = field_fact(r, p, code, nf);
    r.give_fact(fact);
}

/// `w.getAppFn = .fvar i ty` and the arguments `args`: reads `Spine(w, head, args)`.
fn fvar_head(r: &mut Rule<'_>, w: E) -> (E, E) {
    let [head, args, i, ty] = ["head", "args", "i", "ty"].map(|f| r.n(f));
    r.need(Bus::Spine, [w, head.clone(), args.clone()]);
    r.ex(head, FVAR, &[i.clone(), ty]);
    (i, args)
}

/// `WalkAt.hole` (`NestedPublicPositiveWalk.lean:63–72`).
fn walk_hole(r: &mut Rule<'_>) {
    let p = wp(r);
    let x = ctx(r);
    let hi = x.hi_at(r, p[3].clone());
    let k = key(r);
    let [kb, e, w] = ["kb", "e", "w"].map(|f| r.n(f));
    r.le(c(1), p[1].clone());
    head_normal(r, e, w.clone());
    x.occ(r, w.clone(), hi.clone(), c(1));
    let (i, args) = fvar_head(r, w.clone());
    // `hlo : ctx.nP ≤ i`, `hhi : i < ctx.hiAt 0`.
    r.le(x.n_p.clone(), i.clone());
    r.lt(i.clone(), x.hi0.clone());
    // `hlen : w.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0`: member `i - nP` exists.
    let t = i - x.n_p.clone();
    let [slot, n_idx, n_ctors, ty, ty_r] =
        ["mem_slot", "mem_n_idx", "mem_n_ctors", "mem_ty", "mem_ty_r"].map(|f| r.n(f));
    r.need_fact(np_mem(
        &k,
        t.clone(),
        slot,
        n_idx.clone(),
        n_ctors,
        ty,
        ty_r,
    ));
    let [_, _, _, len, ..] = r.ea(args.clone());
    r.eq(len, n_idx);
    // `hfree`.
    x.occ_none(r, args, hi);
    // `if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)`, encoded as the natural
    // `c + 8t` (`docs/nested-public/contract.md` §0): `t < 2^25` keeps the code below 2^28, so it
    // cannot wrap.
    r.lt(t.clone(), c(KIND_INDEX_BOUND));
    let kb_zero = r.s.is_zero(&r.g, kb);
    let code = c(2) - kb_zero + t.scale(8);
    let fact = field_fact(r, p, code, w);
    r.give_fact(fact);
}

/// `WalkAt.frameHole` (`NestedPublicPositiveWalk.lean:73–81`).
fn walk_frame_hole(r: &mut Rule<'_>) {
    let p = wp(r);
    let x = ctx(r);
    let hi = x.hi_at(r, p[3].clone());
    let [e, w, hv, hidx, hty, pn, pds, pres] =
        ["e", "w", "hv", "hidx", "hty", "pn", "pds", "pres"].map(|f| r.n(f));
    r.le(c(1), p[1].clone());
    head_normal(r, e, w.clone());
    x.occ(r, w.clone(), hi.clone(), c(1));
    let (i, args) = fvar_head(r, w.clone());
    // `hlo : ctx.hiAt 0 ≤ i`, `hhi : i < ctx.hiAt prog.length`.
    r.le(x.hi0.clone(), i.clone());
    r.lt(i.clone(), hi.clone());
    // `hk : prog.reverse[i - ctx.hiAt 0]? = some h`: the hole's variable, typed by its former,
    // whose binder count is `h.nIdx`.
    r.need(Bus::Get, [p[4].clone(), i - x.hi0.clone(), hv.clone()]);
    r.ex(hv, FVAR, &[hidx, hty.clone()]);
    r.need_fact(np_pi_all(hty, pn.clone(), pds, pres));
    // `hfree`, `har : w.getAppArgs.length = h.nIdx`.
    x.occ_none(r, args.clone(), hi);
    let [_, _, _, len, ..] = r.ea(args);
    r.eq(len, pn);
    let fact = field_fact(r, p, c(3), w);
    r.give_fact(fact);
}

/// `WalkAt.cont` (`NestedPublicPositiveWalk.lean:82–105`), one rule per disjunct of `literal`
/// (`app`, `let`) and per branch of `nestWalkStack`'s `if` (con-leche
/// `Kernel/Inductives/Positivity.lean:813–814`; `flat`, `stack`).
fn walk_cont(r: &mut Rule<'_>, rule: &str) {
    let p = wp(r);
    let [h, n, act, p_k, p_h, p_b] = p.clone();
    let x = ctx(r);
    let hi = x.hi_at(r, p_k.clone());
    let k = key(r);
    let [kb, e, w, hd, xargs] = ["kb", "e", "w", "hd", "xargs"].map(|f| r.n(f));
    let [cc, us, head, args, n_pc, cs, n_i, ds, idx, cty, keyt] = [
        "c", "us", "head", "args", "n_pc", "cs", "n_i", "ds", "idx", "cty", "keyt",
    ]
    .map(|f| r.n(f));
    let [g_n, g_t, g0, h2, m] = ["g_n", "g_t", "g0", "h_prime", "m"].map(|f| r.n(f));
    let by_let = rule.starts_with("np-walk-cont-let-");
    let flat = rule.ends_with("-flat");
    if by_let {
        // `literal`'s second disjunct: `act = [] ∧ ∃ ty v, e = .letE ty v (.bvar 0) ∧
        // v.getAppFn = .const c us`.
        let [lty, v, bz] = ["lty", "v", "bz"].map(|f| r.n(f));
        let [snoc, ..] = r.ea(act.clone());
        r.eq(snoc, c(0));
        r.ex(e.clone(), LET, &[lty, v.clone(), bz.clone()]);
        r.ex(bz, BVAR, &[c(0)]);
        r.need(Bus::Spine, [v, hd.clone(), xargs]);
    } else {
        // `literal`'s first disjunct: `e.getAppFn = .const c us`.
        r.need(Bus::Spine, [e.clone(), hd.clone(), xargs]);
    }
    r.ex(hd, CONST, &[cc.clone(), us.clone()]);
    // `hw`, `hocc`, `hfn : w.getAppFn = .const c us`.
    head_normal(r, e, w.clone());
    x.occ(r, w.clone(), hi.clone(), c(1));
    r.need(Bus::Spine, [w.clone(), head.clone(), args.clone()]);
    r.ex(head.clone(), CONST, &[cc.clone(), us.clone()]);
    // `hnm : ctx.names.contains c = false`; `hquot : c ≠ quotName` holds of every encoded name
    // (`Name.num .anonymous c`, `docs/nested-public/contract.md` §0, "Names").
    r.need(Bus::IndMember, [cc.clone(), x.names.clone(), c(0)]);
    // `hC : nestContainer ctx c = some (nPc, L)`, `hlen`.
    r.need_fact(np_container_res(&k, cc.clone(), n_pc.clone(), cs));
    let [_, _, _, len, ..] = r.ea(args.clone());
    r.eq(len, n_pc.clone() + n_i.clone());
    // `hidx` over `w.getAppArgs.drop nPc`.
    r.need_fact(np_drop_l(args.clone(), n_pc.clone(), idx.clone()));
    x.occ_none(r, idx, hi.clone());
    // `hds`, `hdsw` over `ds = w.getAppArgs.take nPc`.
    r.need_fact(np_take(args, n_pc, ds.clone()));
    r.need_fact(np_scope_a(ds.clone(), hi.clone(), c(0)));
    r.need_fact(np_wsc_a(ds.clone(), hi.clone(), c(0)));
    // `hsc : ProgScoped ctx prog`.
    r.need_fact(np_prog_scoped(&k, p_k.clone(), hi.clone(), c(0)));
    // `hnI : InstLit ctx (ctx.hiAt prog.length) ⟨c, us, ds⟩ nI cty`.
    r.need_fact(np_inst_lit(
        &k,
        hi.clone(),
        cc.clone(),
        us.clone(),
        ds.clone(),
        n_i,
        cty,
    ));
    // `hact : ⟨c, us, ds⟩ ∉ act`, the key as its term `c.{us} ds`.
    r.need(Bus::Apps, [head, ds.clone(), keyt.clone()]);
    r.need_fact(np_not_in(&k, act.clone(), keyt, c(0)));
    // `hhead : (grp.headD default).1 = c`.
    r.need(Bus::Get, [g_n.clone(), c(0), g0.clone()]);
    r.ex(g0, CONST, std::slice::from_ref(&cc));
    // `hm : m < n`; `hfr` under `nestWalkStack ctx prog ds = if ds.all (fun x => x.fvarB ≤
    // ctx.hiAt 0) then [] else prog`.
    r.lt(m.clone(), n);
    let (k2, h2s, b2) = if flat {
        r.need_fact(np_fvb_all(ds.clone(), x.hi0.clone(), c(0), c(1)));
        let nil = r.n("nil");
        let [snoc, ..] = r.ea(nil.clone());
        r.eq(snoc, c(0));
        (nil.clone(), nil.clone(), nil)
    } else {
        r.need_fact(np_fvb_all(ds.clone(), x.hi0.clone(), c(0), c(0)));
        (p_k, p_h, p_b)
    };
    r.lt(h2.clone(), h);
    r.need_fact(np_walk_frame(&k, h2, m, act, k2, h2s, b2, us, ds, g_n, g_t));
    // The kind `.nested (kb != 0)`.
    let kb_zero = r.s.is_zero(&r.g, kb);
    let fact = field_fact(r, p, c(5) - kb_zero, w);
    r.give_fact(fact);
}

/// `(xs.drop j).all (·.fvarB ≤ d) = res` (`nestWalkStack`'s condition, con-leche
/// `Kernel/Inductives/Positivity.lean:814`) by `List.all`'s equations: `[].all p = true`,
/// `(a :: as).all p = p a && as.all p`, the Bool computed as a product.
fn fvball(r: &mut Rule<'_>, rule: &str) {
    let [xs, d, j, res] = ["xs", "d", "j", "res"].map(|f| r.n(f));
    if rule == "np-walk-fvball-nil" {
        let [_, _, _, len, ..] = r.ea(xs.clone());
        r.eq(j.clone(), len);
        r.eq(res.clone(), c(1));
    } else {
        let [a, rest] = ["a", "res_prime"].map(|f| r.n(f));
        r.need(Bus::Get, [xs.clone(), j.clone(), a.clone()]);
        // `a.fvarB ≤ d` is `¬ d < a.fvarB`.
        let fvb = expression(&mut r.s, &r.g, a).fvb;
        let above = r.s.less_than(&r.g, d.clone(), fvb);
        r.need_fact(np_fvb_all(
            xs.clone(),
            d.clone(),
            j.clone() + c(1),
            rest.clone(),
        ));
        let both = r.s.and(c(1) - above, rest);
        r.eq(res.clone(), both);
    }
    r.give_fact(np_fvb_all(xs, d, j, res));
}

/// `WalkAt.frame` (`NestedPublicPositiveWalk.lean:106–126`).
fn walk_frame(r: &mut Rule<'_>) {
    let p = wp(r);
    let [h, n, act, p_k, p_h, p_b] = p.clone();
    let x = ctx(r);
    let hi = x.hi_at(r, p_k.clone());
    let k = key(r);
    let [us, ds, g_n, g_t, g0, hc] = ["us", "ds", "g_n", "g_t", "g0", "hc"].map(|f| r.n(f));
    let [v_arity, v_ty, v_nparams, v_n_idx, all, v_ctors] =
        ["v_arity", "v_ty", "v_nparams", "v_n_idx", "all", "v_ctors"].map(|f| r.n(f));
    let [cs0, nil, single, mates, cs, keys, holes, bases] = [
        "cs0", "nil", "single", "mates", "cs", "keys", "holes", "bases",
    ]
    .map(|f| r.n(f));
    let [act2, k2, h2s, b2, h2, m] = [
        "act_prime",
        "p_k_prime",
        "p_h_prime",
        "p_b_prime",
        "h_prime",
        "m",
    ]
    .map(|f| r.n(f));
    // `grp` is `gN` with the parallel types `gT`.
    let [snoc, _, _, groups, ..] = r.ea(g_n.clone());
    let [_, _, _, types, ..] = r.ea(g_t.clone());
    r.eq(groups.clone(), types);
    // `hne : grp ≠ []`.
    r.eq(snoc, c(1));
    // `hhd`: the head is no member (`c ≠ quotName` holds of every encoded name,
    // `docs/nested-public/contract.md` §0, "Names").
    r.need(Bus::Get, [g_n.clone(), c(0), g0.clone()]);
    r.ex(g0.clone(), CONST, std::slice::from_ref(&hc));
    r.need(Bus::IndMember, [hc.clone(), x.names.clone(), c(0)]);
    // `hhdC : ∃ L, nestContainer ctx head = some (ds.length, L)`.
    let [_, _, _, n_ds, ..] = r.ea(ds.clone());
    r.need_fact(np_container_res(&k, hc.clone(), n_ds.clone(), cs0));
    // `hnd`, `hinst`, `hblk`, `hkty` for every member.
    r.need_fact(np_grp_check(
        &k,
        hi.clone(),
        us.clone(),
        ds.clone(),
        g_n.clone(),
        g_t.clone(),
        c(0),
    ));
    // `hgrp : grp.map (·.1) = head :: nestFrameMates ctx head`, the mates over the whole
    // recorded block `nestBlockOf ctx head` (`IndCaps.all`). `hnd` and `hblk` are read in the
    // `NpGrpCheck` chain.
    r.need_fact(np_view_ind(
        &k,
        c(SOURCE),
        hc.clone(),
        v_arity,
        v_ty,
        v_nparams,
        v_n_idx,
        all.clone(),
        v_ctors,
    ));
    // `nestFrameMates ctx head = (nestBlockOf ctx head).eraseDups.filter (· != head)`: the
    // loop's last state `([], bs)` gives `bs.reverse`, then the filter.
    let [bs, ed] = ["bs", "ed"].map(|f| r.n(f));
    let [_, _, _, n_all, ..] = r.ea(all.clone());
    r.need_fact(np_frame_mates(&k, hc.clone(), all, n_all, bs.clone()));
    r.need(Bus::ArrayReverse, [bs, ed.clone()]);
    r.need_fact(np_filter_ne(ed, hc, c(0), mates.clone()));
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.array(false, single.clone(), nil.clone(), g0);
    r.need(Bus::Concat, [single, mates, g_n.clone()]);
    // `hctors : groupCtors ctx ds.length (grp.map (·.1)) = some ctors`.
    r.need_fact(np_group_ctors(&k, n_ds, g_n.clone(), c(0), cs.clone()));
    // The walked frame: `grpKeys ++ act`, `grpNews.reverse ++ prog` (stored reversed),
    // `grpHoles`, at `ctx.hiAt prog.length + grp.length`.
    r.need_fact(np_grp_news(
        &k,
        hi.clone(),
        us.clone(),
        ds.clone(),
        g_n.clone(),
        g_t.clone(),
        c(0),
        keys.clone(),
        holes.clone(),
        bases.clone(),
    ));
    // `grpHoles hi grp = grp.mapIdx fun i (_, ty) => .fvar (hi + i) ty` (`PosDeriv.lean:84–85`),
    // core `mapIdx.go` from `(0, #[])`; op 12 reads no level array, so it is read at the empty one
    // `lnil`, as its producers state it (`docs/nested-public/contract.md` §1.1, `NpMap`'s ignored
    // arrays).
    let lnil = r.n("lnil");
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.need_fact(np_map(
        c(12),
        hi.clone(),
        c(0),
        c(0),
        nil.clone(),
        lnil,
        g_t.clone(),
        holes.clone(),
    ));
    r.need(Bus::Concat, [keys.clone(), act, act2.clone()]);
    r.need(Bus::Concat, [p_k, keys, k2.clone()]);
    r.need(Bus::Concat, [p_h, holes.clone(), h2s.clone()]);
    r.need(Bus::Concat, [p_b, bases, b2.clone()]);
    // `hm : m ≤ n`, `hwalk`.
    r.le(m.clone(), n);
    r.lt(h2.clone(), h);
    r.need_fact(np_walk_ctors(
        &k,
        h2,
        m,
        act2,
        k2,
        h2s,
        b2,
        hi + groups,
        us.clone(),
        ds.clone(),
        g_n.clone(),
        holes,
        cs,
        c(0),
    ));
    let [h, n, act, p_k, p_h, p_b] = p;
    r.give_fact(np_walk_frame(
        &k, h, n, act, p_k, p_h, p_b, us, ds, g_n, g_t,
    ));
}

/// The fields `(hi, us, ds, names, holes, cs, from)` of a `ctors` judgment.
fn ctors_fields(r: &Rule<'_>) -> [E; 7] {
    ["hi", "us", "ds", "cnames", "holes", "cs", "from"].map(|f| r.n(f))
}

fn ctors_fact(r: &Rule<'_>, p: [E; 6], f: [E; 7]) -> Fact<15> {
    let k = key(r);
    let [h, n, act, p_k, p_h, p_b] = p;
    let [hi, us, ds, names, holes, cs, from] = f;
    np_walk_ctors(
        &k, h, n, act, p_k, p_h, p_b, hi, us, ds, names, holes, cs, from,
    )
}

/// `WalkAt.ctorsNil` (`NestedPublicPositiveWalk.lean:127–130`): `cs.drop from = []`.
fn walk_ctors_nil(r: &mut Rule<'_>) {
    let (p, f) = (wp(r), ctors_fields(r));
    let [_, _, _, len, ..] = r.ea(f[5].clone());
    r.eq(f[6].clone(), len);
    let fact = ctors_fact(r, p, f);
    r.give_fact(fact);
}

/// `WalkAt.ctorsCons` (`NestedPublicPositiveWalk.lean:131–149`) at `cs.drop from = (cv, nF) ::
/// …`.
fn walk_ctors_cons(r: &mut Rule<'_>) {
    let (p, f) = (wp(r), ctors_fields(r));
    let [h, n, act, p_k, p_h, p_b] = p.clone();
    let [hi, us, ds, names, holes, cs, from] = f.clone();
    let x = ctx(r);
    let k = key(r);
    let [xe, kc, f_arity, f_ty, f_np, nf, ti, crest, hinf, sv, ssv] = [
        "x", "k", "f_arity", "f_ty", "f_np", "nf", "ti", "crest", "hinf", "sv", "ssv",
    ]
    .map(|f| r.n(f));
    let [rds, rty, ks, nds, cur, rhead, rargs, h1, m1, h2, m2] = [
        "rds", "rty", "ks", "nds", "cur", "rhead", "rargs", "h1", "m1", "h2", "m2",
    ]
    .map(|f| r.n(f));
    // `hnd : Name.nodup cv.levelParams` holds by construction (`formals`,
    // `NestedSources.lean:21–22`). The constructor `(cv, nF)` at `from`: `cv` is `k`'s record, `nF`
    // its field count, read in the view holding the block's constructors (`NpFCtor`).
    r.need(Bus::Get, [cs.clone(), from.clone(), xe.clone()]);
    r.ex(xe, CONST, std::slice::from_ref(&kc));
    r.need_fact(np_fctor(
        &k,
        kc.clone(),
        f_arity.clone(),
        f_ty.clone(),
        f_np,
        nf.clone(),
    ));
    // `hcrest : nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
    // = some crest`.
    // The level list covers the declaration's universe parameters: Lean's `Level.subst` keeps a
    // parameter past the list as `param (num j)`, which the instantiation of the raw type cannot
    // express (raw `param j` is not `num j` when `L = 1`), so the circuit reads only lists that
    // cover them, as every honest certificate's do.
    let [_, _, _, n_us, _] = r.la(us.clone());
    r.le(f_arity, n_us);
    r.need_fact(np_linst(f_ty, us.clone(), ti.clone()));
    r.need_fact(np_crest(
        &k,
        names.clone(),
        us.clone(),
        ds.clone(),
        holes.clone(),
        ti,
        crest.clone(),
    ));
    // `hty : InferAt … hi crest (.sort sv)`.
    r.ex(ssv.clone(), SORT, &[sv]);
    r.need_fact(np_infer(&k, c(1), hinf, hi.clone(), crest.clone(), ssv));
    // `hrow : P (nestCtorNf ctx prog hi us ds cv nds cur)`.
    r.need_fact(np_ctor_nf(
        &k,
        p_k.clone(),
        p_h.clone(),
        p_b.clone(),
        hi.clone(),
        us.clone(),
        ds.clone(),
        kc.clone(),
        nds.clone(),
        cur.clone(),
        rds.clone(),
        rty.clone(),
    ));
    r.need_fact(np_row(&k, kc, us.clone(), rds, rty));
    // `hm₁`, `htele : WalkAt m₁ (.tele act prog hi nF 0 crest ks nds cur)`.
    r.le(m1.clone(), n.clone());
    r.lt(h1.clone(), h.clone());
    r.need_fact(np_walk_tele(
        &k,
        h1,
        m1,
        act.clone(),
        p_k.clone(),
        p_h.clone(),
        p_b.clone(),
        hi.clone(),
        nf,
        c(0),
        crest,
        ks.clone(),
        nds.clone(),
        cur.clone(),
    ));
    // `hu4`.
    r.need_fact(np_u4(&k, hi.clone(), ks, nds, cur.clone(), c(0)));
    // `hres : nestResHead cur = true`: the result's head is a free variable.
    r.need(Bus::Spine, [cur, rhead.clone(), rargs.clone()]);
    let head = expression(&mut r.s, &r.g, rhead);
    r.eq(head.kind, c(FVAR));
    // `hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi)`.
    x.occ_none(r, rargs, hi.clone());
    // `hm₂`, `hrest` at `from + 1`.
    r.le(m2.clone(), n);
    r.lt(h2.clone(), h);
    r.need_fact(np_walk_ctors(
        &k,
        h2,
        m2,
        act,
        p_k,
        p_h,
        p_b,
        hi,
        us,
        ds,
        names,
        holes,
        cs,
        from + c(1),
    ));
    let fact = ctors_fact(r, p, f);
    r.give_fact(fact);
}

/// `WalkAt.teleNil` (`NestedPublicPositiveWalk.lean:150–152`).
fn walk_tele_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, n, act, p_k, p_h, p_b] = wp(r);
    let [base, n_f, j, cur, ks, nds] = ["base", "n_f", "j", "cur", "ks", "nds"].map(|f| r.n(f));
    r.eq(n_f, c(0));
    for a in [&ks, &nds] {
        let [snoc, ..] = r.ea(a.clone());
        r.eq(snoc, c(0));
    }
    r.give_fact(np_walk_tele(
        &k,
        h,
        n,
        act,
        p_k,
        p_h,
        p_b,
        base,
        c(0),
        j,
        cur.clone(),
        ks,
        nds,
        cur,
    ));
}

/// `WalkAt.teleCons` (`NestedPublicPositiveWalk.lean:153–162`).
fn walk_tele_cons(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, n, act, p_k, p_h, p_b] = wp(r);
    let [base, n_rest, j, cur, a, b, code, nd, h1, m1, fv, b2] = [
        "base", "n_rest", "j", "cur", "a", "b", "code", "nd", "h1", "m1", "fv", "b_prime",
    ]
    .map(|f| r.n(f));
    let [h3, m3, ks_rest, nds_rest, res, kc, nil, sk, sn, ks, nds] = [
        "h3", "m3", "ks_rest", "nds_rest", "res", "kc", "nil", "sk", "sn", "ks", "nds",
    ]
    .map(|f| r.n(f));
    r.ex(cur.clone(), PI, &[a.clone(), b.clone()]);
    // `hm₁`, `ha : WalkAt m₁ (.field act prog (base + j) 0 a k nd)`.
    r.le(m1.clone(), n.clone());
    r.lt(h1.clone(), h.clone());
    r.need_fact(np_walk_field(
        &k,
        h1,
        m1,
        act.clone(),
        p_k.clone(),
        p_h.clone(),
        p_b.clone(),
        base.clone() + j.clone(),
        c(0),
        a.clone(),
        code.clone(),
        nd.clone(),
    ));
    // `hm₃`, `hb : WalkAt m₃ (.tele … nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds
    // res)`.
    r.ex(fv.clone(), FVAR, &[base.clone() + j.clone(), a]);
    r.need_fact(np_inst1(b, fv, c(0), b2.clone()));
    r.le(m3.clone(), n.clone());
    r.lt(h3.clone(), h.clone());
    r.need_fact(np_walk_tele(
        &k,
        h3,
        m3,
        act.clone(),
        p_k.clone(),
        p_h.clone(),
        p_b.clone(),
        base.clone(),
        n_rest.clone(),
        j.clone() + c(1),
        b2,
        ks_rest.clone(),
        nds_rest.clone(),
        res.clone(),
    ));
    // `k :: ks` (the kind as `bvar code`) and `nd :: nds`.
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.ex(kc.clone(), BVAR, &[code]);
    r.array(false, sk.clone(), nil.clone(), kc);
    r.array(false, sn.clone(), nil, nd);
    r.need(Bus::Concat, [sk, ks_rest, ks.clone()]);
    r.need(Bus::Concat, [sn, nds_rest, nds.clone()]);
    r.give_fact(np_walk_tele(
        &k,
        h,
        n,
        act,
        p_k,
        p_h,
        p_b,
        base,
        n_rest + c(1),
        j,
        cur,
        ks,
        nds,
        res,
    ));
}

/// `key ∉ act.drop j` (`NestedPublicPositiveWalk.lean:99`, `hact`), entry by entry from the
/// front: every entry is structurally different from the key (`NpNeq`).
fn notin(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [act, kt, j] = ["act", "key", "j"].map(|f| r.n(f));
    if rule == "np-walk-notin-nil" {
        // `act.drop j = []`.
        let [_, _, _, len, ..] = r.ea(act.clone());
        r.eq(j.clone(), len);
    } else {
        // `act.drop j = x :: act.drop (j + 1)` with `key ≠ x`.
        let x = r.n("x");
        r.need(Bus::Get, [act.clone(), j.clone(), x.clone()]);
        r.need_fact(np_neq(kt.clone(), x));
        r.need_fact(np_not_in(&k, act.clone(), kt.clone(), j.clone() + c(1)));
    }
    r.give_fact(np_not_in(&k, act, kt, j));
}

/// `ProgScoped ctx prog` (con-leche `Verify/Inductives/PosDeriv.lean:166–168`) over the entries
/// `j…` of `prog.reverse`, read as their key terms `pK`: every parameter of the key (the key
/// term's arguments) is `WScoped d`.
fn progscoped(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [p_k, d, j] = ["p_k", "d", "j"].map(|f| r.n(f));
    if rule == "np-walk-progscoped-nil" {
        let [_, _, _, len, ..] = r.ea(p_k.clone());
        r.eq(j.clone(), len);
    } else {
        let [kt, head, args] = ["kt", "head", "args"].map(|f| r.n(f));
        r.need(Bus::Get, [p_k.clone(), j.clone(), kt.clone()]);
        r.need(Bus::Spine, [kt, head, args.clone()]);
        r.need_fact(np_wsc_a(args, d.clone(), c(0)));
        r.need_fact(np_prog_scoped(&k, p_k.clone(), d.clone(), j.clone() + c(1)));
    }
    r.give_fact(np_prog_scoped(&k, p_k, d, j));
}

/// The group fields `(hiP, us, ds, gN, gT, j)` of `NpGrpCheck` and `NpGrpNews`.
fn grp_fields(r: &Rule<'_>) -> [E; 6] {
    ["hi_p", "us", "ds", "g_n", "g_t", "j"].map(|f| r.n(f))
}

/// Member `j` of the group: `(gj, cj, tj)` with `gN[j] = const cj _` and `gT[j] = tj`.
fn grp_member(r: &mut Rule<'_>, g_n: E, g_t: E, j: E) -> (E, E) {
    let [gj, cj, tj] = ["gj", "cj", "tj"].map(|f| r.n(f));
    r.need(Bus::Get, [g_n, j.clone(), gj.clone()]);
    r.ex(gj, CONST, std::slice::from_ref(&cj));
    r.need(Bus::Get, [g_t, j, tj.clone()]);
    (cj, tj)
}

/// `WalkAt.frame`'s `hnd`, `hinst`, `hblk` and `hkty` (`NestedPublicPositiveWalk.lean:113–119`) for
/// the members `j…` of the group: `(grp.map (·.1)).Nodup` by `Nodup`'s cons equation (`gN[j] ∉
/// gN.drop (j+1)`), `InstLit ctx hiP ⟨p.1, us, ds⟩ nI p.2`, for a tail member `(nestBlockOf ctx
/// head).contains p.1 = true`, and `KeyAt … hiP p.1 us ds`.
fn grpcheck(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [hi_p, us, ds, g_n, g_t, j] = grp_fields(r);
    if rule == "np-walk-grpcheck-nil" {
        let [_, _, _, len, ..] = r.ea(g_n.clone());
        r.eq(j.clone(), len);
    } else {
        let (cj, tj) = grp_member(r, g_n.clone(), g_t.clone(), j.clone());
        // `hnd`: `(grp.map (·.1)).Nodup`, at `gN[j] :: gN.drop (j+1)`: `gN[j] ∉ gN.drop (j+1)`.
        let tl = r.n("tl");
        r.need_fact(np_drop_l(g_n.clone(), j.clone() + c(1), tl.clone()));
        r.need(Bus::IndMember, [cj.clone(), tl, c(0)]);
        if rule == "np-walk-grpcheck-step-head" {
            r.eq(j.clone(), c(0));
        } else {
            // `hblk : ∀ p ∈ grp.tail, (nestBlockOf ctx (grp.headD default).1).contains p.1`, where
            // `nestBlockOf ctx C` is `caps.all` of `ctx.find? C = some (.indInfo _ caps)`
            // (`Positivity.lean:755–758`).
            r.lt(c(0), j.clone());
            let [g0, hc] = ["g0", "hc"].map(|f| r.n(f));
            r.need(Bus::Get, [g_n.clone(), c(0), g0.clone()]);
            r.ex(g0, CONST, std::slice::from_ref(&hc));
            let [v_arity, v_ty, v_nparams, v_n_idx, all, v_ctors] =
                ["v_arity", "v_ty", "v_nparams", "v_n_idx", "all", "v_ctors"].map(|f| r.n(f));
            r.need_fact(np_view_ind(
                &k,
                c(SOURCE),
                hc,
                v_arity,
                v_ty,
                v_nparams,
                v_n_idx,
                all.clone(),
                v_ctors,
            ));
            r.need(Bus::IndMember, [cj.clone(), all, c(1)]);
        }
        let n_i = r.n("n_i");
        r.need_fact(np_inst_lit(
            &k,
            hi_p.clone(),
            cj.clone(),
            us.clone(),
            ds.clone(),
            n_i,
            tj,
        ));
        r.need_fact(np_key_at(&k, hi_p.clone(), cj, us.clone(), ds.clone()));
        r.need_fact(np_grp_check(
            &k,
            hi_p.clone(),
            us.clone(),
            ds.clone(),
            g_n.clone(),
            g_t.clone(),
            j.clone() + c(1),
        ));
    }
    r.give_fact(np_grp_check(&k, hi_p, us, ds, g_n, g_t, j));
}

/// `grpKeys us ds grp` (con-leche `Complete/PosDerivComplete.lean:53`) and `grpNews us ds hi
/// grp` (`Verify/Inductives/PosDeriv.lean:78–80`) over `grp.drop j`, both `grp.map`, by
/// `List.map`'s equations: the key terms `c.{us} ds` and the bases `bvar hi`. `holes`
/// (`grpHoles`, a `mapIdx`, `NpMap` op 12) is carried unchanged.
fn grpnews(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [hi_p, us, ds, g_n, g_t, j] = grp_fields(r);
    let [keys, holes, bases] = ["keys", "holes", "bases"].map(|f| r.n(f));
    if rule == "np-walk-grpnews-nil" {
        // `[].map f = []`.
        let [_, _, _, len, ..] = r.ea(g_n.clone());
        r.eq(j.clone(), len);
        for a in [&keys, &bases] {
            let [snoc, ..] = r.ea(a.clone());
            r.eq(snoc, c(0));
        }
    } else {
        // `(p :: grp).map f = f p :: grp.map f`.
        let [gj, cj, cu, kt, base, nil, sk, sb, keys2, bases2] = [
            "gj",
            "cj",
            "cu",
            "kt",
            "base",
            "nil",
            "sk",
            "sb",
            "keys_prime",
            "bases_prime",
        ]
        .map(|f| r.n(f));
        r.need(Bus::Get, [g_n.clone(), j.clone(), gj.clone()]);
        r.ex(gj, CONST, std::slice::from_ref(&cj));
        r.ex(cu.clone(), CONST, &[cj, us.clone()]);
        r.need(Bus::Apps, [cu, ds.clone(), kt.clone()]);
        r.ex(base.clone(), BVAR, std::slice::from_ref(&hi_p));
        let [snoc, ..] = r.ea(nil.clone());
        r.eq(snoc, c(0));
        r.array(false, sk.clone(), nil.clone(), kt);
        r.need(Bus::Concat, [sk, keys2.clone(), keys.clone()]);
        r.array(false, sb.clone(), nil, base);
        r.need(Bus::Concat, [sb, bases2.clone(), bases.clone()]);
        r.need_fact(np_grp_news(
            &k,
            hi_p.clone(),
            us.clone(),
            ds.clone(),
            g_n.clone(),
            g_t.clone(),
            j.clone() + c(1),
            keys2,
            holes.clone(),
            bases2,
        ));
    }
    r.give_fact(np_grp_news(
        &k, hi_p, us, ds, g_n, g_t, j, keys, holes, bases,
    ));
}

/// `WalkAt.ctorsCons`'s `hu4` (`NestedPublicPositiveWalk.lean:143–144`) for the fields `i…`:
/// `ks.getD i .ordinary != .ordinary && structUsedLater (closeTelescope nds hi cur) 0 i` is
/// false, one rule per case of `&&` and of `structUsedLater` (con-leche
/// `Kernel/CoreDefs.lean:897–900`).
fn u4(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [hi, ks, nds, cur, i] = ["hi", "ks", "nds", "cur", "i"].map(|f| r.n(f));
    if rule == "np-walk-u4-nil" {
        // `List.range nF` is exhausted (`ks` has the `nF` kinds of the telescope).
        let [_, _, _, len, ..] = r.ea(ks.clone());
        r.eq(i.clone(), len);
        return r.give_fact(np_u4(&k, hi, ks, nds, cur, i));
    }
    let kc = r.n("kc");
    r.need(Bus::Get, [ks.clone(), i.clone(), kc.clone()]);
    if rule == "np-walk-u4-ord" {
        // `ks.getD i .ordinary != .ordinary` is false.
        r.ex(kc, BVAR, &[c(0)]);
    } else {
        let [code, ct] = ["code", "ct"].map(|f| r.n(f));
        r.ex(kc, BVAR, std::slice::from_ref(&code));
        let ordinary = r.s.is_zero(&r.g, code);
        r.eq(ordinary, c(0));
        r.need_fact(np_close_t(
            nds.clone(),
            c(0),
            hi.clone(),
            cur.clone(),
            ct.clone(),
        ));
        if rule == "np-walk-u4-rec" {
            // `| some (_, rest) => rest.hasLooseBVarB 0` is false.
            let [sds, sbody] = ["sds", "sbody"].map(|f| r.n(f));
            r.need_fact(np_strip(ct, i.clone() + c(1), sds, sbody.clone()));
            r.need_fact(np_bocc(sbody, c(0), c(0)));
        } else {
            // `| none => false`: fewer than `i + 1` leading `Π`.
            let [pn, pds, pres] = ["pn", "pds", "pres"].map(|f| r.n(f));
            r.need_fact(np_pi_all(ct, pn.clone(), pds, pres));
            r.lt(pn, i.clone() + c(1));
        }
    }
    r.need_fact(np_u4(
        &k,
        hi.clone(),
        ks.clone(),
        nds.clone(),
        cur.clone(),
        i.clone() + c(1),
    ));
    r.give_fact(np_u4(&k, hi, ks, nds, cur, i));
}

/// `ctx.find? name = some (.indInfo _ _)` in the source view, the record's fields named as in
/// `container`.
fn source_ind(r: &mut Rule<'_>, name: E) {
    let k = key(r);
    let [arity, ty, nparams, n_idx, all, ctors] =
        ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(|f| r.n(f));
    r.need_fact(np_view_ind(
        &k,
        c(SOURCE),
        name,
        arity,
        ty,
        nparams,
        n_idx,
        all,
        ctors,
    ));
}

/// `literalSite ctx (fuel + 1) depth e = true` (`NestedPublicSites.lean:19–37`), one rule per
/// case that returns `true`. Every case but `none` is in the `else` branch, so it reads
/// `e.nestOcc … = true`.
fn site(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let x = ctx(r);
    let [fuel, depth, e] = ["fuel", "depth", "e"].map(|f| r.n(f));
    r.le(c(1), fuel.clone());
    if rule == "np-walk-site-none" {
        // `if !e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) then true`.
        x.occ(r, e.clone(), x.hi0.clone(), c(0));
        return r.give_fact(np_site(&k, fuel, depth, e));
    }
    x.occ(r, e.clone(), x.hi0.clone(), c(1));
    match rule {
        // `| .forallE domain body => !domain.nestOcc … && literalSite ctx fuel (depth + 1)
        // (body.instantiate1 (.fvar depth domain))`.
        "np-walk-site-pi" => {
            let [dom, body, fv, b2] = ["dom", "body", "fv", "b_prime"].map(|f| r.n(f));
            r.ex(e.clone(), PI, &[dom.clone(), body.clone()]);
            x.occ(r, dom.clone(), x.hi0.clone(), c(0));
            r.ex(fv.clone(), FVAR, &[depth.clone(), dom]);
            r.need_fact(np_inst1(body, fv, c(0), b2.clone()));
            r.need_fact(np_site(&k, fuel.clone() - c(1), depth.clone() + c(1), b2));
        }
        // `| .letE _ value (.bvar 0) => match value.getAppFn with | .const name _ => match
        // ctx.find? name with | some (.indInfo _ _) => true`.
        "np-walk-site-let" => {
            let [lty, v, bz, hd, xargs, cn, clv] =
                ["lty", "v", "bz", "hd", "xargs", "cn", "clv"].map(|f| r.n(f));
            r.ex(e.clone(), LET, &[lty, v.clone(), bz.clone()]);
            r.ex(bz, BVAR, &[c(0)]);
            r.need(Bus::Spine, [v, hd.clone(), xargs]);
            r.ex(hd, CONST, &[cn.clone(), clv]);
            source_ind(r, cn);
        }
        // `| _ => match e.getAppFn with | .fvar _ _ => true` and `| .const name _ => match
        // ctx.find? name with | some (.indInfo _ _) => true`.
        "np-walk-site-fvar" => {
            site_wildcard(r, e.clone());
            let [hd, xargs, hi, hty] = ["hd", "xargs", "hi", "hty"].map(|f| r.n(f));
            r.need(Bus::Spine, [e.clone(), hd.clone(), xargs]);
            r.ex(hd, FVAR, &[hi, hty]);
        }
        _ => {
            site_wildcard(r, e.clone());
            let [hd, xargs, cn, clv] = ["hd", "xargs", "cn", "clv"].map(|f| r.n(f));
            r.need(Bus::Spine, [e.clone(), hd.clone(), xargs]);
            r.ex(hd, CONST, &[cn.clone(), clv]);
            source_ind(r, cn);
        }
    }
    r.give_fact(np_site(&k, fuel, depth, e));
}

/// The `_` arm of `literalSite` (`NestedPublicSites.lean:32–37`): `e` is no `.forallE` and no
/// `.letE _ _ (.bvar 0)` (`bz` is the body when `e` is a `let`).
fn site_wildcard(r: &mut Rule<'_>, e: E) {
    let bz = r.n("bz");
    let node = expression(&mut r.s, &r.g, e);
    let is_pi = r.s.is_zero(&r.g, node.kind.clone() - c(PI));
    r.eq(is_pi, c(0));
    let is_let = r.s.is_zero(&r.g, node.kind - c(LET));
    let by_let = r.s.and(r.g.clone(), is_let);
    r.s.eq(by_let.clone(), node.fields[2].clone(), bz.clone());
    let body = expression(&mut r.s, &by_let, bz);
    let is_bvar = r.s.is_zero(&by_let, body.kind - c(BVAR));
    let at_zero = r.s.is_zero(&by_let, body.fields[0].clone());
    let zero = r.s.and(is_bvar, at_zero);
    r.s.eq(by_let, zero, c(0));
}

/// `RootSites`' `∀ i field, fields[i]? = some field → literalSite ctx fuel (ctx.hiAt 0 + i)
/// field.fvarTypeD = true` (`NestedPublicSites.lean:48–49`) for the fields `i…` of `fvs`, at
/// the constructor's one `fuel`.
fn sites(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [fvs, fuel, i] = ["fvs", "fuel", "i"].map(|f| r.n(f));
    if rule == "np-walk-sites-nil" {
        let [_, _, _, len, ..] = r.ea(fvs.clone());
        r.eq(i.clone(), len);
    } else {
        let x = ctx(r);
        let [fv, fty] = ["fv", "fty"].map(|f| r.n(f));
        let depth = x.hi0 + i.clone();
        // `fields[i]? = some field`, `field.fvarTypeD` by its `fvar _ ty` arm (con-leche
        // `Kernel/ExprOps.lean:914–916`). Its `e => e` arm has no rule: a helper case that cannot
        // arise, every field being an entry of `openPisAtFvars`' fvars
        // (`docs/nested-public/contract.md` §0, "Rule granularity").
        r.need(Bus::Get, [fvs.clone(), i.clone(), fv.clone()]);
        let [_, ty, _] = r.ex(fv, FVAR, &[]).fields;
        r.eq(ty, fty.clone());
        r.need_fact(np_site(&k, fuel.clone(), depth, fty));
        r.need_fact(np_sites(&k, fvs.clone(), fuel.clone(), i.clone() + c(1)));
    }
    r.give_fact(np_sites(&k, fvs, fuel, i));
}

/// `ctx.find? c = some (.indInfo cv caps)` in the source view, `us.length =
/// cv.levelParams.length` and `formerDefHeaded cv = false` (the type's `Π` residue is a sort,
/// con-leche `Kernel/CoreDefs.lean:70–77`). Returns the stored type.
fn family_at(r: &mut Rule<'_>, cc: E, us: E) -> E {
    let ty = r.n("ty");
    source_ind(r, cc);
    let [_, _, _, len, _] = r.la(us);
    r.eq(len, r.n("arity"));
    // `formerDefHeaded cv = (formerResSort cv.type).isNone`, `formerResSort ty = match
    // ty.piResult with | .sort s => some s | _ => none` (con-leche `Kernel/CoreDefs.lean:69–77`):
    // `ty.piResult` (`Kernel/ExprOps.lean:889–891`) is `NpPiAll`'s residue, `piBinders` having
    // the same arms (`docs/nested-public/contract.md` §1.10).
    let [fpn, fpds, fres, fs] = ["fpn", "fpds", "fres", "fs"].map(|f| r.n(f));
    r.need_fact(np_pi_all(ty.clone(), fpn, fpds, fres.clone()));
    r.ex(fres, SORT, &[fs]);
    ty
}

/// `InstLit ctx hi key nI cty` (`NestedPublicWalk.lean:35–43`, con-leche's `nestInstType`).
fn instlit(r: &mut Rule<'_>) {
    let k = key(r);
    // The header gives `ctx.sort`.
    ctx(r);
    let [hi, cc, us, ds, n_i, cty] = ["hi", "c", "us", "ds", "n_i", "cty"].map(|f| r.n(f));
    let ty = family_at(r, cc.clone(), us.clone());
    // `(cvC.type.stripPis key.ds.length).isSome`.
    let [sds, sbody, ti, bs, cres, s] = ["sds", "sbody", "ti", "bs", "cres", "s"].map(|f| r.n(f));
    let [_, _, _, n_ds, ..] = r.ea(ds.clone());
    r.need_fact(np_strip(ty.clone(), n_ds, sds, sbody));
    // `instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some
    // cty`.
    r.need_fact(np_linst(ty, us.clone(), ti.clone()));
    r.need_fact(np_inst_pis(ds.clone(), ti, cty.clone()));
    // `cty.piBinders.2 = .sort s`, `nI = cty.piBinders.1.length`.
    r.need_fact(np_pi_all(
        cty.clone(),
        n_i.clone(),
        bs.clone(),
        cres.clone(),
    ));
    r.ex(cres, SORT, std::slice::from_ref(&s));
    // `(cty.piBinders.1.any fun b => b.nestOcc ctx.names ctx.nP hi) = false`.
    r.need_fact(np_inst_bind(&k, hi.clone(), bs, c(0)));
    // `Level.isEquiv s ctx.sort = some true`.
    let sort = r.n("hsort");
    r.need_fact(cl_eq(s, sort, c(2)));
    r.give_fact(np_inst_lit(&k, hi, cc, us, ds, n_i, cty));
}

/// No binder `i…` of `bs` has a nested occurrence (`InstLit`'s `piBinders.1.any … = false`).
fn instbind(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [hi, bs, i] = ["hi", "bs", "i"].map(|f| r.n(f));
    if rule == "np-walk-instbind-nil" {
        let [_, _, _, len, ..] = r.ea(bs.clone());
        r.eq(i.clone(), len);
    } else {
        let x = ctx(r);
        let b = r.n("x");
        r.need(Bus::Get, [bs.clone(), i.clone(), b.clone()]);
        x.occ(r, b, hi.clone(), c(0));
        r.need_fact(np_inst_bind(&k, hi.clone(), bs.clone(), i.clone() + c(1)));
    }
    r.give_fact(np_inst_bind(&k, hi, bs, i));
}

/// `KeyAt source stage ps view ctx d c us ds` (`NestedPublicPositiveWalk.lean:33–38`) at the
/// former bundle (`SpineAt` at stage 1).
fn keyat(r: &mut Rule<'_>) {
    let k = key(r);
    let [d, cc, us, ds, ti, hs] = ["d", "c", "us", "ds", "ti", "hs"].map(|f| r.n(f));
    let ty = family_at(r, cc.clone(), us.clone());
    // `SpineAt … d (cv.type.instantiateLevelParams cv.levelParams us) ds`.
    r.need_fact(np_linst(ty, us.clone(), ti.clone()));
    r.need_fact(np_spine(&k, c(1), hs, d.clone(), ti, ds.clone(), c(0)));
    r.give_fact(np_key_at(&k, d, cc, us, ds));
}

/// `groupCtors ctx nPc (names.drop i) = some acc` (con-leche
/// `Verify/Inductives/PosDeriv.lean:90–96`), one rule per case that returns `some`.
fn groupctors(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [n_pc, names, i, acc] = ["n_pc", "names", "i", "acc"].map(|f| r.n(f));
    if rule == "np-walk-groupctors-nil" {
        // `| [] => some []`.
        let [_, _, _, len, ..] = r.ea(names.clone());
        r.eq(i.clone(), len);
        let [snoc, ..] = r.ea(acc.clone());
        r.eq(snoc, c(0));
    } else {
        // `| c :: cs => match nestContainer ctx c with | some (nP', L) => if nP' == nPc ||
        // L.isEmpty then (groupCtors ctx nPc cs).map (L ++ ·)`.
        let [x, cc, n_pc_c, l, rest] = ["x", "c", "n_pc_c", "l", "rest"].map(|f| r.n(f));
        r.need(Bus::Get, [names.clone(), i.clone(), x.clone()]);
        r.ex(x, CONST, std::slice::from_ref(&cc));
        r.need_fact(np_container_res(&k, cc, n_pc_c.clone(), l.clone()));
        if rule == "np-walk-groupctors-cons-eq" {
            // `nP' == nPc`: `true || _ = true`.
            r.eq(n_pc_c, n_pc.clone());
        } else {
            // `nP' != nPc`, `L.isEmpty`: `false || b = b`.
            let same = r.s.is_zero(&r.g, n_pc_c - n_pc.clone());
            r.eq(same, c(0));
            let [snoc, ..] = r.ea(l.clone());
            r.eq(snoc, c(0));
        }
        r.need_fact(np_group_ctors(
            &k,
            n_pc.clone(),
            names.clone(),
            i.clone() + c(1),
            rest.clone(),
        ));
        r.need(Bus::Concat, [l, rest, acc.clone()]);
    }
    r.give_fact(np_group_ctors(&k, n_pc, names, i, acc));
}

/// `eraseDups (nestBlockOf ctx C)`, the first half of `nestFrameMates ctx C = (nestBlockOf ctx
/// C).eraseDups.filter (· != C)` (con-leche `Kernel/Inductives/Positivity.lean:765–766`): core
/// `eraseDupsBy (· == ·) as = loop as []` (`Init/Data/List/Basic.lean:2268–2275`, Lean
/// v4.36.0), the loop's state `(all.drop i, acc)` after `i` steps of `| a :: as, bs => match
/// bs.any (a == ·) with | true => loop as bs | false => loop as (a :: bs)`; `C` is carried, not
/// read.
fn mates(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cc, all, acc] = ["container", "all", "acc"].map(|f| r.n(f));
    if rule == "np-walk-mates-start" {
        // `eraseDupsBy r as = loop as []`.
        let [snoc, ..] = r.ea(acc.clone());
        r.eq(snoc, c(0));
        return r.give_fact(np_frame_mates(&k, cc, all, c(0), acc));
    }
    let [i, x, s] = ["i", "x", "s"].map(|f| r.n(f));
    r.need_fact(np_frame_mates(
        &k,
        cc.clone(),
        all.clone(),
        i.clone(),
        acc.clone(),
    ));
    r.need(Bus::Get, [all.clone(), i.clone(), x.clone()]);
    r.ex(x.clone(), CONST, std::slice::from_ref(&s));
    if rule == "np-walk-mates-dup" {
        // `true => loop as bs`.
        r.need(Bus::IndMember, [s, acc.clone(), c(1)]);
        return r.give_fact(np_frame_mates(&k, cc, all, i + c(1), acc));
    }
    // `false => loop as (a :: bs)`.
    let [nil, sx, acc2] = ["nil", "sx", "acc_prime"].map(|f| r.n(f));
    r.need(Bus::IndMember, [s, acc.clone(), c(0)]);
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.array(false, sx.clone(), nil, x);
    r.need(Bus::Concat, [sx, acc, acc2.clone()]);
    r.give_fact(np_frame_mates(&k, cc, all, i + c(1), acc2));
}

/// `(xs.drop j).filter (· != C) = out`, the second half of `nestFrameMates`, by `List.filter`'s
/// equations: `[] => []`, `a :: l => match p a with | true => a :: filter p l | false => filter
/// p l`.
fn filterne(r: &mut Rule<'_>, rule: &str) {
    let [xs, cc, j, out] = ["xs", "container", "j", "out"].map(|f| r.n(f));
    if rule == "np-walk-filterne-nil" {
        let [_, _, _, len, ..] = r.ea(xs.clone());
        r.eq(j.clone(), len);
        let [snoc, ..] = r.ea(out.clone());
        r.eq(snoc, c(0));
        return r.give_fact(np_filter_ne(xs, cc, j, out));
    }
    let [x, s, rest] = ["x", "s", "rest"].map(|f| r.n(f));
    r.need(Bus::Get, [xs.clone(), j.clone(), x.clone()]);
    r.ex(x.clone(), CONST, std::slice::from_ref(&s));
    r.need_fact(np_filter_ne(
        xs.clone(),
        cc.clone(),
        j.clone() + c(1),
        rest.clone(),
    ));
    if rule == "np-walk-filterne-drop" {
        // `a != C = false`.
        r.eq(s, cc.clone());
        r.eq(out.clone(), rest);
    } else {
        // `a != C = true`.
        let same = r.s.is_zero(&r.g, s - cc.clone());
        r.eq(same, c(0));
        let [nil, sx] = ["nil", "sx"].map(|f| r.n(f));
        let [snoc, ..] = r.ea(nil.clone());
        r.eq(snoc, c(0));
        r.array(false, sx.clone(), nil, x);
        r.need(Bus::Concat, [sx, rest, out.clone()]);
    }
    r.give_fact(np_filter_ne(xs, cc, j, out));
}

/// `nestCrest names us ds holes cty = some out` (con-leche
/// `Kernel/Inductives/Positivity.lean:574–590`): `nestCanonCrest` (`instPisWith (nestPhs |ds|)
/// cty`, then `replaceApps (nestCanonSub names us
/// |ds|) 0 |ds|`), then `replaceFVars (nestKeyMap ds holes)`. `nestKeyMap ds holes` is the
/// table `ds ++ holes` (`i < |ds|` ↦ `ds[i]`, else `holes[i - |ds|]`); `NpRepF` reads a `bvar 0`
/// entry as no image, so the parameters have no loose bound variable (`lbr(ds) = 0`) and the
/// table is exact.
fn crest(r: &mut Rule<'_>) {
    let k = key(r);
    let [names, us, ds, holes, cty, out, ph, i1, i2, f] = [
        "names", "us", "ds", "holes", "cty", "out", "ph", "i1", "i2", "f",
    ]
    .map(|x| r.n(x));
    let [_, _, _, n, lbr, _] = r.ea(ds.clone());
    r.eq(lbr, c(0));
    // `nestPhs n = (List.range n).map fun i => .fvar i (.sort .zero)`.
    r.need_fact(np_fvar_seq(ph.clone(), c(0)));
    let [_, _, _, n_ph, ..] = r.ea(ph.clone());
    r.eq(n_ph, n.clone());
    r.need_fact(np_inst_pis(ph, cty.clone(), i1.clone()));
    r.need_fact(np_rep_apps(
        i1,
        names.clone(),
        us.clone(),
        c(0),
        n,
        i2.clone(),
    ));
    r.need(Bus::Concat, [ds.clone(), holes.clone(), f.clone()]);
    r.need_fact(np_rep_f(i2, f, out.clone()));
    r.give_fact(np_crest(&k, names, us, ds, holes, cty, out));
}

/// The table of `nestHoleImg ctx prog` (con-leche `Kernel/Inductives/Positivity.lean:500–509`)
/// below `i`, entry `i'` the image of hole `i'` and `bvar 0` (`NpRepF`'s no image) where there is
/// none: below `ctx.nP` (`none`); a member hole (`[]`'s `then`); frame `m`'s hole `ctx.hiAt 0 +
/// m`, its key's parameters read back through the table below it, which is the shorter stack's
/// (`h :: prog`'s `then`; the `else` recursion is the table's lower entries).
fn img(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [p_k, p_h, p_b, arr] = ["p_k", "p_h", "p_b", "arr"].map(|f| r.n(f));
    if rule == "np-walk-img-nil" {
        let [snoc, ..] = r.ea(arr.clone());
        r.eq(snoc, c(0));
        return r.give_fact(np_img_arr(&k, p_k, p_h, p_b, c(0), arr));
    }
    let x = ctx(r);
    let [i, arr2] = ["i", "arr_prime"].map(|f| r.n(f));
    let image = r.n(if rule == "np-walk-img-none" {
        "z"
    } else {
        "img"
    });
    r.need_fact(np_img_arr(
        &k,
        p_k.clone(),
        p_h.clone(),
        p_b.clone(),
        i.clone(),
        arr.clone(),
    ));
    let len = r.array(false, arr2.clone(), arr, image.clone());
    r.eq(len, i.clone() + c(1));
    match rule {
        "np-walk-img-none" => {
            r.lt(i.clone(), x.n_p.clone());
            r.ex(image, BVAR, &[c(0)]);
        }
        // `if ctx.nP ≤ i ∧ i < ctx.hiAt 0 then some (Expr.mkAppN (.const (ctx.names.getD (i -
        // ctx.nP) .anonymous) (ctx.lps.map .param)) ctx.params)`.
        "np-walk-img-member" => {
            let [nm, slot, cu] = ["nm", "slot", "cu"].map(|f| r.n(f));
            let [params, shlv] = ["hparams", "hshlv"].map(|f| r.n(f));
            r.le(x.n_p.clone(), i.clone());
            r.lt(i.clone(), x.hi0.clone());
            r.need(
                Bus::Get,
                [x.names.clone(), i.clone() - x.n_p.clone(), nm.clone()],
            );
            r.ex(nm, CONST, std::slice::from_ref(&slot));
            r.ex(cu.clone(), CONST, &[slot, shlv]);
            r.need(Bus::Apps, [cu, params, image]);
        }
        // `if i = ctx.hiAt prog.length then some (Expr.mkAppN (.const h.key.cname h.key.lvls)
        // (h.key.ds.map (·.replaceFVars (nestHoleImg ctx prog))))`, `h` the stack's entry
        // `i - ctx.hiAt 0` from the outside.
        _ => {
            let [kt, head, kds, lnil, kds2] =
                ["kt", "head", "kds", "lnil", "kds_prime"].map(|f| r.n(f));
            let [_, _, _, frames, ..] = r.ea(p_k.clone());
            r.le(x.hi0.clone(), i.clone());
            r.lt(i.clone(), x.hi0.clone() + frames);
            r.need(
                Bus::Get,
                [p_k.clone(), i.clone() - x.hi0.clone(), kt.clone()],
            );
            r.need(Bus::Spine, [kt, head.clone(), kds.clone()]);
            let [snoc, ..] = r.la(lnil.clone());
            r.eq(snoc, c(0));
            r.need_fact(np_map(
                c(7),
                c(0),
                c(0),
                c(0),
                r.n("arr"),
                lnil,
                kds,
                kds2.clone(),
            ));
            r.need(Bus::Apps, [head, kds2, image]);
        }
    }
    r.give_fact(np_img_arr(&k, p_k, p_h, p_b, i + c(1), arr2));
}

/// `nestCtorNf ctx prog hi us ds cv nds cur` (con-leche
/// `Kernel/Inductives/Positivity.lean:667–671`): `⟨cv.name, us, ds.map (·.replaceFVars (nestHoleImg
/// ctx prog)), (closeTelescope nds hi cur).replaceFVars (nestHoleImg ctx prog)⟩`, the images read
/// from the table of every hole below `ctx.hiAt prog.length`.
fn ctornf(r: &mut Rule<'_>) {
    let k = key(r);
    let x = ctx(r);
    let [p_k, p_h, p_b, hi, us, ds, cv, nds, cur, rds, rty, arr, ct, lnil] = [
        "p_k", "p_h", "p_b", "hi", "us", "ds", "cv", "nds", "cur", "rds", "rty", "arr", "ct",
        "lnil",
    ]
    .map(|f| r.n(f));
    let top = x.hi_at(r, p_k.clone());
    r.need_fact(np_img_arr(
        &k,
        p_k.clone(),
        p_h.clone(),
        p_b.clone(),
        top,
        arr.clone(),
    ));
    r.need_fact(np_close_t(
        nds.clone(),
        c(0),
        hi.clone(),
        cur.clone(),
        ct.clone(),
    ));
    r.need_fact(np_rep_f(ct, arr.clone(), rty.clone()));
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.need_fact(np_map(
        c(7),
        c(0),
        c(0),
        c(0),
        arr,
        lnil,
        ds.clone(),
        rds.clone(),
    ));
    r.give_fact(np_ctor_nf(
        &k, p_k, p_h, p_b, hi, us, ds, cv, nds, cur, rds, rty,
    ));
}

/// `nestUniformOk ctx cv = true` (con-leche `Kernel/Inductives/Positivity.lean:1010–1014`) for the
/// root constructor `cv` (stored type `typeR` in the representation): the parameters' domains
/// name no member or hole, and `nestRootCanon ctx cv = some crest` (`nestCanonCrest` at
/// `ctx.lps`, `:969–971`) has no member constant left.
fn uniform(r: &mut Rule<'_>) {
    let k = key(r);
    let x = ctx(r);
    let [cv, t, j, nf, cty, cty_r, i1, crest] =
        ["cv", "t", "j", "nf", "cty", "cty_r", "i1", "crest"].map(|f| r.n(f));
    let [phs, shlv] = ["hphs", "hshlv"].map(|f| r.n(f));
    r.need_fact(np_ctor_e(&k, t, j, cv.clone(), nf, cty, cty_r.clone()));
    // `!cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP`.
    r.need_fact(np_pi_doms_occ(
        cty_r.clone(),
        x.names.clone(),
        x.n_p.clone(),
        x.hi0.clone(),
        x.n_p.clone(),
        c(0),
    ));
    // `| some crest => !crest.nestOcc ctx.names 0 0`.
    r.need_fact(np_inst_pis(phs, cty_r, i1.clone()));
    r.need_fact(np_rep_apps(
        i1,
        x.names.clone(),
        shlv,
        c(0),
        x.n_p.clone(),
        crest.clone(),
    ));
    r.need_fact(np_occ(crest, x.names, c(0), c(0), c(0)));
    r.give_fact(np_uniform(&k, cv));
}

/// `FieldsAt … isProp large s nP fvs idxArgs` (`NestedPublicPositiveWalk.lean:166–169`) over
/// `fvs.drop j`: each field's type is a sort `u` (`InferAt (nP + k)`), and `FieldSortOk isProp
/// large s idxArgs fv u` (`NestedPublicWalk.lean:47–50`), one rule per arm that makes it hold.
fn fields(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [b, is_prop, large, s, n_p, fvs, idx, j] =
        ["b", "is_prop", "large", "s", "n_p", "fvs", "idx", "j"].map(|f| r.n(f));
    let fact = |j: E| {
        np_fields(
            &k,
            b.clone(),
            is_prop.clone(),
            large.clone(),
            s.clone(),
            n_p.clone(),
            fvs.clone(),
            idx.clone(),
            j,
        )
    };
    if rule == "np-walk-fields-nil" {
        let [_, _, _, len, ..] = r.ea(fvs.clone());
        r.eq(j.clone(), len);
        return r.give_fact(fact(j));
    }
    // `fvs[k]? = some fv → ∃ u, InferAt … (nP + k) fv.fvarTypeD (.sort u)`.
    let [fv, fidx, fty, hf, u, su] = ["fv", "fidx", "fty", "hf", "u", "su"].map(|f| r.n(f));
    r.need(Bus::Get, [fvs.clone(), j.clone(), fv.clone()]);
    r.ex(fv.clone(), FVAR, &[fidx, fty.clone()]);
    r.ex(su.clone(), SORT, std::slice::from_ref(&u));
    r.need_fact(np_infer(
        &k,
        b.clone(),
        hf,
        n_p.clone() + j.clone(),
        fty,
        su,
    ));
    match rule {
        // `isProp = false → Level.leq u s = some true`.
        "np-walk-fields-step-type" => {
            r.eq(is_prop.clone(), c(0));
            r.need_fact(cl_leq_top(u, s.clone(), c(2)));
        }
        // `isProp = true → large = true → …` with `large = false`.
        "np-walk-fields-step-small" => {
            r.eq(is_prop.clone(), c(1));
            r.eq(large.clone(), c(0));
        }
        // `(Level.isEquiv u .zero == some true || idxArgs.contains fv) = true`: the first arm.
        "np-walk-fields-step-zero" => {
            r.eq(is_prop.clone(), c(1));
            r.eq(large.clone(), c(1));
            let z = r.n("z");
            r.lev(z.clone(), ZERO, &[]);
            r.need_fact(cl_eq(u, z, c(2)));
        }
        // The second arm: the first is false, `idxArgs.contains fv`.
        _ => {
            r.eq(is_prop.clone(), c(1));
            r.eq(large.clone(), c(1));
            let [z, eq] = ["z", "eq"].map(|f| r.n(f));
            r.lev(z.clone(), ZERO, &[]);
            r.need_fact(cl_eq(u, z, eq.clone()));
            let some_true = r.s.is_zero(&r.g, eq - c(2));
            r.eq(some_true, c(0));
            r.need(Bus::Contains, [idx.clone(), fv, c(1)]);
        }
    }
    r.need_fact(fact(j.clone() + c(1)));
    r.give_fact(fact(j));
}

/// `nestHoles ctx = some holes` (con-leche `Kernel/Inductives/Positivity.lean:959–963`) for the
/// members `< t`: member `mm`'s hole is `.fvar (ctx.nP + mm) (instPisWith ctx.params cv.type)`
/// with `cv = ctx.formers[mm]` (its stored type `typeR`), the header's `holes[mm]`.
fn holes(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-walk-holes-nil" {
        return r.give_fact(np_holes(&k, c(0)));
    }
    let x = ctx(r);
    let [t, slot, n_idx, n_ctors, ty, ty_r, ht, hv] =
        ["t", "slot", "n_idx", "n_ctors", "ty", "ty_r", "ht", "hv"].map(|f| r.n(f));
    let [params, holes] = ["hparams", "hholes"].map(|f| r.n(f));
    r.need_fact(np_holes(&k, t.clone()));
    r.need_fact(np_mem(
        &k,
        t.clone(),
        slot,
        n_idx,
        n_ctors,
        ty,
        ty_r.clone(),
    ));
    r.need_fact(np_inst_pis(params, ty_r, ht.clone()));
    r.need(Bus::Get, [holes, t.clone(), hv.clone()]);
    r.ex(hv, FVAR, &[x.n_p + t.clone(), ht]);
    r.give_fact(np_holes(&k, t + c(1)));
}

/// `ys = xs.map fun x => (x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0
/// ctx.nP).replaceFVars (nestKeyMap ctx.params holes)`, `nestSeedOf`'s map (con-leche
/// `Kernel/Inductives/Positivity.lean:1088–1093`), by `List.map`'s equations.
fn seedmap(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [holes, xs, ys] = ["holes", "xs", "ys"].map(|f| r.n(f));
    if rule == "np-walk-seedmap-nil" {
        // `[].map f = []`.
        for a in [&xs, &ys] {
            let [snoc, ..] = r.ea(a.clone());
            r.eq(snoc, c(0));
        }
    } else {
        // `(x :: xs').map f = f x :: xs'.map f`.
        let x = ctx(r);
        let [params, shlv] = ["hparams", "hshlv"].map(|f| r.n(f));
        let [nil, a, sa, rest, b, sb, rest2, z, km] = [
            "nil", "x", "sx", "xs_prime", "y", "sy", "ys_prime", "z", "km",
        ]
        .map(|f| r.n(f));
        let [snoc, ..] = r.ea(nil.clone());
        r.eq(snoc, c(0));
        r.array(false, sa.clone(), nil.clone(), a.clone());
        r.need(Bus::Concat, [sa, rest.clone(), xs.clone()]);
        r.array(false, sb.clone(), nil, b.clone());
        r.need(Bus::Concat, [sb, rest2.clone(), ys.clone()]);
        r.need_fact(np_rep_apps(
            a,
            x.names.clone(),
            shlv,
            c(0),
            x.n_p.clone(),
            z.clone(),
        ));
        // `nestKeyMap params holes i = if i < params.length then params[i]? else holes[i -
        // params.length]?`, the table `params ++ holes`; `NpRepF` reads a `bvar 0` entry as `none`,
        // so the table has none (`lbr = 0`). The Lean premises imply it
        // (`docs/nested-public/contract.md` §1.10): `RootCertAt.holesRead` (`nestHoles ctx = some
        // holes`, con-leche `Kernel/Inductives/Positivity.lean:959–963`) makes every hole `fvar (nP
        // + mm) _`, and `params` are the root's opened fvars (`RootCertAt.head`).
        r.need(Bus::Concat, [params, holes.clone(), km.clone()]);
        let [_, _, _, _, lbr, _] = r.ea(km.clone());
        r.eq(lbr, c(0));
        r.need_fact(np_rep_f(z, km, b));
        r.need_fact(np_seed_map(&k, holes.clone(), rest, rest2));
    }
    r.give_fact(np_seed_map(&k, holes, xs, ys));
}

/// `SeedCertAt ctx s` (`NestedPublicPositiveWalk.lean:205–211`) for the seed `s` of class `c`,
/// `classSeeds`' `some` arm (con-leche `Kernel/Inductives/GenRec.lean:498–501`: `M.member =
/// none`, `s = nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc`).
fn seed(r: &mut Rule<'_>) {
    let k = key(r);
    let x = ctx(r);
    let [cc, ind, lvls, ds, n_pc, n_idx, n_ctors, former_ty] = [
        "c",
        "ind",
        "lvls",
        "ds",
        "n_pc",
        "n_idx",
        "n_ctors",
        "former_ty",
    ]
    .map(|f| r.n(f));
    let [holes, ds2, n_i, cty, h, n, nil, g_n, g_t, g0, acc] = [
        "hholes", "ds_prime", "n_i", "cty", "h", "n", "nil", "g_n", "g_t", "g0", "acc",
    ]
    .map(|f| r.n(f));
    r.need_fact(np_cls(
        &k,
        cc.clone(),
        ind.clone(),
        lvls.clone(),
        ds.clone(),
        n_pc.clone(),
        n_idx,
        c(0),
        n_ctors,
        former_ty,
    ));
    r.need_fact(np_seed_map(&k, holes, ds, ds2.clone()));
    // `InstLit ctx (ctx.hiAt 0) s.1 nI cty`, `s.1.ds.length = s.2`.
    r.need_fact(np_inst_lit(
        &k,
        x.hi0,
        ind.clone(),
        lvls.clone(),
        ds2.clone(),
        n_i,
        cty,
    ));
    let [_, _, _, len, ..] = r.ea(ds2.clone());
    r.eq(len.clone(), n_pc);
    // `WalkAt n (.frame [] [] s.1.lvls s.1.ds grp)`.
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.need_fact(np_walk_frame(
        &k,
        h,
        n.clone(),
        nil.clone(),
        nil.clone(),
        nil.clone(),
        nil,
        lvls,
        ds2.clone(),
        g_n.clone(),
        g_t,
    ));
    // `(grp.headD default).1 = s.1.cname`.
    r.need(Bus::Get, [g_n, c(0), g0.clone()]);
    r.ex(g0, CONST, std::slice::from_ref(&ind));
    // `n ≤ s.1.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack`.
    r.need_fact(np_seed_fuel(&k, ds2, len, acc.clone()));
    r.le(n, acc);
    r.give_fact(np_seed_ok(&k, cc));
}

/// `ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack` (`NestedPublicPositiveWalk.lean:211`,
/// con-leche `whnfWalkFuel d = d.depth + fuelSlack`, `fuelSlack = 1024`), the state after the
/// first `j` parameters.
fn seedfuel(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let ds = r.n("ds");
    if rule == "np-walk-seedfuel-nil" {
        return r.give_fact(np_seed_fuel(&k, ds, c(0), c(1024)));
    }
    let [j, acc, d, dep, acc2] = ["j", "acc", "d", "dep", "acc_prime"].map(|f| r.n(f));
    r.need_fact(np_seed_fuel(&k, ds.clone(), j.clone(), acc.clone()));
    r.need(Bus::Get, [ds.clone(), j.clone(), d.clone()]);
    r.need_fact(np_depth(d, dep.clone()));
    r.s.max(&r.g, acc, dep + c(1024), acc2.clone());
    r.give_fact(np_seed_fuel(&k, ds, j + c(1), acc2));
}

/// `AbsCtorAt ctx c nf` (`NestedPublicPositiveWalk.lean:171–176`): `nf.allLevelParamsDefined
/// ctx.lps` (the positional range `[L, nu + L)`), `openPisAtFvars c.2 nf (ctx.hiAt 0) = some (xs,
/// rest)` and `FieldsAt … (isEquiv ctx.sort .zero == some true) false ctx.sort (ctx.hiAt 0) xs []`
/// at the former bundle (`NpHdr.isProp` is that Bool).
fn absctor(r: &mut Rule<'_>) {
    let k = key(r);
    let x = ctx(r);
    let [cv, n_f, nf, xs, rest, idx] = ["cv", "n_f", "nf", "xs", "rest", "idx"].map(|f| r.n(f));
    let [nu, large, sort, is_prop] = ["hnu", "hlarge", "hsort", "hisprop"].map(|f| r.n(f));
    r.need_fact(np_lp_in(nf.clone(), large.clone(), nu + large));
    r.need_fact(np_open(
        nf.clone(),
        n_f.clone(),
        x.hi0.clone(),
        xs.clone(),
        rest,
    ));
    let [snoc, ..] = r.ea(idx.clone());
    r.eq(snoc, c(0));
    r.need_fact(np_fields(
        &k,
        c(1),
        is_prop,
        c(0),
        sort,
        x.hi0,
        xs,
        idx,
        c(0),
    ));
    r.give_fact(np_abs_ctor(&k, cv, n_f, nf));
}

/// `RootTeleAt … ctx holes ctor` (`NestedPublicPositiveWalk.lean:178–185`) for the root
/// constructor `(t, j)`: its crest at `ctx.lps`, `ctx.params` and the header's holes, its
/// telescope walked from `[]`, `[]` at `ctx.hiAt 0`, and `AbsCtorAt` of the closed result.
fn roottele(r: &mut Rule<'_>) {
    let k = key(r);
    let x = ctx(r);
    let [t, j, slot, nf, cty, cty_r, crest] =
        ["t", "j", "slot", "nf", "cty", "cty_r", "crest"].map(|f| r.n(f));
    let [h, m, nil, ks, nds, cur, closed] =
        ["h", "m", "nil", "ks", "nds", "cur", "closed"].map(|f| r.n(f));
    let [params, holes, shlv] = ["hparams", "hholes", "hshlv"].map(|f| r.n(f));
    r.need_fact(np_ctor_e(
        &k,
        t.clone(),
        j.clone(),
        slot.clone(),
        nf.clone(),
        cty,
        cty_r.clone(),
    ));
    r.need_fact(np_crest(
        &k,
        x.names.clone(),
        shlv,
        params,
        holes,
        cty_r,
        crest.clone(),
    ));
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.need_fact(np_walk_tele(
        &k,
        h,
        m,
        nil.clone(),
        nil.clone(),
        nil.clone(),
        nil,
        x.hi0.clone(),
        nf.clone(),
        c(0),
        crest,
        ks,
        nds.clone(),
        cur.clone(),
    ));
    r.need_fact(np_close_t(nds, c(0), x.hi0, cur, closed.clone()));
    r.need_fact(np_abs_ctor(&k, slot, nf, closed));
    r.give_fact(np_root_tele(&k, t, j));
}

/// Member `t` of the block (`NpMem`); returns `(slot, nCtors, typeR)`.
fn member(r: &mut Rule<'_>, t: E) -> (E, E, E) {
    let k = key(r);
    let [slot, n_idx, n_ctors, ty, ty_r] =
        ["slot", "n_idx", "n_ctors", "ty", "ty_r"].map(|f| r.n(f));
    r.need_fact(np_mem(
        &k,
        t,
        slot.clone(),
        n_idx,
        n_ctors.clone(),
        ty,
        ty_r.clone(),
    ));
    (slot, n_ctors, ty_r)
}

/// The root constructor `(t, j)` and its crest at `ctx.lps`, `ctx.params` and the header's
/// holes (`RootCertAt.walk`, `RootSites`, `NestedPublicPositiveWalk.lean:196–198`,
/// `NestedPublicSites.lean:42–49`); returns `(slot, nF, crest)`.
fn root_crest(r: &mut Rule<'_>, x: &Ctx, t: E, j: E) -> (E, E, E) {
    let k = key(r);
    let [cslot, nf, cty, cty_r, crest] = ["cslot", "nf", "cty", "cty_r", "crest"].map(|f| r.n(f));
    let [params, holes, shlv] = ["hparams", "hholes", "hshlv"].map(|f| r.n(f));
    r.need_fact(np_ctor_e(
        &k,
        t,
        j,
        cslot.clone(),
        nf.clone(),
        cty,
        cty_r.clone(),
    ));
    r.need_fact(np_crest(
        &k,
        x.names.clone(),
        shlv,
        params,
        holes,
        cty_r,
        crest.clone(),
    ));
    (cslot, nf, crest)
}

/// `RootCertAt` (`NestedPublicPositiveWalk.lean:188–202`): the fuel bound of each member's walk
/// (`rootfuel`), the walk (`rootwalk`), every member walked (`rootwalkall`), the per-constructor
/// `uniform`, `fields` and `RootSites` clauses (`rootloop`), and the certificate (`root`).
fn root(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    match rule {
        // `n ≤ whnfWalkFuel crest` for every constructor of member `t`: past the last one.
        "np-walk-rootfuel-nil" => {
            let [t, j, n] = ["t", "j", "n"].map(|f| r.n(f));
            let (_, n_ctors, _) = member(r, t.clone());
            r.eq(j.clone(), n_ctors);
            r.give_fact(np_root_fuel(&k, t, j, n));
        }
        // Constructor `j`, the `some crest` arm of `∀ crest, nestCrest … = some crest → n ≤
        // whnfWalkFuel crest` (`NestedPublicPositiveWalk.lean:196–199`), `whnfWalkFuel crest =
        // crest.depth + fuelSlack`. The `none` arm has no rule (`docs/nested-public/contract.md`
        // §0, "Negative results"): `RootTeleAt` (`:177–185`) requires `nestCrest … = some` for the
        // same arguments.
        "np-walk-rootfuel-step" => {
            let x = ctx(r);
            let [t, j, n, dep] = ["t", "j", "n", "dep"].map(|f| r.n(f));
            let (_, _, crest) = root_crest(r, &x, t.clone(), j.clone());
            r.need_fact(np_depth(crest, dep.clone()));
            r.le(n.clone(), dep + c(1024));
            r.need_fact(np_root_fuel(&k, t.clone(), j.clone() + c(1), n.clone()));
            r.give_fact(np_root_fuel(&k, t, j, n));
        }
        // `∃ n, (fuel bound) ∧ WalkAt n (.ctors [] [] (ctx.hiAt 0) (p.lps.map .param) params
        // p.memberNames holes cs)`, `cs` member `t`'s constructors.
        "np-walk-rootwalk" => {
            let x = ctx(r);
            let [t, cs, n, h, nil] = ["t", "cs", "n", "h", "nil"].map(|f| r.n(f));
            let [params, holes, shlv] = ["hparams", "hholes", "hshlv"].map(|f| r.n(f));
            let (slot, n_ctors, _) = member(r, t.clone());
            r.need_fact(np_ctor_list(slot, n_ctors, cs.clone()));
            r.need_fact(np_root_fuel(&k, t.clone(), c(0), n.clone()));
            let [snoc, ..] = r.ea(nil.clone());
            r.eq(snoc, c(0));
            r.need_fact(np_walk_ctors(
                &k,
                h,
                n,
                nil.clone(),
                nil.clone(),
                nil.clone(),
                nil,
                x.hi0,
                shlv,
                params,
                x.names,
                holes,
                cs,
                c(0),
            ));
            r.give_fact(np_root_walk(&k, t));
        }
        "np-walk-rootwalkall-nil" => r.give_fact(np_root_walk_all(&k, c(0))),
        "np-walk-rootwalkall-step" => {
            let t = r.n("t");
            r.need_fact(np_root_walk_all(&k, t.clone()));
            r.need_fact(np_root_walk(&k, t.clone()));
            r.give_fact(np_root_walk_all(&k, t + c(1)));
        }
        "np-walk-rootloop-nil" => r.give_fact(np_root_loop(&k, c(0), c(0))),
        // Constructor `(t, j)`: `nestUniformOk`, `RootTeleAt`, and `RootSites`' witnesses
        // (`openPisAtFvars ctor.2 crest (ctx.hiAt 0) = some (fields, rest)` and one `fuel`).
        "np-walk-rootloop-step" => {
            let x = ctx(r);
            let [t, j, fvs, rest, fuel] = ["t", "j", "fvs", "rest", "fuel"].map(|f| r.n(f));
            r.need_fact(np_root_loop(&k, t.clone(), j.clone()));
            let (_, n_ctors, _) = member(r, t.clone());
            r.lt(j.clone(), n_ctors);
            let (cslot, nf, crest) = root_crest(r, &x, t.clone(), j.clone());
            r.need_fact(np_uniform(&k, cslot));
            r.need_fact(np_root_tele(&k, t.clone(), j.clone()));
            r.need_fact(np_open(crest, nf, x.hi0, fvs.clone(), rest));
            r.need_fact(np_sites(&k, fvs, fuel, c(0)));
            r.give_fact(np_root_loop(&k, t, j + c(1)));
        }
        // Past member `t`'s last constructor.
        "np-walk-rootloop-next" => {
            let [t, j] = ["t", "j"].map(|f| r.n(f));
            r.need_fact(np_root_loop(&k, t.clone(), j.clone()));
            let (_, n_ctors, _) = member(r, t.clone());
            r.eq(j, n_ctors);
            r.give_fact(np_root_loop(&k, t + c(1), c(0)));
        }
        // `head`: `p.formers.head? = some cv` with `openPisAtFvars p.nP cv.type 0 = some (params,
        // body)`; `holesRead`: `nestHoles ctx = some holes` (all `k` members); `uniform`,
        // `fields` and `RootSites` for every constructor; `walk` for every member.
        _ => {
            let x = ctx(r);
            let body = r.n("body");
            let [params, holes] = ["hparams", "hholes"].map(|f| r.n(f));
            let (_, _, ty_r) = member(r, c(0));
            r.need_fact(np_open(ty_r, x.n_p.clone(), c(0), params, body));
            let [_, _, _, members, ..] = r.ea(x.names.clone());
            let [_, _, _, n_holes, ..] = r.ea(holes);
            r.eq(n_holes, members.clone());
            r.need_fact(np_holes(&k, members.clone()));
            r.need_fact(np_root_walk_all(&k, members.clone()));
            r.need_fact(np_root_loop(&k, members, c(0)));
            r.give_fact(np_root_ok(&k));
        }
    }
}
