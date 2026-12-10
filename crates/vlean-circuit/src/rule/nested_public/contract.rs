//! The bus contract of the nested public certificate (N2): one message builder per bus, fields
//! in contract order. Rules build every nested public message through these functions, so the
//! field order is fixed in one place; [`DECLS`] records the field names and types for the
//! harness and the documentation. Generated from the contract table; do not edit by hand.
#![allow(clippy::too_many_arguments)]
// The builders are used as the families' rules arrive.
#![allow(dead_code)]

use crate::air::{Bus, D, E};

/// One message: its bus and its fields in contract order.
pub(crate) struct Fact<const N: usize>(pub Bus, pub [E; N]);

/// The certificate key `K = (block, first)` (N1 A1).
pub(crate) type Key = [E; 2];

/// The type of one bus field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    /// Expression id.
    E,
    /// Level id.
    L,
    /// Expression array id.
    EA,
    /// Level array id.
    LA,
    /// Slot id.
    C,
    /// Natural below 2^28.
    N,
    /// Eight-word digest.
    D,
}

/// A declared bus: its name, the family whose rules provide it, and its fields.
pub struct Decl {
    pub bus: Bus,
    pub name: &'static str,
    pub family: &'static str,
    pub fields: &'static [(&'static str, Ty)],
}

fn digest(d: D) -> impl Iterator<Item = E> {
    d.into_iter()
}

/// `BlockType(root:D, u:N, np:N, count:N, i:N, ind:C)`: restored `1c75dc83` signature: block address root, universes, parameters, type count, position and member slot (unkeyed, as before).
pub(crate) fn block_type(root: D, u: E, np: E, count: E, i: E, ind: E) -> Fact<13> {
    let fields: Vec<E> = digest(root).chain([u, np, count, i, ind]).collect();
    Fact(
        Bus::BlockType,
        fields.try_into().unwrap_or_else(|_| unreachable!()),
    )
}

/// `NestedCtorSpec(block:EA, first:N, i:N, offset:N, nctors:N, j:N, chain:D, ax:N)`: restored, re-keyed to `K`: constructor specification fold of member `i` after `j` constructors.
pub(crate) fn nested_ctor_spec(
    key: &Key,
    i: E,
    offset: E,
    nctors: E,
    j: E,
    chain: D,
    ax: E,
) -> Fact<15> {
    let fields: Vec<E> = key
        .iter()
        .cloned()
        .chain([i, offset, nctors, j])
        .chain(digest(chain))
        .chain([ax])
        .collect();
    Fact(
        Bus::NestedCtorSpec,
        fields.try_into().unwrap_or_else(|_| unreachable!()),
    )
}

/// `NestedBlockSpec(block:EA, first:N, i:N, offset:N, chain:D, ax:N)`: restored, re-keyed to `K`: block specification fold after `i` members.
pub(crate) fn nested_block_spec(key: &Key, i: E, offset: E, chain: D, ax: E) -> Fact<13> {
    let fields: Vec<E> = key
        .iter()
        .cloned()
        .chain([i, offset])
        .chain(digest(chain))
        .chain([ax])
        .collect();
    Fact(
        Bus::NestedBlockSpec,
        fields.try_into().unwrap_or_else(|_| unreachable!()),
    )
}

/// `NestedRoot(block:EA, first:N, chain:D, ax:N)`: restored, re-keyed to `K`: the completed specification chain and block axiom set.
pub(crate) fn nested_root(key: &Key, chain: D, ax: E) -> Fact<11> {
    let fields: Vec<E> = key
        .iter()
        .cloned()
        .chain(digest(chain))
        .chain([ax])
        .collect();
    Fact(
        Bus::NestedRoot,
        fields.try_into().unwrap_or_else(|_| unreachable!()),
    )
}

/// `NestedOuter(block:EA, first:N, ax:N, root:D, q:N, i:N, offset:N, total:N, spec:D)`: restored, re-keyed to `K` plus the seal context (axiom set, address root, seal rank `q`): publication chain over members.
pub(crate) fn nested_outer(
    key: &Key,
    ax: E,
    root: D,
    q: E,
    i: E,
    offset: E,
    total: E,
    spec: D,
) -> Fact<23> {
    let fields: Vec<E> = key
        .iter()
        .cloned()
        .chain([ax])
        .chain(digest(root))
        .chain([q, i, offset, total])
        .chain(digest(spec))
        .collect();
    Fact(
        Bus::NestedOuter,
        fields.try_into().unwrap_or_else(|_| unreachable!()),
    )
}

/// `NestedInner(block:EA, first:N, ax:N, root:D, q:N, i:N, j:N, offset:N, rules:D)`: restored, re-keyed like `NestedOuter`: publication chain over the rules of member `i`.
pub(crate) fn nested_inner(
    key: &Key,
    ax: E,
    root: D,
    q: E,
    i: E,
    j: E,
    offset: E,
    rules: D,
) -> Fact<23> {
    let fields: Vec<E> = key
        .iter()
        .cloned()
        .chain([ax])
        .chain(digest(root))
        .chain([q, i, j, offset])
        .chain(digest(rules))
        .collect();
    Fact(
        Bus::NestedInner,
        fields.try_into().unwrap_or_else(|_| unreachable!()),
    )
}

/// `NpInst1(e:E, v:E, d:N, out:E)`: `out = e.instantiate1 v d` (K1, Kernel/ExprOps.lean:28).
pub(crate) fn np_inst1(e: E, v: E, d: E, out: E) -> Fact<4> {
    Fact(Bus::NpInst1, [e, v, d, out])
}

/// `NpInstL(e:E, vs:EA, d:N, out:E)`: `out = e.instantiateList vs d` (K2, Kernel/ExprOps.lean:552).
pub(crate) fn np_inst_l(e: E, vs: E, d: E, out: E) -> Fact<4> {
    Fact(Bus::NpInstL, [e, vs, d, out])
}

/// `NpLift(e:E, n:N, c:N, out:E)`: `out = liftLooseBVars n c e` (K3, Kernel/ExprOps.lean:678).
pub(crate) fn np_lift(e: E, n: E, c: E, out: E) -> Fact<4> {
    Fact(Bus::NpLift, [e, n, c, out])
}

/// `NpInstLift(e:E, vs:EA, d:N, out:E)`: `out = instantiateLift e vs d` (K4, Kernel/ExprOps.lean:943).
pub(crate) fn np_inst_lift(e: E, vs: E, d: E, out: E) -> Fact<4> {
    Fact(Bus::NpInstLift, [e, vs, d, out])
}

/// `NpDrop(e:E, n:N, out:E)`: `out = dropVars n e` (K5, Kernel/ExprOps.lean:1161).
pub(crate) fn np_drop(e: E, n: E, out: E) -> Fact<3> {
    Fact(Bus::NpDrop, [e, n, out])
}

/// `NpAbs1(e:E, i:N, k:N, out:E)`: `out = e.abstract1 i k` (K6, Kernel/ExprOps.lean:740).
pub(crate) fn np_abs1(e: E, i: E, k: E, out: E) -> Fact<4> {
    Fact(Bus::NpAbs1, [e, i, k, out])
}

/// `NpAbsPre(n:N, c:N, e:E, out:E)`: `out = Expr.abstractPrefix n c e` (K29, RecCheck.lean:431).
pub(crate) fn np_abs_pre(n: E, c: E, e: E, out: E) -> Fact<4> {
    Fact(Bus::NpAbsPre, [n, c, e, out])
}

/// `NpCloseT(ds:EA, j:N, i:N, body:E, out:E)`: `out = closeTelescope (ds.drop j) (i+j) body` (K7, Positivity.lean:56).
pub(crate) fn np_close_t(ds: E, j: E, i: E, body: E, out: E) -> Fact<5> {
    Fact(Bus::NpCloseT, [ds, j, i, body, out])
}

/// `NpCloseL(ds:EA, j:N, i:N, body:E, out:E)`: `out = closeLams (ds.drop j) (i+j) body` (K8, GenRec.lean:87).
pub(crate) fn np_close_l(ds: E, j: E, i: E, body: E, out: E) -> Fact<5> {
    Fact(Bus::NpCloseL, [ds, j, i, body, out])
}

/// `NpLInst(e:E, us:LA, out:E)`: `out = e.instantiateLevelParams (positional) us` (K22, Kernel/Level.lean:234).
pub(crate) fn np_l_inst(e: E, us: E, out: E) -> Fact<3> {
    Fact(Bus::NpLInst, [e, us, out])
}

/// `NpRepF(e:E, f:EA, out:E)`: `out = e.replaceFVars f'`, sentinel `bvar 0` for no image (K17, Positivity.lean:482).
pub(crate) fn np_rep_f(e: E, f: E, out: E) -> Fact<3> {
    Fact(Bus::NpRepF, [e, f, out])
}

/// `NpErase(e:E, out:E)`: `out = e.eraseFVarTys` (K18, RecCheck.lean:134).
pub(crate) fn np_erase(e: E, out: E) -> Fact<2> {
    Fact(Bus::NpErase, [e, out])
}

/// `NpPhApp(e:E, b:N, n:N, ok:N, c:C, us:LA)`: `phApp? b e n = (ok ? some (c, us) : none)`; `c = us = 0` when `ok = 0` (K48).
pub(crate) fn np_ph_app(e: E, b: E, n: E, ok: E, c: E, us: E) -> Fact<6> {
    Fact(Bus::NpPhApp, [e, b, n, ok, c, us])
}

/// `NpRepApps(e:E, names:EA, us:LA, b:N, n:N, out:E)`: `out = e.replaceApps (nestCanonSub names us n) b n` (K49, K50).
pub(crate) fn np_rep_apps(e: E, names: E, us: E, b: E, n: E, out: E) -> Fact<6> {
    Fact(Bus::NpRepApps, [e, names, us, b, n, out])
}

/// `NpRepConst(e:E, names:EA, us:LA, holes:EA, out:E)`: `out = targetAbs names us holes e` (K67, RecCheck.lean:68).
pub(crate) fn np_rep_const(e: E, names: E, us: E, holes: E, out: E) -> Fact<5> {
    Fact(Bus::NpRepConst, [e, names, us, holes, out])
}

/// `NpOcc(e:E, names:EA, lo:N, hi:N, bit:N)`: `bit = e.nestOcc names lo hi` (K19, Positivity.lean:259).
pub(crate) fn np_occ(e: E, names: E, lo: E, hi: E, bit: E) -> Fact<5> {
    Fact(Bus::NpOcc, [e, names, lo, hi, bit])
}

/// `NpMent(e:E, slots:EA, bit:N)`: `bit = mentionsAny slots e` (NestedPublicLayout.lean:113, K86).
pub(crate) fn np_ment(e: E, slots: E, bit: E) -> Fact<3> {
    Fact(Bus::NpMent, [e, slots, bit])
}

/// `NpPiDomMent(e:E, slots:EA, bit:N)`: `bit = piDomainsMention slots e` (NestedPublicLayout.lean:121).
pub(crate) fn np_pi_dom_ment(e: E, slots: E, bit: E) -> Fact<3> {
    Fact(Bus::NpPiDomMent, [e, slots, bit])
}

/// `NpPiDomsOcc(e:E, names:EA, lo:N, hi:N, n:N, bit:N)`: `bit = Expr.piDomsOcc names lo hi n e` (K54).
pub(crate) fn np_pi_doms_occ(e: E, names: E, lo: E, hi: E, n: E, bit: E) -> Fact<6> {
    Fact(Bus::NpPiDomsOcc, [e, names, lo, hi, n, bit])
}

/// `NpBOcc(e:E, i:N, bit:N)`: `bit = hasLooseBVar i e` (Kernel/CoreDefs.lean:860).
pub(crate) fn np_b_occ(e: E, i: E, bit: E) -> Fact<3> {
    Fact(Bus::NpBOcc, [e, i, bit])
}

/// `NpDepth(e:E, n:N)`: `n = Expr.depth e` (K16).
pub(crate) fn np_depth(e: E, n: E) -> Fact<2> {
    Fact(Bus::NpDepth, [e, n])
}

/// `NpWsc(e:E, d:N)`: `WScoped d e` (K56, Verify/Shift.lean:93).
pub(crate) fn np_wsc(e: E, d: E) -> Fact<2> {
    Fact(Bus::NpWsc, [e, d])
}

/// `NpLpLow(x:E, lo:N)`: every level parameter of `x`, annotations included, has raw index `>= lo` (K23 under A2).
pub(crate) fn np_lp_low(x: E, lo: E) -> Fact<2> {
    Fact(Bus::NpLpLow, [x, lo])
}

/// `NpLvLow(l:L, lo:N)`: every level parameter of `l` has raw index `>= lo`.
pub(crate) fn np_lv_low(l: E, lo: E) -> Fact<2> {
    Fact(Bus::NpLvLow, [l, lo])
}

/// `NpLvLowA(us:LA, lo:N)`: every level parameter of `us` has raw index `>= lo`.
pub(crate) fn np_lv_low_a(us: E, lo: E) -> Fact<2> {
    Fact(Bus::NpLvLowA, [us, lo])
}

/// `NpTake(xs:EA, m:N, p:EA)`: `p = xs.take m`.
pub(crate) fn np_take(xs: E, m: E, p: E) -> Fact<3> {
    Fact(Bus::NpTake, [xs, m, p])
}

/// `NpStrip(e:E, n:N, ds:EA, body:E)`: `stripPis n e = some (ds, body)` (K10, Kernel/ExprOps.lean:881).
pub(crate) fn np_strip(e: E, n: E, ds: E, body: E) -> Fact<4> {
    Fact(Bus::NpStrip, [e, n, ds, body])
}

/// `NpStripL(e:E, n:N, ds:EA, body:E)`: `stripLams n e = some (ds, body)` (Kernel/ExprOps.lean:873).
pub(crate) fn np_strip_l(e: E, n: E, ds: E, body: E) -> Fact<4> {
    Fact(Bus::NpStripL, [e, n, ds, body])
}

/// `NpPiAll(e:E, n:N, ds:EA, res:E)`: `e.piBinders = (ds, res)`, `n = |ds|` (K11).
pub(crate) fn np_pi_all(e: E, n: E, ds: E, res: E) -> Fact<4> {
    Fact(Bus::NpPiAll, [e, n, ds, res])
}

/// `NpOpen(e:E, n:N, i:N, fvs:EA, body:E)`: `openPisAtFvars n e i = some (fvs, body)` (K9, Kernel/CoreDefs.lean:849).
pub(crate) fn np_open(e: E, n: E, i: E, fvs: E, body: E) -> Fact<5> {
    Fact(Bus::NpOpen, [e, n, i, fvs, body])
}

/// `NpInstPis(as_:EA, e:E, out:E)`: `instPisWith as e = some out` (K27, Positivity.lean:274).
pub(crate) fn np_inst_pis(as_: E, e: E, out: E) -> Fact<3> {
    Fact(Bus::NpInstPis, [as_, e, out])
}

/// `NpPiDomsWith(xs:EA, e:E, ds:EA, rest:E)`: `targetPiDomsWith xs e = some ds`, `rest` the remainder (K28, RecCheck.lean:412).
pub(crate) fn np_pi_doms_with(xs: E, e: E, ds: E, rest: E) -> Fact<4> {
    Fact(Bus::NpPiDomsWith, [xs, e, ds, rest])
}

/// `NpBvarSeq(xs:EA, top:N)`: `xs = [bvar (top-1), …, bvar (top-|xs|)]`.
pub(crate) fn np_bvar_seq(xs: E, top: E) -> Fact<2> {
    Fact(Bus::NpBvarSeq, [xs, top])
}

/// `NpLSubst(l:L, us:LA, out:L)`: positional `Level.subst` (K30, Kernel/Level.lean:33).
pub(crate) fn np_l_subst(l: E, us: E, out: E) -> Fact<3> {
    Fact(Bus::NpLSubst, [l, us, out])
}

/// `NpLSubstA(vs:LA, us:LA, out:LA)`: `NpLSubst` over a level list.
pub(crate) fn np_l_subst_a(vs: E, us: E, out: E) -> Fact<3> {
    Fact(Bus::NpLSubstA, [vs, us, out])
}

/// `ClComb(a:L, b:L, out:L)`: `combining a b = out` (K31, Kernel/Level.lean:63).
pub(crate) fn cl_comb(a: E, b: E, out: E) -> Fact<3> {
    Fact(Bus::ClComb, [a, b, out])
}

/// `ClSimp(l:L, out:L)`: `simplify l = out` (Kernel/Level.lean:70).
pub(crate) fn cl_simp(l: E, out: E) -> Fact<2> {
    Fact(Bus::ClSimp, [l, out])
}

/// `ClLeq(f:N, l:L, r:L, diff:N, res:N)`: `leqCore f l r diff = res`; `diff` offset by 2^20, `res` an Option Bool code (K32).
pub(crate) fn cl_leq(f: E, l: E, r: E, diff: E, res: E) -> Fact<5> {
    Fact(Bus::ClLeq, [f, l, r, diff, res])
}

/// `ClLeqTop(l:L, r:L, res:N)`: `leq l r = res` (K33).
pub(crate) fn cl_leq_top(l: E, r: E, res: E) -> Fact<3> {
    Fact(Bus::ClLeqTop, [l, r, res])
}

/// `ClEq(l:L, r:L, res:N)`: `isEquiv l r = res` (K34).
pub(crate) fn cl_eq(l: E, r: E, res: E) -> Fact<3> {
    Fact(Bus::ClEq, [l, r, res])
}

/// `ClEqL(us:LA, vs:LA, res:N)`: `isEquivList us vs = res` (K35).
pub(crate) fn cl_eq_l(us: E, vs: E, res: E) -> Fact<3> {
    Fact(Bus::ClEqL, [us, vs, res])
}

/// `ClNever(l:L, bit:N)`: `isNeverZero l = bit` (K36).
pub(crate) fn cl_never(l: E, bit: E) -> Fact<2> {
    Fact(Bus::ClNever, [l, bit])
}

/// `NpLvlEq(a:E, b:E)`: `Expr.lvlEq a b = true` (K25, IotaRead.lean:102).
pub(crate) fn np_lvl_eq(a: E, b: E) -> Fact<2> {
    Fact(Bus::NpLvlEq, [a, b])
}

/// `NpHdr(block:EA, first:N, q:N, nu:N, n_p:N, large:N, k:N, n_recs:N, n_aux:N, n_slots:N, rec_prefix:N, sort:L, is_prop:N, recursive:N)`: the scalar header (N1 A3, D1, D2).
pub(crate) fn np_hdr(
    key: &Key,
    q: E,
    nu: E,
    n_p: E,
    large: E,
    k: E,
    n_recs: E,
    n_aux: E,
    n_slots: E,
    rec_prefix: E,
    sort: E,
    is_prop: E,
    recursive: E,
) -> Fact<14> {
    Fact(
        Bus::NpHdr,
        [
            key[0].clone(),
            key[1].clone(),
            q,
            nu,
            n_p,
            large,
            k,
            n_recs,
            n_aux,
            n_slots,
            rec_prefix,
            sort,
            is_prop,
            recursive,
        ],
    )
}

/// `NpHdrA(block:EA, first:N, params:EA, holes:EA, phs:EA, chs:EA, id_lv:LA, sh_lv:LA, rec_lv:LA, elim:L, names:EA, recs:EA)`: the header arrays (N1 A3).
pub(crate) fn np_hdr_a(
    key: &Key,
    params: E,
    holes: E,
    phs: E,
    chs: E,
    id_lv: E,
    sh_lv: E,
    rec_lv: E,
    elim: E,
    names: E,
    recs: E,
) -> Fact<12> {
    Fact(
        Bus::NpHdrA,
        [
            key[0].clone(),
            key[1].clone(),
            params,
            holes,
            phs,
            chs,
            id_lv,
            sh_lv,
            rec_lv,
            elim,
            names,
            recs,
        ],
    )
}

/// `NpChain(block:EA, first:N, tab:N, parent:N, i:N)`: counted-chain position of witness table `tab` (N1 A3).
pub(crate) fn np_chain(key: &Key, tab: E, parent: E, i: E) -> Fact<5> {
    Fact(
        Bus::NpChain,
        [key[0].clone(), key[1].clone(), tab, parent, i],
    )
}

/// `NpMem(block:EA, first:N, t:N, slot:C, n_idx:N, n_ctors:N, ty:E, ty_r:E)`: member `t`; `ty_r = T*`.
pub(crate) fn np_mem(key: &Key, t: E, slot: E, n_idx: E, n_ctors: E, ty: E, ty_r: E) -> Fact<8> {
    Fact(
        Bus::NpMem,
        [
            key[0].clone(),
            key[1].clone(),
            t,
            slot,
            n_idx,
            n_ctors,
            ty,
            ty_r,
        ],
    )
}

/// `NpCtorE(block:EA, first:N, t:N, j:N, slot:C, n_f:N, ty:E, ty_r:E)`: constructor `j` of member `t`.
pub(crate) fn np_ctor_e(key: &Key, t: E, j: E, slot: E, n_f: E, ty: E, ty_r: E) -> Fact<8> {
    Fact(
        Bus::NpCtorE,
        [key[0].clone(), key[1].clone(), t, j, slot, n_f, ty, ty_r],
    )
}

/// `NpRecE(block:EA, first:N, r:N, slot:C, n_idx:N, tgt:N, n_rules:N, ty:E, cls:N, gty:E)`: recursor `r`; `cls = w.read.recCls[r]`, `gty = w.gtys[r]`.
pub(crate) fn np_rec_e(
    key: &Key,
    r: E,
    slot: E,
    n_idx: E,
    tgt: E,
    n_rules: E,
    ty: E,
    cls: E,
    gty: E,
) -> Fact<10> {
    Fact(
        Bus::NpRecE,
        [
            key[0].clone(),
            key[1].clone(),
            r,
            slot,
            n_idx,
            tgt,
            n_rules,
            ty,
            cls,
            gty,
        ],
    )
}

/// `NpRuleE(block:EA, first:N, r:N, j:N, ctor:C, nf:N, rhs:E, gen:E)`: rule `j` of recursor `r`; `gen = w.gens[r][j]`.
pub(crate) fn np_rule_e(key: &Key, r: E, j: E, ctor: E, nf: E, rhs: E, gen: E) -> Fact<8> {
    Fact(
        Bus::NpRuleE,
        [key[0].clone(), key[1].clone(), r, j, ctor, nf, rhs, gen],
    )
}

/// `NpSlot(block:EA, first:N, s:N, motive:N, ind:C, lvls:LA, ds:EA, cls:N, ctor:C, n_ihs:N)`: `w.read.slots[s]` (unused fields 0).
pub(crate) fn np_slot(
    key: &Key,
    s: E,
    motive: E,
    ind: E,
    lvls: E,
    ds: E,
    cls: E,
    ctor: E,
    n_ihs: E,
) -> Fact<10> {
    Fact(
        Bus::NpSlot,
        [
            key[0].clone(),
            key[1].clone(),
            s,
            motive,
            ind,
            lvls,
            ds,
            cls,
            ctor,
            n_ihs,
        ],
    )
}

/// `NpIh(block:EA, first:N, s:N, l:N, field:N, cls:N)`: `ihs[l]` of minor slot `s`.
pub(crate) fn np_ih(key: &Key, s: E, l: E, field: E, cls: E) -> Fact<6> {
    Fact(
        Bus::NpIh,
        [key[0].clone(), key[1].clone(), s, l, field, cls],
    )
}

/// `NpCls(block:EA, first:N, c:N, ind:C, lvls:LA, ds:EA, n_pc:N, n_idx:N, member:N, n_ctors:N, former_ty:E)`: `w.classes[c]`; `member` 0 for none, else `t+1`.
pub(crate) fn np_cls(
    key: &Key,
    c: E,
    ind: E,
    lvls: E,
    ds: E,
    n_pc: E,
    n_idx: E,
    member: E,
    n_ctors: E,
    former_ty: E,
) -> Fact<11> {
    Fact(
        Bus::NpCls,
        [
            key[0].clone(),
            key[1].clone(),
            c,
            ind,
            lvls,
            ds,
            n_pc,
            n_idx,
            member,
            n_ctors,
            former_ty,
        ],
    )
}

/// `NpClsCtor(block:EA, first:N, c:N, j:N, slot:C, n_f:N)`: `M.ctors[j]` of class `c`.
pub(crate) fn np_cls_ctor(key: &Key, c: E, j: E, slot: E, n_f: E) -> Fact<6> {
    Fact(
        Bus::NpClsCtor,
        [key[0].clone(), key[1].clone(), c, j, slot, n_f],
    )
}

/// `NpGenCtor(block:EA, first:N, c:N, j:N, slot:C, n_f:N, ty_d:E, ty_n:E, n_kinds:N)`: `w.gen.ctors[c][j]`; `ty_n = w.data[c][j]`.
pub(crate) fn np_gen_ctor(
    key: &Key,
    c: E,
    j: E,
    slot: E,
    n_f: E,
    ty_d: E,
    ty_n: E,
    n_kinds: E,
) -> Fact<9> {
    Fact(
        Bus::NpGenCtor,
        [
            key[0].clone(),
            key[1].clone(),
            c,
            j,
            slot,
            n_f,
            ty_d,
            ty_n,
            n_kinds,
        ],
    )
}

/// `NpKind(block:EA, first:N, c:N, j:N, i:N, code:N, t:N, tele:N)`: `kinds[i]` of generated constructor `j` of class `c`.
pub(crate) fn np_kind(key: &Key, c: E, j: E, i: E, code: E, t: E, tele: E) -> Fact<8> {
    Fact(
        Bus::NpKind,
        [key[0].clone(), key[1].clone(), c, j, i, code, t, tele],
    )
}

/// `NpPre(block:EA, first:N, i:N, binder:E)`: `w.gen.pre[i]`.
pub(crate) fn np_pre(key: &Key, i: E, binder: E) -> Fact<4> {
    Fact(Bus::NpPre, [key[0].clone(), key[1].clone(), i, binder])
}

/// `NpTbl(block:EA, first:N, t:N, member:N, struct_c:C, ctor:C, n_fields:N)`: `w.tables[t]`.
pub(crate) fn np_tbl(key: &Key, t: E, member: E, struct_c: E, ctor: E, n_fields: E) -> Fact<7> {
    Fact(
        Bus::NpTbl,
        [
            key[0].clone(),
            key[1].clone(),
            t,
            member,
            struct_c,
            ctor,
            n_fields,
        ],
    )
}

/// `NpTblBody(block:EA, first:N, t:N, i:N, body:E)`: `bodies[i]` of table `t`.
pub(crate) fn np_tbl_body(key: &Key, t: E, i: E, body: E) -> Fact<5> {
    Fact(Bus::NpTblBody, [key[0].clone(), key[1].clone(), t, i, body])
}

/// `NpAux(block:EA, first:N, a:N, m:C, g_np:N, g_block:EA)`: container member and group of auxiliary `a` (C12).
pub(crate) fn np_aux(key: &Key, a: E, m: E, g_np: E, g_block: E) -> Fact<6> {
    Fact(
        Bus::NpAux,
        [key[0].clone(), key[1].clone(), a, m, g_np, g_block],
    )
}

/// `NpViewAny(block:EA, first:N, lvl:N, c:C, arity:N, ty:E)`: `c` resolves in views of level `>= lvl` with that arity and type.
pub(crate) fn np_view_any(key: &Key, lvl: E, c: E, arity: E, ty: E) -> Fact<6> {
    Fact(
        Bus::NpViewAny,
        [key[0].clone(), key[1].clone(), lvl, c, arity, ty],
    )
}

/// `NpViewInd(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, nparams:N, n_idx:N, all:EA, ctors:EA)`: `indInfo` record (S4).
pub(crate) fn np_view_ind(
    key: &Key,
    lvl: E,
    c: E,
    arity: E,
    ty: E,
    nparams: E,
    n_idx: E,
    all: E,
    ctors: E,
) -> Fact<10> {
    Fact(
        Bus::NpViewInd,
        [
            key[0].clone(),
            key[1].clone(),
            lvl,
            c,
            arity,
            ty,
            nparams,
            n_idx,
            all,
            ctors,
        ],
    )
}

/// `NpViewCtor(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, np:N, nf:N, parent:C)`: `ctorInfo` record (S4).
pub(crate) fn np_view_ctor(
    key: &Key,
    lvl: E,
    c: E,
    arity: E,
    ty: E,
    np: E,
    nf: E,
    parent: E,
) -> Fact<9> {
    Fact(
        Bus::NpViewCtor,
        [
            key[0].clone(),
            key[1].clone(),
            lvl,
            c,
            arity,
            ty,
            np,
            nf,
            parent,
        ],
    )
}

/// `NpViewDefn(block:EA, first:N, lvl:N, c:C, arity:N, ty:E, value:E)`: `defnInfo` record (S4).
pub(crate) fn np_view_defn(key: &Key, lvl: E, c: E, arity: E, ty: E, value: E) -> Fact<7> {
    Fact(
        Bus::NpViewDefn,
        [key[0].clone(), key[1].clone(), lvl, c, arity, ty, value],
    )
}

/// `NpFCtor(block:EA, first:N, k:C, arity:N, ty:E, np:N, nf:N)`: `F k = ctorInfo …` in C48's view.
pub(crate) fn np_f_ctor(key: &Key, k: E, arity: E, ty: E, np: E, nf: E) -> Fact<7> {
    Fact(
        Bus::NpFCtor,
        [key[0].clone(), key[1].clone(), k, arity, ty, np, nf],
    )
}

/// `NpStage(block:EA, first:N, s:N, c:C, fam:N)`: stage fact: `fam = 1` family, `fam = 0` stuck (N1 A4).
pub(crate) fn np_stage(key: &Key, s: E, c: E, fam: E) -> Fact<5> {
    Fact(Bus::NpStage, [key[0].clone(), key[1].clone(), s, c, fam])
}

/// `NpLit(block:EA, first:N, str_:N, slot:C)`: literal slot facts, `str_ = 0` Nat, `1` String (Tier 2).
pub(crate) fn np_lit(key: &Key, str_: E, slot: E) -> Fact<4> {
    Fact(Bus::NpLit, [key[0].clone(), key[1].clone(), str_, slot])
}

/// `NpKindOf(block:EA, first:N, c:C, code:N)`: slot `c`'s kind column below `first`.
pub(crate) fn np_kind_of(key: &Key, c: E, code: E) -> Fact<4> {
    Fact(Bus::NpKindOf, [key[0].clone(), key[1].clone(), c, code])
}

/// `NpInfer(block:EA, first:N, b:N, h:N, d:N, e:E, ty:E)`: `InferAt source stage(b) ps(b) view(b) d e ty` (J-INF).
pub(crate) fn np_infer(key: &Key, b: E, h: E, d: E, e: E, ty: E) -> Fact<7> {
    Fact(
        Bus::NpInfer,
        [key[0].clone(), key[1].clone(), b, h, d, e, ty],
    )
}

/// `NpSpine(block:EA, first:N, b:N, h:N, d:N, ty:E, args:EA, j:N)`: `SpineAt … d ty (args.drop j)` (J-SPINE).
pub(crate) fn np_spine(key: &Key, b: E, h: E, d: E, ty: E, args: E, j: E) -> Fact<8> {
    Fact(
        Bus::NpSpine,
        [key[0].clone(), key[1].clone(), b, h, d, ty, args, j],
    )
}

/// `NpHR(h:N, e:E, e2:E)`: `HeadReduction e e2`.
pub(crate) fn np_h_r(h: E, e: E, e2: E) -> Fact<3> {
    Fact(Bus::NpHR, [h, e, e2])
}

/// `NpInert(block:EA, first:N, s:N, ps:N, e:E)`: `RawInert stage(s) ps e`.
pub(crate) fn np_inert(key: &Key, s: E, ps: E, e: E) -> Fact<5> {
    Fact(Bus::NpInert, [key[0].clone(), key[1].clone(), s, ps, e])
}

/// `NpHN(block:EA, first:N, s:N, ps:N, h:N, e:E, nf:E)`: `HeadNormalAt stage ps e nf`.
pub(crate) fn np_h_n(key: &Key, s: E, ps: E, h: E, e: E, nf: E) -> Fact<7> {
    Fact(Bus::NpHN, [key[0].clone(), key[1].clone(), s, ps, h, e, nf])
}

/// `NpRigid(block:EA, first:N, s:N, ps:N, e:E)`: `EncodedRigid stage ps e`.
pub(crate) fn np_rigid(key: &Key, s: E, ps: E, e: E) -> Fact<5> {
    Fact(Bus::NpRigid, [key[0].clone(), key[1].clone(), s, ps, e])
}

/// `NpDef(block:EA, first:N, b:N, h:N, n:N, e:E, nf:E)`: `DefinitionPath stage(b) ps(b) view(b) n e nf`.
pub(crate) fn np_def(key: &Key, b: E, h: E, n: E, e: E, nf: E) -> Fact<7> {
    Fact(Bus::NpDef, [key[0].clone(), key[1].clone(), b, h, n, e, nf])
}

/// `NpNorm(block:EA, first:N, b:N, h:N, e:E, nf:E)`: `NormalAt stage(b) ps(b) view(b) e nf`.
pub(crate) fn np_norm(key: &Key, b: E, h: E, e: E, nf: E) -> Fact<6> {
    Fact(Bus::NpNorm, [key[0].clone(), key[1].clone(), b, h, e, nf])
}

/// `NpNonProof(block:EA, first:N, b:N, e:E)`: `nonProofHead view(b) e = true`.
pub(crate) fn np_non_proof(key: &Key, b: E, e: E) -> Fact<4> {
    Fact(Bus::NpNonProof, [key[0].clone(), key[1].clone(), b, e])
}

/// `NpEndsSort(e:E)`: `endsInSort e = true`.
pub(crate) fn np_ends_sort(e: E) -> Fact<1> {
    Fact(Bus::NpEndsSort, [e])
}

/// `NpCmp(block:EA, first:N, b:N, h:N, fuel:N, d:N, x:E, y:E)`: `CompareDerivation stage ps view fuel d x y` (J-CMP).
pub(crate) fn np_cmp(key: &Key, b: E, h: E, fuel: E, d: E, x: E, y: E) -> Fact<8> {
    Fact(
        Bus::NpCmp,
        [key[0].clone(), key[1].clone(), b, h, fuel, d, x, y],
    )
}

/// `NpTele(block:EA, first:N, b:N, h:N, fuel:N, d:N, fvs:EA, a:E, x:E, a2:E, y:E)`: `TelescopeComparison … fuel d fvs a x a2 y`.
pub(crate) fn np_tele(
    key: &Key,
    b: E,
    h: E,
    fuel: E,
    d: E,
    fvs: E,
    a: E,
    x: E,
    a2: E,
    y: E,
) -> Fact<11> {
    Fact(
        Bus::NpTele,
        [
            key[0].clone(),
            key[1].clone(),
            b,
            h,
            fuel,
            d,
            fvs,
            a,
            x,
            a2,
            y,
        ],
    )
}

/// `NpScalar(block:EA, first:N, b:N, h:N, x:E, y:E)`: `ScalarCompare stage ps view x y`.
pub(crate) fn np_scalar(key: &Key, b: E, h: E, x: E, y: E) -> Fact<6> {
    Fact(Bus::NpScalar, [key[0].clone(), key[1].clone(), b, h, x, y])
}

/// `NpLS(x:E, y:E)`: `LevelShape x y`.
pub(crate) fn np_l_s(x: E, y: E) -> Fact<2> {
    Fact(Bus::NpLS, [x, y])
}

/// `NpCmpAt(block:EA, first:N, b:N, d:N, x:E, y:E)`: `CompareAt … d x y`.
pub(crate) fn np_cmp_at(key: &Key, b: E, d: E, x: E, y: E) -> Fact<6> {
    Fact(Bus::NpCmpAt, [key[0].clone(), key[1].clone(), b, d, x, y])
}

/// `NpStream(block:EA, first:N, b:N, h:N, d:N, x:E, y:E)`: `StreamCompareAt source … d x y` (J-STREAM).
pub(crate) fn np_stream(key: &Key, b: E, h: E, d: E, x: E, y: E) -> Fact<7> {
    Fact(
        Bus::NpStream,
        [key[0].clone(), key[1].clone(), b, h, d, x, y],
    )
}

/// `NpLamTele(block:EA, first:N, b:N, h:N, n:N, d:N, fvs:EA, t1:E, x:E, t2:E, y:E)`: `LambdaTeleAt … n d fvs t1 x t2 y`.
pub(crate) fn np_lam_tele(
    key: &Key,
    b: E,
    h: E,
    n: E,
    d: E,
    fvs: E,
    t1: E,
    x: E,
    t2: E,
    y: E,
) -> Fact<11> {
    Fact(
        Bus::NpLamTele,
        [
            key[0].clone(),
            key[1].clone(),
            b,
            h,
            n,
            d,
            fvs,
            t1,
            x,
            t2,
            y,
        ],
    )
}

/// `NpWalkField(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, dep:N, kb:N, e:E, code:N, nf:E)`: `WalkAt … n (field act prog dep kb e k nf)`.
pub(crate) fn np_walk_field(
    key: &Key,
    h: E,
    n: E,
    act: E,
    p_k: E,
    p_h: E,
    p_b: E,
    dep: E,
    kb: E,
    e: E,
    code: E,
    nf: E,
) -> Fact<13> {
    Fact(
        Bus::NpWalkField,
        [
            key[0].clone(),
            key[1].clone(),
            h,
            n,
            act,
            p_k,
            p_h,
            p_b,
            dep,
            kb,
            e,
            code,
            nf,
        ],
    )
}

/// `NpWalkTele(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, base:N, n_f:N, j:N, cur:E, ks:EA, nds:EA, res:E)`: `WalkAt … n (tele act prog base nF j cur ks nds res)`.
pub(crate) fn np_walk_tele(
    key: &Key,
    h: E,
    n: E,
    act: E,
    p_k: E,
    p_h: E,
    p_b: E,
    base: E,
    n_f: E,
    j: E,
    cur: E,
    ks: E,
    nds: E,
    res: E,
) -> Fact<15> {
    Fact(
        Bus::NpWalkTele,
        [
            key[0].clone(),
            key[1].clone(),
            h,
            n,
            act,
            p_k,
            p_h,
            p_b,
            base,
            n_f,
            j,
            cur,
            ks,
            nds,
            res,
        ],
    )
}

/// `NpWalkCtors(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, hi:N, us:LA, ds:EA, names:EA, holes:EA, cs:EA, from:N)`: `WalkAt … n (ctors act prog hi us ds names holes (cs.drop from))`.
pub(crate) fn np_walk_ctors(
    key: &Key,
    h: E,
    n: E,
    act: E,
    p_k: E,
    p_h: E,
    p_b: E,
    hi: E,
    us: E,
    ds: E,
    names: E,
    holes: E,
    cs: E,
    from: E,
) -> Fact<15> {
    Fact(
        Bus::NpWalkCtors,
        [
            key[0].clone(),
            key[1].clone(),
            h,
            n,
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
            from,
        ],
    )
}

/// `NpWalkFrame(block:EA, first:N, h:N, n:N, act:EA, p_k:EA, p_h:EA, p_b:EA, us:LA, ds:EA, g_n:EA, g_t:EA)`: `WalkAt … n (frame act prog us ds grp)`.
pub(crate) fn np_walk_frame(
    key: &Key,
    h: E,
    n: E,
    act: E,
    p_k: E,
    p_h: E,
    p_b: E,
    us: E,
    ds: E,
    g_n: E,
    g_t: E,
) -> Fact<12> {
    Fact(
        Bus::NpWalkFrame,
        [
            key[0].clone(),
            key[1].clone(),
            h,
            n,
            act,
            p_k,
            p_h,
            p_b,
            us,
            ds,
            g_n,
            g_t,
        ],
    )
}

/// `NpNotIn(key:E, act:EA)`: `key` is not an entry of `act` (the walk's `act` non-membership).
pub(crate) fn np_not_in(key: E, act: E) -> Fact<2> {
    Fact(Bus::NpNotIn, [key, act])
}

/// `NpSite(block:EA, first:N, fuel:N, depth:N, e:E)`: `literalSite relaxedCtx fuel depth e = true`.
pub(crate) fn np_site(key: &Key, fuel: E, depth: E, e: E) -> Fact<5> {
    Fact(
        Bus::NpSite,
        [key[0].clone(), key[1].clone(), fuel, depth, e],
    )
}

/// `NpSitesOk(block:EA, first:N, t:N, j:N)`: the RootSites clause for constructor `j` of member `t`.
pub(crate) fn np_sites_ok(key: &Key, t: E, j: E) -> Fact<4> {
    Fact(Bus::NpSitesOk, [key[0].clone(), key[1].clone(), t, j])
}

/// `NpInstLit(block:EA, first:N, hi:N, c:C, us:LA, ds:EA, n_i:N, cty:E)`: `InstLit relaxedCtx hi ⟨c, us, ds⟩ nI cty`.
pub(crate) fn np_inst_lit(key: &Key, hi: E, c: E, us: E, ds: E, n_i: E, cty: E) -> Fact<8> {
    Fact(
        Bus::NpInstLit,
        [key[0].clone(), key[1].clone(), hi, c, us, ds, n_i, cty],
    )
}

/// `NpKeyAt(block:EA, first:N, d:N, c:C, us:LA, ds:EA)`: `KeyAt … d c us ds` (former bundle).
pub(crate) fn np_key_at(key: &Key, d: E, c: E, us: E, ds: E) -> Fact<6> {
    Fact(Bus::NpKeyAt, [key[0].clone(), key[1].clone(), d, c, us, ds])
}

/// `NpCtorEntry(block:EA, first:N, container:C, k:C, ok:N, n_pc:N, n_f:N)`: `nestCtorEntry C (find k)` (K39).
pub(crate) fn np_ctor_entry(key: &Key, container: E, k: E, ok: E, n_pc: E, n_f: E) -> Fact<7> {
    Fact(
        Bus::NpCtorEntry,
        [key[0].clone(), key[1].clone(), container, k, ok, n_pc, n_f],
    )
}

/// `NpContainer(block:EA, first:N, container:C, i:N, acc:EA, n_pc:N)`: prefix `i` of K40's `filterMap`.
pub(crate) fn np_container(key: &Key, container: E, i: E, acc: E, n_pc: E) -> Fact<6> {
    Fact(
        Bus::NpContainer,
        [key[0].clone(), key[1].clone(), container, i, acc, n_pc],
    )
}

/// `NpGroupCtors(block:EA, first:N, n_pc:N, names:EA, i:N, acc:EA)`: K43 over `names.drop i`.
pub(crate) fn np_group_ctors(key: &Key, n_pc: E, names: E, i: E, acc: E) -> Fact<6> {
    Fact(
        Bus::NpGroupCtors,
        [key[0].clone(), key[1].clone(), n_pc, names, i, acc],
    )
}

/// `NpFrameMates(block:EA, first:N, container:C, i:N, acc:EA)`: K42 over `all.take i`.
pub(crate) fn np_frame_mates(key: &Key, container: E, i: E, acc: E) -> Fact<5> {
    Fact(
        Bus::NpFrameMates,
        [key[0].clone(), key[1].clone(), container, i, acc],
    )
}

/// `NpCrest(block:EA, first:N, names:EA, us:LA, ds:EA, holes:EA, cty:E, out:E)`: `nestCrest names us ds holes cty = some out` (K51).
pub(crate) fn np_crest(key: &Key, names: E, us: E, ds: E, holes: E, cty: E, out: E) -> Fact<8> {
    Fact(
        Bus::NpCrest,
        [
            key[0].clone(),
            key[1].clone(),
            names,
            us,
            ds,
            holes,
            cty,
            out,
        ],
    )
}

/// `NpImgArr(block:EA, first:N, p_k:EA, p_h:EA, p_b:EA, i:N, arr:EA)`: `arr[j] = nestHoleImg ctx prog j` for `j < i`, sentinel `bvar 0` (K46).
pub(crate) fn np_img_arr(key: &Key, p_k: E, p_h: E, p_b: E, i: E, arr: E) -> Fact<7> {
    Fact(
        Bus::NpImgArr,
        [key[0].clone(), key[1].clone(), p_k, p_h, p_b, i, arr],
    )
}

/// `NpCtorNf(block:EA, first:N, p_k:EA, p_h:EA, p_b:EA, hi:N, us:LA, ds:EA, cv:C, nds:EA, cur:E, rds:EA, rty:E)`: K47.
pub(crate) fn np_ctor_nf(
    key: &Key,
    p_k: E,
    p_h: E,
    p_b: E,
    hi: E,
    us: E,
    ds: E,
    cv: E,
    nds: E,
    cur: E,
    rds: E,
    rty: E,
) -> Fact<13> {
    Fact(
        Bus::NpCtorNf,
        [
            key[0].clone(),
            key[1].clone(),
            p_k,
            p_h,
            p_b,
            hi,
            us,
            ds,
            cv,
            nds,
            cur,
            rds,
            rty,
        ],
    )
}

/// `NpUniform(block:EA, first:N, cv:C)`: `nestUniformOk relaxedCtx cv = true` (K54).
pub(crate) fn np_uniform(key: &Key, cv: E) -> Fact<3> {
    Fact(Bus::NpUniform, [key[0].clone(), key[1].clone(), cv])
}

/// `NpFields(block:EA, first:N, b:N, is_prop:N, large:N, s:L, n_p:N, fvs:EA, idx:EA, j:N)`: `FieldsAt` over `fvs.drop j`.
pub(crate) fn np_fields(
    key: &Key,
    b: E,
    is_prop: E,
    large: E,
    s: E,
    n_p: E,
    fvs: E,
    idx: E,
    j: E,
) -> Fact<10> {
    Fact(
        Bus::NpFields,
        [
            key[0].clone(),
            key[1].clone(),
            b,
            is_prop,
            large,
            s,
            n_p,
            fvs,
            idx,
            j,
        ],
    )
}

/// `NpAbsCtor(block:EA, first:N, cv:C, n_f:N, nf:E)`: J-ABS.
pub(crate) fn np_abs_ctor(key: &Key, cv: E, n_f: E, nf: E) -> Fact<5> {
    Fact(
        Bus::NpAbsCtor,
        [key[0].clone(), key[1].clone(), cv, n_f, nf],
    )
}

/// `NpRootTele(block:EA, first:N, t:N, j:N)`: J-RTELE for constructor `j` of member `t`.
pub(crate) fn np_root_tele(key: &Key, t: E, j: E) -> Fact<4> {
    Fact(Bus::NpRootTele, [key[0].clone(), key[1].clone(), t, j])
}

/// `NpRootWalk(block:EA, first:N, t:N)`: J-ROOT.walk for member `t`.
pub(crate) fn np_root_walk(key: &Key, t: E) -> Fact<3> {
    Fact(Bus::NpRootWalk, [key[0].clone(), key[1].clone(), t])
}

/// `NpRootOk(block:EA, first:N)`: `RootCertAt` (C26).
pub(crate) fn np_root_ok(key: &Key) -> Fact<2> {
    Fact(Bus::NpRootOk, [key[0].clone(), key[1].clone()])
}

/// `NpSeedOk(block:EA, first:N, c:N)`: `SeedCertAt` for class `c`'s seed (C27).
pub(crate) fn np_seed_ok(key: &Key, c: E) -> Fact<3> {
    Fact(Bus::NpSeedOk, [key[0].clone(), key[1].clone(), c])
}

/// `NpRow(block:EA, first:N, ctor:C, lvls:LA, ds:EA, ty:E)`: `RelaxedRows e` (RowSelectAt).
pub(crate) fn np_row(key: &Key, ctor: E, lvls: E, ds: E, ty: E) -> Fact<6> {
    Fact(
        Bus::NpRow,
        [key[0].clone(), key[1].clone(), ctor, lvls, ds, ty],
    )
}

/// `NpRowCls(block:EA, first:N, ctor:C, lvls:LA, ds:EA, ty:E, c:N)`: conjuncts (a)+(b) of row selection for classes `< c`.
pub(crate) fn np_row_cls(key: &Key, ctor: E, lvls: E, ds: E, ty: E, c: E) -> Fact<7> {
    Fact(
        Bus::NpRowCls,
        [key[0].clone(), key[1].clone(), ctor, lvls, ds, ty, c],
    )
}

/// `NpKeyMatch(block:EA, first:N, c:N, us:LA, ds:EA)`: `KeyMatch view p formerTys Ms[c] us ds`.
pub(crate) fn np_key_match(key: &Key, c: E, us: E, ds: E) -> Fact<5> {
    Fact(Bus::NpKeyMatch, [key[0].clone(), key[1].clone(), c, us, ds])
}

/// `NpPairs(block:EA, first:N, as_:EA, bs:EA, j:N)`: `PairsLit` over `drop j`.
pub(crate) fn np_pairs(key: &Key, as_: E, bs: E, j: E) -> Fact<5> {
    Fact(Bus::NpPairs, [key[0].clone(), key[1].clone(), as_, bs, j])
}

/// `NpPairLit(block:EA, first:N, a:E, b:E)`: `ParamPairLit`.
pub(crate) fn np_pair_lit(key: &Key, a: E, b: E) -> Fact<4> {
    Fact(Bus::NpPairLit, [key[0].clone(), key[1].clone(), a, b])
}

/// `NpAlias(block:EA, first:N, n:C, c:C)`: `AliasPair view N C`.
pub(crate) fn np_alias(key: &Key, n: E, c: E) -> Fact<4> {
    Fact(Bus::NpAlias, [key[0].clone(), key[1].clone(), n, c])
}

/// `NpRowRef(block:EA, first:N, c:N, j:N, ty:E)`: `RowRefAt p g rd c x x.tyN e`, `x = gen.ctors[c][j]`.
pub(crate) fn np_row_ref(key: &Key, c: E, j: E, ty: E) -> Fact<5> {
    Fact(Bus::NpRowRef, [key[0].clone(), key[1].clone(), c, j, ty])
}

/// `NpTeleRel(block:EA, first:N, c:N, j:N, i:N, a:E, b:E)`: `teleRelB (specsOf g x).drop i A B`.
pub(crate) fn np_tele_rel(key: &Key, c: E, j: E, i: E, a: E, b: E) -> Fact<7> {
    Fact(
        Bus::NpTeleRel,
        [key[0].clone(), key[1].clone(), c, j, i, a, b],
    )
}

/// `NpFieldRel(n:N, k:N, a:E, b:E)`: `fieldRelB n k A B = true`.
pub(crate) fn np_field_rel(n: E, k: E, a: E, b: E) -> Fact<4> {
    Fact(Bus::NpFieldRel, [n, k, a, b])
}

/// `NpCanonLeaf(d:N, n_f:N, ty:E, i:N, tele:N, bs:EA, l:E)`: `canonLeaf d nF T i tele = some (bs, l)`.
pub(crate) fn np_canon_leaf(d: E, n_f: E, ty: E, i: E, tele: E, bs: E, l: E) -> Fact<7> {
    Fact(Bus::NpCanonLeaf, [d, n_f, ty, i, tele, bs, l])
}

/// `NpRowMatch(block:EA, first:N, c:N, j:N, ty:E, i:N)`: `RowMatch` over fields `>= i`.
pub(crate) fn np_row_match(key: &Key, c: E, j: E, ty: E, i: E) -> Fact<6> {
    Fact(
        Bus::NpRowMatch,
        [key[0].clone(), key[1].clone(), c, j, ty, i],
    )
}

/// `NpKeyApart(block:EA, first:N, c:N, us:LA, ds:EA)`: `KeyApartAt … Ms[c] us ds`.
pub(crate) fn np_key_apart(key: &Key, c: E, us: E, ds: E) -> Fact<5> {
    Fact(Bus::NpKeyApart, [key[0].clone(), key[1].clone(), c, us, ds])
}

/// `NpParamsApart(block:EA, first:N, h:N, d:N, as_:EA, bs:EA, j:N)`: `ParamsApartAt` over `drop j`.
pub(crate) fn np_params_apart(key: &Key, h: E, d: E, as_: E, bs: E, j: E) -> Fact<7> {
    Fact(
        Bus::NpParamsApart,
        [key[0].clone(), key[1].clone(), h, d, as_, bs, j],
    )
}

/// `NpParamApart(block:EA, first:N, h:N, d:N, a:E, b:E)`: `ParamApartAt`.
pub(crate) fn np_param_apart(key: &Key, h: E, d: E, a: E, b: E) -> Fact<6> {
    Fact(
        Bus::NpParamApart,
        [key[0].clone(), key[1].clone(), h, d, a, b],
    )
}

/// `NpApart(block:EA, first:N, h:N, d:N, x:E, y:E)`: `ApartAt` (J-APART).
pub(crate) fn np_apart(key: &Key, h: E, d: E, x: E, y: E) -> Fact<6> {
    Fact(Bus::NpApart, [key[0].clone(), key[1].clone(), h, d, x, y])
}

/// `NpApartArgs(block:EA, first:N, h:N, d:N, as_:EA, bs:EA, j:N)`: `ApartArgsAt` over `drop j`.
pub(crate) fn np_apart_args(key: &Key, h: E, d: E, as_: E, bs: E, j: E) -> Fact<7> {
    Fact(
        Bus::NpApartArgs,
        [key[0].clone(), key[1].clone(), h, d, as_, bs, j],
    )
}

/// `NpApartPair(block:EA, first:N, d:N, x:E, y:E)`: `ApartPairAt`.
pub(crate) fn np_apart_pair(key: &Key, d: E, x: E, y: E) -> Fact<5> {
    Fact(Bus::NpApartPair, [key[0].clone(), key[1].clone(), d, x, y])
}

/// `NpApartHeads(block:EA, first:N, d:N, x:E, y:E)`: `ApartHeadsAt`.
pub(crate) fn np_apart_heads(key: &Key, d: E, x: E, y: E) -> Fact<5> {
    Fact(Bus::NpApartHeads, [key[0].clone(), key[1].clone(), d, x, y])
}

/// `NpHeadData(block:EA, first:N, d:N, x:E)`: `ApartHeadData`.
pub(crate) fn np_head_data(key: &Key, d: E, x: E) -> Fact<4> {
    Fact(Bus::NpHeadData, [key[0].clone(), key[1].clone(), d, x])
}

/// `NpDirect(x:E, y:E)`: `DirectApart x y`.
pub(crate) fn np_direct(x: E, y: E) -> Fact<2> {
    Fact(Bus::NpDirect, [x, y])
}

/// `NpApartInert(block:EA, first:N, x:E)`: `ApartInert stage2 x`.
pub(crate) fn np_apart_inert(key: &Key, x: E) -> Fact<3> {
    Fact(Bus::NpApartInert, [key[0].clone(), key[1].clone(), x])
}

/// `NpCRSlots(block:EA, first:N, n:N, mp:EA, d:N, e:E, s:N)`: `classReadSlots` returns `slots.drop s` (K61).
pub(crate) fn np_c_r_slots(key: &Key, n: E, mp: E, d: E, e: E, s: E) -> Fact<7> {
    Fact(
        Bus::NpCRSlots,
        [key[0].clone(), key[1].clone(), n, mp, d, e, s],
    )
}

/// `NpCRMinor(block:EA, first:N, mp:EA, d:N, dom:E, s:N)`: `classReadMinor np mp d dom = some slots[s]`.
pub(crate) fn np_c_r_minor(key: &Key, mp: E, d: E, dom: E, s: E) -> Fact<6> {
    Fact(
        Bus::NpCRMinor,
        [key[0].clone(), key[1].clone(), mp, d, dom, s],
    )
}

/// `NpCRIh(block:EA, first:N, mp:EA, d:N, fvs:EA, q:N, s:N, l:N)`: the `ihs` filterMap over `fvs.drop q` gives `NpIh(s, l..)`.
pub(crate) fn np_c_r_ih(key: &Key, mp: E, d: E, fvs: E, q: E, s: E, l: E) -> Fact<8> {
    Fact(
        Bus::NpCRIh,
        [key[0].clone(), key[1].clone(), mp, d, fvs, q, s, l],
    )
}

/// `NpCRead(block:EA, first:N)`: `classRead … = some w.read` (C20).
pub(crate) fn np_c_read(key: &Key) -> Fact<2> {
    Fact(Bus::NpCRead, [key[0].clone(), key[1].clone()])
}

/// `NpNPc(block:EA, first:N, i:C, n:N)`: `classNPcOf sh fe i = n` (K64).
pub(crate) fn np_n_pc(key: &Key, i: E, n: E) -> Fact<4> {
    Fact(Bus::NpNPc, [key[0].clone(), key[1].clone(), i, n])
}

/// `NpKeyOk(block:EA, first:N, c:N)`: `classKeyOf … = ok (classKeyCanon …)` (C21, K65).
pub(crate) fn np_key_ok(key: &Key, c: E) -> Fact<3> {
    Fact(Bus::NpKeyOk, [key[0].clone(), key[1].clone(), c])
}

/// `NpMajor(block:EA, first:N, c:N)`: `MajorLiteral …` and `pubMajor … = some Ms[c]` (C23a, J-MAJ).
pub(crate) fn np_major(key: &Key, c: E) -> Fact<3> {
    Fact(Bus::NpMajor, [key[0].clone(), key[1].clone(), c])
}

/// `NpPins(block:EA, first:N, c:N)`: `PinsAt … nP Ms[c]` (C23b).
pub(crate) fn np_pins(key: &Key, c: E) -> Fact<3> {
    Fact(Bus::NpPins, [key[0].clone(), key[1].clone(), c])
}

/// `NpMemCls(block:EA, first:N, t:N)`: class with `member = t+1` exists, consumed once (C24).
pub(crate) fn np_mem_cls(key: &Key, t: E) -> Fact<3> {
    Fact(Bus::NpMemCls, [key[0].clone(), key[1].clone(), t])
}

/// `NpClasses(block:EA, first:N)`: C20–C24 hold.
pub(crate) fn np_classes(key: &Key) -> Fact<2> {
    Fact(Bus::NpClasses, [key[0].clone(), key[1].clone()])
}

/// `NpMinorScan(block:EA, first:N, c:N, ctor:C, s:N, hits:N, at:N)`: scan of `rd.slots.take s` has `hits` matches for `(c, ctor)`, the last at `at`.
pub(crate) fn np_minor_scan(key: &Key, c: E, ctor: E, s: E, hits: E, at: E) -> Fact<7> {
    Fact(
        Bus::NpMinorScan,
        [key[0].clone(), key[1].clone(), c, ctor, s, hits, at],
    )
}

/// `NpMinorSlot(block:EA, first:N, c:N, ctor:C, s:N)`: `classMinorSlot rd c C = ok (s, ihs_s)` (K77).
pub(crate) fn np_minor_slot(key: &Key, c: E, ctor: E, s: E) -> Fact<5> {
    Fact(
        Bus::NpMinorSlot,
        [key[0].clone(), key[1].clone(), c, ctor, s],
    )
}

/// `NpFieldsOf(block:EA, first:N, c:N, j:N, i:N, fvs:EA)`: `classFieldsOf p C ihs i (fvs.drop i) = ok (kinds.drop i)` (K78).
pub(crate) fn np_fields_of(key: &Key, c: E, j: E, i: E, fvs: E) -> Fact<6> {
    Fact(
        Bus::NpFieldsOf,
        [key[0].clone(), key[1].clone(), c, j, i, fvs],
    )
}

/// `NpCtorGen(block:EA, first:N, c:N, j:N)`: `pubCtorWith … = some gen.ctors[c][j]`.
pub(crate) fn np_ctor_gen(key: &Key, c: E, j: E) -> Fact<4> {
    Fact(Bus::NpCtorGen, [key[0].clone(), key[1].clone(), c, j])
}

/// `NpFormerTy(block:EA, first:N, c:N)`: `pubFormerTy fe p Ms[c] = some formerTy_c`.
pub(crate) fn np_former_ty(key: &Key, c: E) -> Fact<3> {
    Fact(Bus::NpFormerTy, [key[0].clone(), key[1].clone(), c])
}

/// `NpMajorAt(block:EA, first:N, c:N, d:N, ifs:EA, maj:E)`: `ClassGen.major g c d = some (ifs, maj)` (K70).
pub(crate) fn np_major_at(key: &Key, c: E, d: E, ifs: E, maj: E) -> Fact<6> {
    Fact(
        Bus::NpMajorAt,
        [key[0].clone(), key[1].clone(), c, d, ifs, maj],
    )
}

/// `NpMotiveTy(block:EA, first:N, c:N, d:N, out:E)`: K71.
pub(crate) fn np_motive_ty(key: &Key, c: E, d: E, out: E) -> Fact<5> {
    Fact(Bus::NpMotiveTy, [key[0].clone(), key[1].clone(), c, d, out])
}

/// `NpIhParts(block:EA, first:N, t:N, tele:N, w:E, d:N, xs:EA, idx:EA)`: K72.
pub(crate) fn np_ih_parts(key: &Key, t: E, tele: E, w: E, d: E, xs: E, idx: E) -> Fact<8> {
    Fact(
        Bus::NpIhParts,
        [key[0].clone(), key[1].clone(), t, tele, w, d, xs, idx],
    )
}

/// `NpMinorTy(block:EA, first:N, c:N, j:N, d:N, out:E)`: K73.
pub(crate) fn np_minor_ty(key: &Key, c: E, j: E, d: E, out: E) -> Fact<6> {
    Fact(
        Bus::NpMinorTy,
        [key[0].clone(), key[1].clone(), c, j, d, out],
    )
}

/// `NpMinorIhs(block:EA, first:N, c:N, j:N, d:N, l:N, acc:EA)`: the IH list of K73 over the first `l` recursive fields.
pub(crate) fn np_minor_ihs(key: &Key, c: E, j: E, d: E, l: E, acc: E) -> Fact<7> {
    Fact(
        Bus::NpMinorIhs,
        [key[0].clone(), key[1].clone(), c, j, d, l, acc],
    )
}

/// `NpPreOk(block:EA, first:N, s:N)`: `prefixBinders` entry `nP+s` = `NpPre(nP+s)` (K74).
pub(crate) fn np_pre_ok(key: &Key, s: E) -> Fact<3> {
    Fact(Bus::NpPreOk, [key[0].clone(), key[1].clone(), s])
}

/// `NpGenRecTy(block:EA, first:N, c:N, t:E)`: `classGenRecTy g c = some t` (K75).
pub(crate) fn np_gen_rec_ty(key: &Key, c: E, t: E) -> Fact<4> {
    Fact(Bus::NpGenRecTy, [key[0].clone(), key[1].clone(), c, t])
}

/// `NpRecOf(block:EA, first:N, t:N, name:C)`: `classRecOf recCls cvGs t = some name` (K79).
pub(crate) fn np_rec_of(key: &Key, t: E, name: E) -> Fact<4> {
    Fact(Bus::NpRecOf, [key[0].clone(), key[1].clone(), t, name])
}

/// `NpGenRule(block:EA, first:N, c:N, j:N, rlvls:LA, out:E)`: `classGenRule g recOf rlvls c x_j = some out` (K76).
pub(crate) fn np_gen_rule(key: &Key, c: E, j: E, rlvls: E, out: E) -> Fact<6> {
    Fact(
        Bus::NpGenRule,
        [key[0].clone(), key[1].clone(), c, j, rlvls, out],
    )
}

/// `NpRuleIhs(block:EA, first:N, c:N, j:N, i:N, acc:EA)`: the IH call list of K76 over fields `< i`.
pub(crate) fn np_rule_ihs(key: &Key, c: E, j: E, i: E, acc: E) -> Fact<6> {
    Fact(
        Bus::NpRuleIhs,
        [key[0].clone(), key[1].clone(), c, j, i, acc],
    )
}

/// `NpGen(block:EA, first:N)`: `pubGenWithData … = some w.gen` (C28) and C31–C34.
pub(crate) fn np_gen(key: &Key) -> Fact<2> {
    Fact(Bus::NpGen, [key[0].clone(), key[1].clone()])
}

/// `NpRecOk(block:EA, first:N, r:N)`: C37, C38, C40, C41, C42, C44 for recursor `r`.
pub(crate) fn np_rec_ok(key: &Key, r: E) -> Fact<3> {
    Fact(Bus::NpRecOk, [key[0].clone(), key[1].clone(), r])
}

/// `NpRuleOk(block:EA, first:N, r:N, j:N)`: C39, C43, C45 for rule `j` of recursor `r`.
pub(crate) fn np_rule_ok(key: &Key, r: E, j: E) -> Fact<4> {
    Fact(Bus::NpRuleOk, [key[0].clone(), key[1].clone(), r, j])
}

/// `NpRecTy(block:EA, first:N, r:N)`: `RecTypeAt …` (J-RECTY).
pub(crate) fn np_rec_ty(key: &Key, r: E) -> Fact<3> {
    Fact(Bus::NpRecTy, [key[0].clone(), key[1].clone(), r])
}

/// `NpRecTyDom(block:EA, first:N, r:N, j:N)`: J-RECTY.6 domains `< j`.
pub(crate) fn np_rec_ty_dom(key: &Key, r: E, j: E) -> Fact<4> {
    Fact(Bus::NpRecTyDom, [key[0].clone(), key[1].clone(), r, j])
}

/// `NpRuleAgree(block:EA, first:N, r:N, j:N)`: J-RULE.
pub(crate) fn np_rule_agree(key: &Key, r: E, j: E) -> Fact<4> {
    Fact(Bus::NpRuleAgree, [key[0].clone(), key[1].clone(), r, j])
}

/// `NpNestedOk(block:EA, first:N, r:N)`: `streamNestedOk … = true` (K83, C42).
pub(crate) fn np_nested_ok(key: &Key, r: E) -> Fact<3> {
    Fact(Bus::NpNestedOk, [key[0].clone(), key[1].clone(), r])
}

/// `NpRecsDone(block:EA, first:N)`: every `NpRecOk` and every `NpRuleOk`.
pub(crate) fn np_recs_done(key: &Key) -> Fact<2> {
    Fact(Bus::NpRecsDone, [key[0].clone(), key[1].clone()])
}

/// `NpFire(block:EA, first:N, r:N, nested:N, lvls:LA, pins:EA)`: `recFire sh rc_r` is `plain` (`nested = 0`) or `nested lvls pins` (K85).
pub(crate) fn np_fire(key: &Key, r: E, nested: E, lvls: E, pins: E) -> Fact<6> {
    Fact(
        Bus::NpFire,
        [key[0].clone(), key[1].clone(), r, nested, lvls, pins],
    )
}

/// `NpIotaFrame(block:EA, first:N, r:N, pre:EA, doms:EA, body:E, u:L)`: `iotaFrame cv mI rP = some (pre, doms, body, u)` (K91).
pub(crate) fn np_iota_frame(key: &Key, r: E, pre: E, doms: E, body: E, u: E) -> Fact<7> {
    Fact(
        Bus::NpIotaFrame,
        [key[0].clone(), key[1].clone(), r, pre, doms, body, u],
    )
}

/// `NpMinors(block:EA, first:N, r:N, mot:N, q:N, acc:EA)`: `minorsOf pre mot` below position `q` (K92).
pub(crate) fn np_minors(key: &Key, r: E, mot: E, q: E, acc: E) -> Fact<6> {
    Fact(
        Bus::NpMinors,
        [key[0].clone(), key[1].clone(), r, mot, q, acc],
    )
}

/// `NpPartsOf(block:EA, first:N, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA)`: `iotaPartsOf … = some ⟨fd, idx, us, params⟩` (K93).
pub(crate) fn np_parts_of(key: &Key, r: E, i: E, fd: E, idx: E, us: E, params: E) -> Fact<8> {
    Fact(
        Bus::NpPartsOf,
        [key[0].clone(), key[1].clone(), r, i, fd, idx, us, params],
    )
}

/// `NpPartsAt(block:EA, first:N, r:N, i:N, fd:EA, idx:EA, us:LA, params:EA)`: `iotaPartsAt … = some …` (K95).
pub(crate) fn np_parts_at(key: &Key, r: E, i: E, fd: E, idx: E, us: E, params: E) -> Fact<8> {
    Fact(
        Bus::NpPartsAt,
        [key[0].clone(), key[1].clone(), r, i, fd, idx, us, params],
    )
}

/// `NpLvlEqL(block:EA, first:N, as_:EA, bs:EA, j:N)`: `listRel lvlEq` over `drop j`.
pub(crate) fn np_lvl_eq_l(key: &Key, as_: E, bs: E, j: E) -> Fact<5> {
    Fact(Bus::NpLvlEqL, [key[0].clone(), key[1].clone(), as_, bs, j])
}

/// `NpAnnEq(block:EA, first:N, h:N, s:E, c:E)`: `AnnotationEqAt annotations s c`.
pub(crate) fn np_ann_eq(key: &Key, h: E, s: E, c: E) -> Fact<5> {
    Fact(Bus::NpAnnEq, [key[0].clone(), key[1].clone(), h, s, c])
}

/// `NpAnnL(block:EA, first:N, as_:EA, bs:EA, j:N)`: `AnnotationListAt` over `drop j`.
pub(crate) fn np_ann_l(key: &Key, as_: E, bs: E, j: E) -> Fact<5> {
    Fact(Bus::NpAnnL, [key[0].clone(), key[1].clone(), as_, bs, j])
}

/// `NpIota(block:EA, first:N, r:N, i:N)`: `RulePartsAt …` for rule `i` of recursor `r` (C48).
pub(crate) fn np_iota(key: &Key, r: E, i: E) -> Fact<4> {
    Fact(Bus::NpIota, [key[0].clone(), key[1].clone(), r, i])
}

/// `NpTables(block:EA, first:N, t:N, i:N)`: `blockTables sh (members.drop t)` gives `w.tables.drop i` (K89).
pub(crate) fn np_tables(key: &Key, t: E, i: E) -> Fact<4> {
    Fact(Bus::NpTables, [key[0].clone(), key[1].clone(), t, i])
}

/// `NpProjBodies(block:EA, first:N, struct_c:C, vs:EA, k:N, i:N, rest:E, tb:N)`: `structProjBodiesGo T vs k i rest` gives the bodies of table `tb` from `i` (K90).
pub(crate) fn np_proj_bodies(key: &Key, struct_c: E, vs: E, k: E, i: E, rest: E, tb: E) -> Fact<8> {
    Fact(
        Bus::NpProjBodies,
        [key[0].clone(), key[1].clone(), struct_c, vs, k, i, rest, tb],
    )
}

/// `NpProj(block:EA, first:N, tb:N)`: `ProjectionAt before.1 ctorView w.tables[tb]` (C47).
pub(crate) fn np_proj(key: &Key, tb: E) -> Fact<3> {
    Fact(Bus::NpProj, [key[0].clone(), key[1].clone(), tb])
}

/// `NpProjBody(block:EA, first:N, tb:N, i:N)`: the body conjuncts for bodies `< i`.
pub(crate) fn np_proj_body(key: &Key, tb: E, i: E) -> Fact<4> {
    Fact(Bus::NpProjBody, [key[0].clone(), key[1].clone(), tb, i])
}

/// `NpRes(block:EA, first:N, lvl:N, e:E)`: `ResolvesAt before.1 (view at lvl) e` (J-RES).
pub(crate) fn np_res(key: &Key, lvl: E, e: E) -> Fact<4> {
    Fact(Bus::NpRes, [key[0].clone(), key[1].clone(), lvl, e])
}

/// `NpTablesDone(block:EA, first:N)`: C46 and every C47.
pub(crate) fn np_tables_done(key: &Key) -> Fact<2> {
    Fact(Bus::NpTablesDone, [key[0].clone(), key[1].clone()])
}

/// `NpMemOk(block:EA, first:N, t:N)`: C8, C11, C14, C15, C17, C18 for member `t`.
pub(crate) fn np_mem_ok(key: &Key, t: E) -> Fact<3> {
    Fact(Bus::NpMemOk, [key[0].clone(), key[1].clone(), t])
}

/// `NpCtorOk(block:EA, first:N, t:N, j:N)`: C10, C19 and the C9 contribution for constructor `j` of member `t`.
pub(crate) fn np_ctor_ok(key: &Key, t: E, j: E) -> Fact<4> {
    Fact(Bus::NpCtorOk, [key[0].clone(), key[1].clone(), t, j])
}

/// `NpCtorFields(block:EA, first:N, t:N, j:N, k:N)`: J-CTOR.3's `FieldsAt` over fields `< k`.
pub(crate) fn np_ctor_fields(key: &Key, t: E, j: E, k: E) -> Fact<5> {
    Fact(Bus::NpCtorFields, [key[0].clone(), key[1].clone(), t, j, k])
}

/// `NpRecFlag(block:EA, first:N, t:N, j:N, acc:N)`: OR of `syntacticRecursive` over constructors before `(t, j)` (C9).
pub(crate) fn np_rec_flag(key: &Key, t: E, j: E, acc: E) -> Fact<5> {
    Fact(Bus::NpRecFlag, [key[0].clone(), key[1].clone(), t, j, acc])
}

/// `NpOk(block:EA, first:N, g:N)`: premise group `g` done.
pub(crate) fn np_ok(key: &Key, g: E) -> Fact<3> {
    Fact(Bus::NpOk, [key[0].clone(), key[1].clone(), g])
}

/// `NpCertified(block:EA, first:N)`: the RelaxedCertificate holds (P6).
pub(crate) fn np_certified(key: &Key) -> Fact<2> {
    Fact(Bus::NpCertified, [key[0].clone(), key[1].clone()])
}

/// `NpStep(block:EA, first:N, tab:N, p0:N, p1:N, i:N, s0:N, s1:N, s2:N)`: generic counted-chain position; `tab = 16 * family + code`, the family's file defines `p*` and `s*`.
pub(crate) fn np_step(key: &Key, tab: E, p0: E, p1: E, i: E, s0: E, s1: E, s2: E) -> Fact<9> {
    Fact(
        Bus::NpStep,
        [key[0].clone(), key[1].clone(), tab, p0, p1, i, s0, s1, s2],
    )
}

/// Every bus of the contract, restored seal buses first.
pub const DECLS: &[Decl] = &[
    Decl {
        bus: Bus::BlockType,
        name: "BlockType",
        family: "seal",
        fields: &[
            ("root", Ty::D),
            ("u", Ty::N),
            ("np", Ty::N),
            ("count", Ty::N),
            ("i", Ty::N),
            ("ind", Ty::C),
        ],
    },
    Decl {
        bus: Bus::NestedCtorSpec,
        name: "NestedCtorSpec",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("i", Ty::N),
            ("offset", Ty::N),
            ("nctors", Ty::N),
            ("j", Ty::N),
            ("chain", Ty::D),
            ("ax", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NestedBlockSpec,
        name: "NestedBlockSpec",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("i", Ty::N),
            ("offset", Ty::N),
            ("chain", Ty::D),
            ("ax", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NestedRoot,
        name: "NestedRoot",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("chain", Ty::D),
            ("ax", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NestedOuter,
        name: "NestedOuter",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("ax", Ty::N),
            ("root", Ty::D),
            ("q", Ty::N),
            ("i", Ty::N),
            ("offset", Ty::N),
            ("total", Ty::N),
            ("spec", Ty::D),
        ],
    },
    Decl {
        bus: Bus::NestedInner,
        name: "NestedInner",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("ax", Ty::N),
            ("root", Ty::D),
            ("q", Ty::N),
            ("i", Ty::N),
            ("j", Ty::N),
            ("offset", Ty::N),
            ("rules", Ty::D),
        ],
    },
    Decl {
        bus: Bus::NpInst1,
        name: "NpInst1",
        family: "shift",
        fields: &[("e", Ty::E), ("v", Ty::E), ("d", Ty::N), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpInstL,
        name: "NpInstL",
        family: "shift",
        fields: &[("e", Ty::E), ("vs", Ty::EA), ("d", Ty::N), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpLift,
        name: "NpLift",
        family: "shift",
        fields: &[("e", Ty::E), ("n", Ty::N), ("c", Ty::N), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpInstLift,
        name: "NpInstLift",
        family: "shift",
        fields: &[("e", Ty::E), ("vs", Ty::EA), ("d", Ty::N), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpDrop,
        name: "NpDrop",
        family: "shift",
        fields: &[("e", Ty::E), ("n", Ty::N), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpAbs1,
        name: "NpAbs1",
        family: "shift",
        fields: &[("e", Ty::E), ("i", Ty::N), ("k", Ty::N), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpAbsPre,
        name: "NpAbsPre",
        family: "shift",
        fields: &[("n", Ty::N), ("c", Ty::N), ("e", Ty::E), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpCloseT,
        name: "NpCloseT",
        family: "shift",
        fields: &[
            ("ds", Ty::EA),
            ("j", Ty::N),
            ("i", Ty::N),
            ("body", Ty::E),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpCloseL,
        name: "NpCloseL",
        family: "shift",
        fields: &[
            ("ds", Ty::EA),
            ("j", Ty::N),
            ("i", Ty::N),
            ("body", Ty::E),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpLInst,
        name: "NpLInst",
        family: "shift",
        fields: &[("e", Ty::E), ("us", Ty::LA), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpRepF,
        name: "NpRepF",
        family: "apps",
        fields: &[("e", Ty::E), ("f", Ty::EA), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpErase,
        name: "NpErase",
        family: "apps",
        fields: &[("e", Ty::E), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpPhApp,
        name: "NpPhApp",
        family: "apps",
        fields: &[
            ("e", Ty::E),
            ("b", Ty::N),
            ("n", Ty::N),
            ("ok", Ty::N),
            ("c", Ty::C),
            ("us", Ty::LA),
        ],
    },
    Decl {
        bus: Bus::NpRepApps,
        name: "NpRepApps",
        family: "apps",
        fields: &[
            ("e", Ty::E),
            ("names", Ty::EA),
            ("us", Ty::LA),
            ("b", Ty::N),
            ("n", Ty::N),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRepConst,
        name: "NpRepConst",
        family: "apps",
        fields: &[
            ("e", Ty::E),
            ("names", Ty::EA),
            ("us", Ty::LA),
            ("holes", Ty::EA),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpOcc,
        name: "NpOcc",
        family: "occur",
        fields: &[
            ("e", Ty::E),
            ("names", Ty::EA),
            ("lo", Ty::N),
            ("hi", Ty::N),
            ("bit", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpMent,
        name: "NpMent",
        family: "occur",
        fields: &[("e", Ty::E), ("slots", Ty::EA), ("bit", Ty::N)],
    },
    Decl {
        bus: Bus::NpPiDomMent,
        name: "NpPiDomMent",
        family: "occur",
        fields: &[("e", Ty::E), ("slots", Ty::EA), ("bit", Ty::N)],
    },
    Decl {
        bus: Bus::NpPiDomsOcc,
        name: "NpPiDomsOcc",
        family: "occur",
        fields: &[
            ("e", Ty::E),
            ("names", Ty::EA),
            ("lo", Ty::N),
            ("hi", Ty::N),
            ("n", Ty::N),
            ("bit", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpBOcc,
        name: "NpBOcc",
        family: "occur",
        fields: &[("e", Ty::E), ("i", Ty::N), ("bit", Ty::N)],
    },
    Decl {
        bus: Bus::NpDepth,
        name: "NpDepth",
        family: "occur",
        fields: &[("e", Ty::E), ("n", Ty::N)],
    },
    Decl {
        bus: Bus::NpWsc,
        name: "NpWsc",
        family: "occur",
        fields: &[("e", Ty::E), ("d", Ty::N)],
    },
    Decl {
        bus: Bus::NpLpLow,
        name: "NpLpLow",
        family: "occur",
        fields: &[("x", Ty::E), ("lo", Ty::N)],
    },
    Decl {
        bus: Bus::NpLvLow,
        name: "NpLvLow",
        family: "occur",
        fields: &[("l", Ty::L), ("lo", Ty::N)],
    },
    Decl {
        bus: Bus::NpLvLowA,
        name: "NpLvLowA",
        family: "occur",
        fields: &[("us", Ty::LA), ("lo", Ty::N)],
    },
    Decl {
        bus: Bus::NpTake,
        name: "NpTake",
        family: "tele",
        fields: &[("xs", Ty::EA), ("m", Ty::N), ("p", Ty::EA)],
    },
    Decl {
        bus: Bus::NpStrip,
        name: "NpStrip",
        family: "tele",
        fields: &[("e", Ty::E), ("n", Ty::N), ("ds", Ty::EA), ("body", Ty::E)],
    },
    Decl {
        bus: Bus::NpStripL,
        name: "NpStripL",
        family: "tele",
        fields: &[("e", Ty::E), ("n", Ty::N), ("ds", Ty::EA), ("body", Ty::E)],
    },
    Decl {
        bus: Bus::NpPiAll,
        name: "NpPiAll",
        family: "tele",
        fields: &[("e", Ty::E), ("n", Ty::N), ("ds", Ty::EA), ("res", Ty::E)],
    },
    Decl {
        bus: Bus::NpOpen,
        name: "NpOpen",
        family: "tele",
        fields: &[
            ("e", Ty::E),
            ("n", Ty::N),
            ("i", Ty::N),
            ("fvs", Ty::EA),
            ("body", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpInstPis,
        name: "NpInstPis",
        family: "tele",
        fields: &[("as_", Ty::EA), ("e", Ty::E), ("out", Ty::E)],
    },
    Decl {
        bus: Bus::NpPiDomsWith,
        name: "NpPiDomsWith",
        family: "tele",
        fields: &[
            ("xs", Ty::EA),
            ("e", Ty::E),
            ("ds", Ty::EA),
            ("rest", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpBvarSeq,
        name: "NpBvarSeq",
        family: "tele",
        fields: &[("xs", Ty::EA), ("top", Ty::N)],
    },
    Decl {
        bus: Bus::NpLSubst,
        name: "NpLSubst",
        family: "level",
        fields: &[("l", Ty::L), ("us", Ty::LA), ("out", Ty::L)],
    },
    Decl {
        bus: Bus::NpLSubstA,
        name: "NpLSubstA",
        family: "level",
        fields: &[("vs", Ty::LA), ("us", Ty::LA), ("out", Ty::LA)],
    },
    Decl {
        bus: Bus::ClComb,
        name: "ClComb",
        family: "level",
        fields: &[("a", Ty::L), ("b", Ty::L), ("out", Ty::L)],
    },
    Decl {
        bus: Bus::ClSimp,
        name: "ClSimp",
        family: "level",
        fields: &[("l", Ty::L), ("out", Ty::L)],
    },
    Decl {
        bus: Bus::ClLeq,
        name: "ClLeq",
        family: "level",
        fields: &[
            ("f", Ty::N),
            ("l", Ty::L),
            ("r", Ty::L),
            ("diff", Ty::N),
            ("res", Ty::N),
        ],
    },
    Decl {
        bus: Bus::ClLeqTop,
        name: "ClLeqTop",
        family: "level",
        fields: &[("l", Ty::L), ("r", Ty::L), ("res", Ty::N)],
    },
    Decl {
        bus: Bus::ClEq,
        name: "ClEq",
        family: "level",
        fields: &[("l", Ty::L), ("r", Ty::L), ("res", Ty::N)],
    },
    Decl {
        bus: Bus::ClEqL,
        name: "ClEqL",
        family: "level",
        fields: &[("us", Ty::LA), ("vs", Ty::LA), ("res", Ty::N)],
    },
    Decl {
        bus: Bus::ClNever,
        name: "ClNever",
        family: "level",
        fields: &[("l", Ty::L), ("bit", Ty::N)],
    },
    Decl {
        bus: Bus::NpLvlEq,
        name: "NpLvlEq",
        family: "level",
        fields: &[("a", Ty::E), ("b", Ty::E)],
    },
    Decl {
        bus: Bus::NpHdr,
        name: "NpHdr",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("q", Ty::N),
            ("nu", Ty::N),
            ("n_p", Ty::N),
            ("large", Ty::N),
            ("k", Ty::N),
            ("n_recs", Ty::N),
            ("n_aux", Ty::N),
            ("n_slots", Ty::N),
            ("rec_prefix", Ty::N),
            ("sort", Ty::L),
            ("is_prop", Ty::N),
            ("recursive", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpHdrA,
        name: "NpHdrA",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("params", Ty::EA),
            ("holes", Ty::EA),
            ("phs", Ty::EA),
            ("chs", Ty::EA),
            ("id_lv", Ty::LA),
            ("sh_lv", Ty::LA),
            ("rec_lv", Ty::LA),
            ("elim", Ty::L),
            ("names", Ty::EA),
            ("recs", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpChain,
        name: "NpChain",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("tab", Ty::N),
            ("parent", Ty::N),
            ("i", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpMem,
        name: "NpMem",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("slot", Ty::C),
            ("n_idx", Ty::N),
            ("n_ctors", Ty::N),
            ("ty", Ty::E),
            ("ty_r", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpCtorE,
        name: "NpCtorE",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("j", Ty::N),
            ("slot", Ty::C),
            ("n_f", Ty::N),
            ("ty", Ty::E),
            ("ty_r", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRecE,
        name: "NpRecE",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("slot", Ty::C),
            ("n_idx", Ty::N),
            ("tgt", Ty::N),
            ("n_rules", Ty::N),
            ("ty", Ty::E),
            ("cls", Ty::N),
            ("gty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRuleE,
        name: "NpRuleE",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("j", Ty::N),
            ("ctor", Ty::C),
            ("nf", Ty::N),
            ("rhs", Ty::E),
            ("gen", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpSlot,
        name: "NpSlot",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("s", Ty::N),
            ("motive", Ty::N),
            ("ind", Ty::C),
            ("lvls", Ty::LA),
            ("ds", Ty::EA),
            ("cls", Ty::N),
            ("ctor", Ty::C),
            ("n_ihs", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpIh,
        name: "NpIh",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("s", Ty::N),
            ("l", Ty::N),
            ("field", Ty::N),
            ("cls", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpCls,
        name: "NpCls",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("ind", Ty::C),
            ("lvls", Ty::LA),
            ("ds", Ty::EA),
            ("n_pc", Ty::N),
            ("n_idx", Ty::N),
            ("member", Ty::N),
            ("n_ctors", Ty::N),
            ("former_ty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpClsCtor,
        name: "NpClsCtor",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("slot", Ty::C),
            ("n_f", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpGenCtor,
        name: "NpGenCtor",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("slot", Ty::C),
            ("n_f", Ty::N),
            ("ty_d", Ty::E),
            ("ty_n", Ty::E),
            ("n_kinds", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpKind,
        name: "NpKind",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("i", Ty::N),
            ("code", Ty::N),
            ("t", Ty::N),
            ("tele", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpPre,
        name: "NpPre",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("i", Ty::N),
            ("binder", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpTbl,
        name: "NpTbl",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("member", Ty::N),
            ("struct_c", Ty::C),
            ("ctor", Ty::C),
            ("n_fields", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpTblBody,
        name: "NpTblBody",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("i", Ty::N),
            ("body", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpAux,
        name: "NpAux",
        family: "header",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("a", Ty::N),
            ("m", Ty::C),
            ("g_np", Ty::N),
            ("g_block", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpViewAny,
        name: "NpViewAny",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("lvl", Ty::N),
            ("c", Ty::C),
            ("arity", Ty::N),
            ("ty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpViewInd,
        name: "NpViewInd",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("lvl", Ty::N),
            ("c", Ty::C),
            ("arity", Ty::N),
            ("ty", Ty::E),
            ("nparams", Ty::N),
            ("n_idx", Ty::N),
            ("all", Ty::EA),
            ("ctors", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpViewCtor,
        name: "NpViewCtor",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("lvl", Ty::N),
            ("c", Ty::C),
            ("arity", Ty::N),
            ("ty", Ty::E),
            ("np", Ty::N),
            ("nf", Ty::N),
            ("parent", Ty::C),
        ],
    },
    Decl {
        bus: Bus::NpViewDefn,
        name: "NpViewDefn",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("lvl", Ty::N),
            ("c", Ty::C),
            ("arity", Ty::N),
            ("ty", Ty::E),
            ("value", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpFCtor,
        name: "NpFCtor",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("k", Ty::C),
            ("arity", Ty::N),
            ("ty", Ty::E),
            ("np", Ty::N),
            ("nf", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpStage,
        name: "NpStage",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("s", Ty::N),
            ("c", Ty::C),
            ("fam", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpLit,
        name: "NpLit",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("str_", Ty::N),
            ("slot", Ty::C),
        ],
    },
    Decl {
        bus: Bus::NpKindOf,
        name: "NpKindOf",
        family: "view",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::C),
            ("code", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpInfer,
        name: "NpInfer",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("e", Ty::E),
            ("ty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpSpine,
        name: "NpSpine",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("ty", Ty::E),
            ("args", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpHR,
        name: "NpHR",
        family: "infer",
        fields: &[("h", Ty::N), ("e", Ty::E), ("e2", Ty::E)],
    },
    Decl {
        bus: Bus::NpInert,
        name: "NpInert",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("s", Ty::N),
            ("ps", Ty::N),
            ("e", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpHN,
        name: "NpHN",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("s", Ty::N),
            ("ps", Ty::N),
            ("h", Ty::N),
            ("e", Ty::E),
            ("nf", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRigid,
        name: "NpRigid",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("s", Ty::N),
            ("ps", Ty::N),
            ("e", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpDef,
        name: "NpDef",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("n", Ty::N),
            ("e", Ty::E),
            ("nf", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpNorm,
        name: "NpNorm",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("e", Ty::E),
            ("nf", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpNonProof,
        name: "NpNonProof",
        family: "infer",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("e", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpEndsSort,
        name: "NpEndsSort",
        family: "infer",
        fields: &[("e", Ty::E)],
    },
    Decl {
        bus: Bus::NpCmp,
        name: "NpCmp",
        family: "compare",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("fuel", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpTele,
        name: "NpTele",
        family: "compare",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("fuel", Ty::N),
            ("d", Ty::N),
            ("fvs", Ty::EA),
            ("a", Ty::E),
            ("x", Ty::E),
            ("a2", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpScalar,
        name: "NpScalar",
        family: "compare",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpLS,
        name: "NpLS",
        family: "compare",
        fields: &[("x", Ty::E), ("y", Ty::E)],
    },
    Decl {
        bus: Bus::NpCmpAt,
        name: "NpCmpAt",
        family: "compare",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpStream,
        name: "NpStream",
        family: "compare",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpLamTele,
        name: "NpLamTele",
        family: "compare",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("h", Ty::N),
            ("n", Ty::N),
            ("d", Ty::N),
            ("fvs", Ty::EA),
            ("t1", Ty::E),
            ("x", Ty::E),
            ("t2", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpWalkField,
        name: "NpWalkField",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("n", Ty::N),
            ("act", Ty::EA),
            ("p_k", Ty::EA),
            ("p_h", Ty::EA),
            ("p_b", Ty::EA),
            ("dep", Ty::N),
            ("kb", Ty::N),
            ("e", Ty::E),
            ("code", Ty::N),
            ("nf", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpWalkTele,
        name: "NpWalkTele",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("n", Ty::N),
            ("act", Ty::EA),
            ("p_k", Ty::EA),
            ("p_h", Ty::EA),
            ("p_b", Ty::EA),
            ("base", Ty::N),
            ("n_f", Ty::N),
            ("j", Ty::N),
            ("cur", Ty::E),
            ("ks", Ty::EA),
            ("nds", Ty::EA),
            ("res", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpWalkCtors,
        name: "NpWalkCtors",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("n", Ty::N),
            ("act", Ty::EA),
            ("p_k", Ty::EA),
            ("p_h", Ty::EA),
            ("p_b", Ty::EA),
            ("hi", Ty::N),
            ("us", Ty::LA),
            ("ds", Ty::EA),
            ("names", Ty::EA),
            ("holes", Ty::EA),
            ("cs", Ty::EA),
            ("from", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpWalkFrame,
        name: "NpWalkFrame",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("n", Ty::N),
            ("act", Ty::EA),
            ("p_k", Ty::EA),
            ("p_h", Ty::EA),
            ("p_b", Ty::EA),
            ("us", Ty::LA),
            ("ds", Ty::EA),
            ("g_n", Ty::EA),
            ("g_t", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpNotIn,
        name: "NpNotIn",
        family: "walk",
        fields: &[("key", Ty::E), ("act", Ty::EA)],
    },
    Decl {
        bus: Bus::NpSite,
        name: "NpSite",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("fuel", Ty::N),
            ("depth", Ty::N),
            ("e", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpSitesOk,
        name: "NpSitesOk",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpInstLit,
        name: "NpInstLit",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("hi", Ty::N),
            ("c", Ty::C),
            ("us", Ty::LA),
            ("ds", Ty::EA),
            ("n_i", Ty::N),
            ("cty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpKeyAt,
        name: "NpKeyAt",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("d", Ty::N),
            ("c", Ty::C),
            ("us", Ty::LA),
            ("ds", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpCtorEntry,
        name: "NpCtorEntry",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("container", Ty::C),
            ("k", Ty::C),
            ("ok", Ty::N),
            ("n_pc", Ty::N),
            ("n_f", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpContainer,
        name: "NpContainer",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("container", Ty::C),
            ("i", Ty::N),
            ("acc", Ty::EA),
            ("n_pc", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpGroupCtors,
        name: "NpGroupCtors",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("n_pc", Ty::N),
            ("names", Ty::EA),
            ("i", Ty::N),
            ("acc", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpFrameMates,
        name: "NpFrameMates",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("container", Ty::C),
            ("i", Ty::N),
            ("acc", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpCrest,
        name: "NpCrest",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("names", Ty::EA),
            ("us", Ty::LA),
            ("ds", Ty::EA),
            ("holes", Ty::EA),
            ("cty", Ty::E),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpImgArr,
        name: "NpImgArr",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("p_k", Ty::EA),
            ("p_h", Ty::EA),
            ("p_b", Ty::EA),
            ("i", Ty::N),
            ("arr", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpCtorNf,
        name: "NpCtorNf",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("p_k", Ty::EA),
            ("p_h", Ty::EA),
            ("p_b", Ty::EA),
            ("hi", Ty::N),
            ("us", Ty::LA),
            ("ds", Ty::EA),
            ("cv", Ty::C),
            ("nds", Ty::EA),
            ("cur", Ty::E),
            ("rds", Ty::EA),
            ("rty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpUniform,
        name: "NpUniform",
        family: "walk",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("cv", Ty::C)],
    },
    Decl {
        bus: Bus::NpFields,
        name: "NpFields",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("b", Ty::N),
            ("is_prop", Ty::N),
            ("large", Ty::N),
            ("s", Ty::L),
            ("n_p", Ty::N),
            ("fvs", Ty::EA),
            ("idx", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpAbsCtor,
        name: "NpAbsCtor",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("cv", Ty::C),
            ("n_f", Ty::N),
            ("nf", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRootTele,
        name: "NpRootTele",
        family: "walk",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpRootWalk,
        name: "NpRootWalk",
        family: "walk",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("t", Ty::N)],
    },
    Decl {
        bus: Bus::NpRootOk,
        name: "NpRootOk",
        family: "walk",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpSeedOk,
        name: "NpSeedOk",
        family: "walk",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("c", Ty::N)],
    },
    Decl {
        bus: Bus::NpRow,
        name: "NpRow",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("ctor", Ty::C),
            ("lvls", Ty::LA),
            ("ds", Ty::EA),
            ("ty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRowCls,
        name: "NpRowCls",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("ctor", Ty::C),
            ("lvls", Ty::LA),
            ("ds", Ty::EA),
            ("ty", Ty::E),
            ("c", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpKeyMatch,
        name: "NpKeyMatch",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("us", Ty::LA),
            ("ds", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpPairs,
        name: "NpPairs",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("as_", Ty::EA),
            ("bs", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpPairLit,
        name: "NpPairLit",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("a", Ty::E),
            ("b", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpAlias,
        name: "NpAlias",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("n", Ty::C),
            ("c", Ty::C),
        ],
    },
    Decl {
        bus: Bus::NpRowRef,
        name: "NpRowRef",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("ty", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpTeleRel,
        name: "NpTeleRel",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("i", Ty::N),
            ("a", Ty::E),
            ("b", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpFieldRel,
        name: "NpFieldRel",
        family: "select",
        fields: &[("n", Ty::N), ("k", Ty::N), ("a", Ty::E), ("b", Ty::E)],
    },
    Decl {
        bus: Bus::NpCanonLeaf,
        name: "NpCanonLeaf",
        family: "select",
        fields: &[
            ("d", Ty::N),
            ("n_f", Ty::N),
            ("ty", Ty::E),
            ("i", Ty::N),
            ("tele", Ty::N),
            ("bs", Ty::EA),
            ("l", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRowMatch,
        name: "NpRowMatch",
        family: "select",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("ty", Ty::E),
            ("i", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpKeyApart,
        name: "NpKeyApart",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("us", Ty::LA),
            ("ds", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpParamsApart,
        name: "NpParamsApart",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("as_", Ty::EA),
            ("bs", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpParamApart,
        name: "NpParamApart",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("a", Ty::E),
            ("b", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpApart,
        name: "NpApart",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpApartArgs,
        name: "NpApartArgs",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("d", Ty::N),
            ("as_", Ty::EA),
            ("bs", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpApartPair,
        name: "NpApartPair",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpApartHeads,
        name: "NpApartHeads",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
            ("y", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpHeadData,
        name: "NpHeadData",
        family: "apart",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("d", Ty::N),
            ("x", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpDirect,
        name: "NpDirect",
        family: "apart",
        fields: &[("x", Ty::E), ("y", Ty::E)],
    },
    Decl {
        bus: Bus::NpApartInert,
        name: "NpApartInert",
        family: "apart",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("x", Ty::E)],
    },
    Decl {
        bus: Bus::NpCRSlots,
        name: "NpCRSlots",
        family: "classes",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("n", Ty::N),
            ("mp", Ty::EA),
            ("d", Ty::N),
            ("e", Ty::E),
            ("s", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpCRMinor,
        name: "NpCRMinor",
        family: "classes",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("mp", Ty::EA),
            ("d", Ty::N),
            ("dom", Ty::E),
            ("s", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpCRIh,
        name: "NpCRIh",
        family: "classes",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("mp", Ty::EA),
            ("d", Ty::N),
            ("fvs", Ty::EA),
            ("q", Ty::N),
            ("s", Ty::N),
            ("l", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpCRead,
        name: "NpCRead",
        family: "classes",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpNPc,
        name: "NpNPc",
        family: "classes",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("i", Ty::C),
            ("n", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpKeyOk,
        name: "NpKeyOk",
        family: "classes",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("c", Ty::N)],
    },
    Decl {
        bus: Bus::NpMajor,
        name: "NpMajor",
        family: "classes",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("c", Ty::N)],
    },
    Decl {
        bus: Bus::NpPins,
        name: "NpPins",
        family: "classes",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("c", Ty::N)],
    },
    Decl {
        bus: Bus::NpMemCls,
        name: "NpMemCls",
        family: "classes",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("t", Ty::N)],
    },
    Decl {
        bus: Bus::NpClasses,
        name: "NpClasses",
        family: "classes",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpMinorScan,
        name: "NpMinorScan",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("ctor", Ty::C),
            ("s", Ty::N),
            ("hits", Ty::N),
            ("at", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpMinorSlot,
        name: "NpMinorSlot",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("ctor", Ty::C),
            ("s", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpFieldsOf,
        name: "NpFieldsOf",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("i", Ty::N),
            ("fvs", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpCtorGen,
        name: "NpCtorGen",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpFormerTy,
        name: "NpFormerTy",
        family: "generator",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("c", Ty::N)],
    },
    Decl {
        bus: Bus::NpMajorAt,
        name: "NpMajorAt",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("d", Ty::N),
            ("ifs", Ty::EA),
            ("maj", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpMotiveTy,
        name: "NpMotiveTy",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("d", Ty::N),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpIhParts,
        name: "NpIhParts",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("tele", Ty::N),
            ("w", Ty::E),
            ("d", Ty::N),
            ("xs", Ty::EA),
            ("idx", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpMinorTy,
        name: "NpMinorTy",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("d", Ty::N),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpMinorIhs,
        name: "NpMinorIhs",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("d", Ty::N),
            ("l", Ty::N),
            ("acc", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpPreOk,
        name: "NpPreOk",
        family: "generator",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("s", Ty::N)],
    },
    Decl {
        bus: Bus::NpGenRecTy,
        name: "NpGenRecTy",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("t", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRecOf,
        name: "NpRecOf",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("name", Ty::C),
        ],
    },
    Decl {
        bus: Bus::NpGenRule,
        name: "NpGenRule",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("rlvls", Ty::LA),
            ("out", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpRuleIhs,
        name: "NpRuleIhs",
        family: "generator",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("c", Ty::N),
            ("j", Ty::N),
            ("i", Ty::N),
            ("acc", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpGen,
        name: "NpGen",
        family: "generator",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpRecOk,
        name: "NpRecOk",
        family: "recursor",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("r", Ty::N)],
    },
    Decl {
        bus: Bus::NpRuleOk,
        name: "NpRuleOk",
        family: "recursor",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpRecTy,
        name: "NpRecTy",
        family: "recursor",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("r", Ty::N)],
    },
    Decl {
        bus: Bus::NpRecTyDom,
        name: "NpRecTyDom",
        family: "recursor",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpRuleAgree,
        name: "NpRuleAgree",
        family: "recursor",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpNestedOk,
        name: "NpNestedOk",
        family: "recursor",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("r", Ty::N)],
    },
    Decl {
        bus: Bus::NpRecsDone,
        name: "NpRecsDone",
        family: "recursor",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpFire,
        name: "NpFire",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("nested", Ty::N),
            ("lvls", Ty::LA),
            ("pins", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpIotaFrame,
        name: "NpIotaFrame",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("pre", Ty::EA),
            ("doms", Ty::EA),
            ("body", Ty::E),
            ("u", Ty::L),
        ],
    },
    Decl {
        bus: Bus::NpMinors,
        name: "NpMinors",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("mot", Ty::N),
            ("q", Ty::N),
            ("acc", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpPartsOf,
        name: "NpPartsOf",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("i", Ty::N),
            ("fd", Ty::EA),
            ("idx", Ty::EA),
            ("us", Ty::LA),
            ("params", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpPartsAt,
        name: "NpPartsAt",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("i", Ty::N),
            ("fd", Ty::EA),
            ("idx", Ty::EA),
            ("us", Ty::LA),
            ("params", Ty::EA),
        ],
    },
    Decl {
        bus: Bus::NpLvlEqL,
        name: "NpLvlEqL",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("as_", Ty::EA),
            ("bs", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpAnnEq,
        name: "NpAnnEq",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("h", Ty::N),
            ("s", Ty::E),
            ("c", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpAnnL,
        name: "NpAnnL",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("as_", Ty::EA),
            ("bs", Ty::EA),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpIota,
        name: "NpIota",
        family: "iota",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("r", Ty::N),
            ("i", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpTables,
        name: "NpTables",
        family: "tables",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("i", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpProjBodies,
        name: "NpProjBodies",
        family: "tables",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("struct_c", Ty::C),
            ("vs", Ty::EA),
            ("k", Ty::N),
            ("i", Ty::N),
            ("rest", Ty::E),
            ("tb", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpProj,
        name: "NpProj",
        family: "tables",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("tb", Ty::N)],
    },
    Decl {
        bus: Bus::NpProjBody,
        name: "NpProjBody",
        family: "tables",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("tb", Ty::N),
            ("i", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpRes,
        name: "NpRes",
        family: "tables",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("lvl", Ty::N),
            ("e", Ty::E),
        ],
    },
    Decl {
        bus: Bus::NpTablesDone,
        name: "NpTablesDone",
        family: "tables",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpMemOk,
        name: "NpMemOk",
        family: "seal",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("t", Ty::N)],
    },
    Decl {
        bus: Bus::NpCtorOk,
        name: "NpCtorOk",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("j", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpCtorFields,
        name: "NpCtorFields",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("j", Ty::N),
            ("k", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpRecFlag,
        name: "NpRecFlag",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("t", Ty::N),
            ("j", Ty::N),
            ("acc", Ty::N),
        ],
    },
    Decl {
        bus: Bus::NpOk,
        name: "NpOk",
        family: "seal",
        fields: &[("block", Ty::EA), ("first", Ty::N), ("g", Ty::N)],
    },
    Decl {
        bus: Bus::NpCertified,
        name: "NpCertified",
        family: "seal",
        fields: &[("block", Ty::EA), ("first", Ty::N)],
    },
    Decl {
        bus: Bus::NpStep,
        name: "NpStep",
        family: "seal",
        fields: &[
            ("block", Ty::EA),
            ("first", Ty::N),
            ("tab", Ty::N),
            ("p0", Ty::N),
            ("p1", Ty::N),
            ("i", Ty::N),
            ("s0", Ty::N),
            ("s1", Ty::N),
            ("s2", Ty::N),
        ],
    },
];
