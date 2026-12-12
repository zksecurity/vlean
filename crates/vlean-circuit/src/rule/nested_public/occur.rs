//! The `occur` rules of the nested public certificate (`docs/nested-public/occur.md`): scans of a
//! term and structural disequality (`docs/nested-public/contract.md` §1.3).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        // Proof/Families/NestedOccurrenceBounds.lean. lpb alone gives no positive lower bound.
        "np-occur-lplow-bound" => {
            let [e, lo, hi] = ["e", "lo", "hi"].map(|k| r.n(k));
            let node = expression(&mut r.s, &r.g, e.clone());
            r.eq(lo.clone(), c(0));
            r.le(node.lpb, hi.clone());
            r.give_fact(np_lp_in(e, lo, hi));
        }
        "np-occur-lbb-bound" => {
            let (e, k) = (r.n("e"), r.n("k"));
            let node = expression(&mut r.s, &r.g, e.clone());
            r.le(node.lbr, k.clone());
            r.give_fact(np_lbb(e, k));
        }
        "np-occur-nofv-bound" => {
            let e = r.n("e");
            let node = expression(&mut r.s, &r.g, e.clone());
            r.eq(node.fvb, c(0));
            r.give_fact(np_no_fv(e));
        }

        "np-occur-occ-bvar" => occ_leaf(r, BVAR),
        "np-occur-occ-sort" => occ_leaf(r, SORT),
        "np-occur-occ-lit" => occ_lit(r),
        "np-occur-occ-fvar" => occ_fvar(r),
        "np-occur-occ-const" => occ_const(r),
        "np-occur-occ-app" => occ_children(r, APP),
        "np-occur-occ-lam" => occ_children(r, LAM),
        "np-occur-occ-pi" => occ_children(r, PI),
        "np-occur-occ-let" => occ_children(r, LET),
        "np-occur-occ-proj" => occ_children(r, PROJ),
        "np-occur-occany-end" => occany_end(r),
        "np-occur-occany-step" => occany_step(r),
        "np-occur-ment-const" => ment_const(r),
        "np-occur-ment-fvar" => ment_fvar(r),
        "np-occur-ment-app" => ment_children(r, APP),
        "np-occur-ment-lam" => ment_children(r, LAM),
        "np-occur-ment-pi" => ment_children(r, PI),
        "np-occur-ment-let" => ment_children(r, LET),
        "np-occur-ment-proj" => ment_proj(r),
        "np-occur-ment-leaf" => ment_leaf(r),
        "np-occur-pdm-pi" => pdm_pi(r),
        "np-occur-pdm-other" => pdm_other(r),
        "np-occur-pdo-zero" => pdo_zero(r),
        "np-occur-pdo-pi" => pdo_pi(r),
        "np-occur-pdo-short" => pdo_short(r),
        "np-occur-bocc-skip" => bocc_skip(r),
        "np-occur-bocc-bvar" => bocc_bvar(r),
        "np-occur-bocc-fvar" => bocc_leaf(r, FVAR),
        "np-occur-bocc-sort" => bocc_leaf(r, SORT),
        "np-occur-bocc-const" => bocc_leaf(r, CONST),
        "np-occur-bocc-lit" => bocc_lit(r),
        "np-occur-bocc-app" => bocc_children(r, APP),
        "np-occur-bocc-lam" => bocc_children(r, LAM),
        "np-occur-bocc-pi" => bocc_children(r, PI),
        "np-occur-bocc-let" => bocc_children(r, LET),
        "np-occur-bocc-proj" => bocc_children(r, PROJ),
        "np-occur-depth-app" => depth_children(r, APP),
        "np-occur-depth-lam" => depth_children(r, LAM),
        "np-occur-depth-pi" => depth_children(r, PI),
        "np-occur-depth-let" => depth_children(r, LET),
        "np-occur-depth-proj" => depth_children(r, PROJ),
        "np-occur-depth-leaf" => depth_leaf(r),
        "np-occur-wsc-fvar" => wsc_fvar(r),
        "np-occur-wsc-app" => wsc_children(r, APP),
        "np-occur-wsc-lam" => wsc_children(r, LAM),
        "np-occur-wsc-pi" => wsc_children(r, PI),
        "np-occur-wsc-let" => wsc_children(r, LET),
        "np-occur-wsc-proj" => wsc_children(r, PROJ),
        "np-occur-wsc-bvar" => wsc_leaf(r, BVAR),
        "np-occur-wsc-sort" => wsc_leaf(r, SORT),
        "np-occur-wsc-const" => wsc_leaf(r, CONST),
        "np-occur-wsc-lit" => wsc_lit(r),
        "np-occur-wsca-end" => wsca_end(r),
        "np-occur-wsca-step" => wsca_step(r),
        "np-occur-lplow-bvar" => lplow_leaf(r, BVAR),
        "np-occur-lplow-fvar" => lplow_fvar(r),
        "np-occur-lplow-sort" => lplow_sort(r),
        "np-occur-lplow-const" => lplow_const(r),
        "np-occur-lplow-app" => lplow_children(r, APP),
        "np-occur-lplow-lam" => lplow_children(r, LAM),
        "np-occur-lplow-pi" => lplow_children(r, PI),
        "np-occur-lplow-let" => lplow_children(r, LET),
        "np-occur-lplow-lit" => lplow_lit(r),
        "np-occur-lplow-proj" => lplow_children(r, PROJ),
        "np-occur-lvlow-zero" => lvlow_zero(r),
        "np-occur-lvlow-succ" => lvlow_children(r, SUCC),
        "np-occur-lvlow-max" => lvlow_children(r, MAX),
        "np-occur-lvlow-imax" => lvlow_children(r, IMAX),
        "np-occur-lvlow-param" => lvlow_param(r),
        "np-occur-lvlowa-nil" => lvlowa_nil(r),
        "np-occur-lvlowa-cons" => lvlowa_cons(r),
        "np-occur-lbb-bvar" => lbb_bvar(r),
        "np-occur-lbb-fvar" => lbb_leaf(r, FVAR),
        "np-occur-lbb-sort" => lbb_leaf(r, SORT),
        "np-occur-lbb-const" => lbb_leaf(r, CONST),
        "np-occur-lbb-lit" => lbb_lit(r),
        "np-occur-lbb-app" => lbb_children(r, APP),
        "np-occur-lbb-lam" => lbb_children(r, LAM),
        "np-occur-lbb-pi" => lbb_children(r, PI),
        "np-occur-lbb-let" => lbb_children(r, LET),
        "np-occur-lbb-proj" => lbb_children(r, PROJ),
        "np-occur-nofv-bvar" => nofv_leaf(r, BVAR),
        "np-occur-nofv-sort" => nofv_leaf(r, SORT),
        "np-occur-nofv-const" => nofv_leaf(r, CONST),
        "np-occur-nofv-lit" => nofv_lit(r),
        "np-occur-nofv-app" => nofv_children(r, APP),
        "np-occur-nofv-lam" => nofv_children(r, LAM),
        "np-occur-nofv-pi" => nofv_children(r, PI),
        "np-occur-nofv-let" => nofv_children(r, LET),
        "np-occur-nofv-proj" => nofv_children(r, PROJ),
        "np-occur-scopea-nil" => scopea_nil(r),
        "np-occur-scopea-cons" => scopea_cons(r),
        "np-occur-neq-bvar" => neq_bvar(r),
        "np-occur-neq-fvar-level" => neq_fvar_level(r),
        "np-occur-neq-fvar-type" => neq_fvar_type(r),
        "np-occur-neq-sort" => neq_sort(r),
        "np-occur-neq-const-slot" => neq_const_slot(r),
        "np-occur-neq-const-levels" => neq_const_levels(r),
        "np-occur-neq-app-f" => neq_binary_first(r, APP),
        "np-occur-neq-app-a" => neq_binary_second(r, APP),
        "np-occur-neq-lam-d" => neq_binary_first(r, LAM),
        "np-occur-neq-lam-b" => neq_binary_second(r, LAM),
        "np-occur-neq-pi-d" => neq_binary_first(r, PI),
        "np-occur-neq-pi-b" => neq_binary_second(r, PI),
        "np-occur-neq-let-t" => neq_let_t(r),
        "np-occur-neq-let-v" => neq_let_v(r),
        "np-occur-neq-let-b" => neq_let_b(r),
        "np-occur-neq-nat" => neq_literal(r, NAT),
        "np-occur-neq-str" => neq_literal(r, STR),
        "np-occur-neq-lit-kind" => neq_lit_kind(r),
        "np-occur-neq-proj-slot" => neq_proj_slot(r),
        "np-occur-neq-proj-idx" => neq_proj_idx(r),
        "np-occur-neq-proj-e" => neq_proj_e(r),
        "np-occur-neq-kind" => neq_kind(r),
        _ => unreachable!("{rule} has no occur implementation"),
    }
}

/// The children of a compound node of `kind`, in field order (a projection's target only).
fn children(kind: u32, fields: [E; 3]) -> Vec<E> {
    let [x, y, z] = fields;
    match kind {
        APP | LAM | PI => vec![x, y],
        LET => vec![x, y, z],
        PROJ => vec![z],
        _ => unreachable!("kind {kind} has no expression children"),
    }
}

/// The Boolean `||` of `bits`, left to right.
fn any(r: &mut Rule<'_>, bits: Vec<E>) -> E {
    let mut bits = bits.into_iter();
    let first = bits.next().expect("at least one bit");
    bits.fold(first, |acc, bit| r.bit_or(acc, bit))
}

/// The child bits `b0, b1, …` of a row, one per child.
fn child_bits(r: &Rule<'_>, count: usize) -> Vec<E> {
    (0..count).map(|k| r.n(&format!("b{k}"))).collect()
}

/// Whether `kind` is a literal kind (`NAT` or `STR`), on the row's gate.
fn is_literal(r: &mut Rule<'_>, kind: E) -> E {
    let nat = r.s.is_zero(&r.g, kind.clone() - c(NAT));
    let string = r.s.is_zero(&r.g, kind - c(STR));
    nat + string
}

/// Constrain `e` to be a literal (`.lit _`, kind `NAT` or `STR`).
fn literal(r: &mut Rule<'_>, e: E) {
    let kind = expression(&mut r.s, &r.g, e).kind;
    let is = is_literal(r, kind);
    r.eq(is, c(1));
}

// `NpOcc`: con-leche `Expr.nestOcc names lo hi` (`Kernel/Inductives/Positivity.lean:259`).

/// The key `e, names, lo, hi` of an `NpOcc` row and its fact with `bit`.
fn occ_fact(r: &Rule<'_>, bit: E) -> Fact<5> {
    let [e, names, lo, hi] = ["e", "names", "lo", "hi"].map(|key| r.n(key));
    np_occ(e, names, lo, hi, bit)
}

/// `| .bvar _ => false` and `| .sort _ => false`.
fn occ_leaf(r: &mut Rule<'_>, kind: u32) {
    r.ex(r.n("e"), kind, &[]);
    let fact = occ_fact(r, c(0));
    r.give_fact(fact);
}

/// `| .lit _ => false`.
fn occ_lit(r: &mut Rule<'_>) {
    literal(r, r.n("e"));
    let fact = occ_fact(r, c(0));
    r.give_fact(fact);
}

/// `| .fvar i _ => decide (lo ≤ i ∧ i < hi)`.
fn occ_fvar(r: &mut Rule<'_>) {
    let [i, ..] = r.ex(r.n("e"), FVAR, &[]).fields;
    let below = r.s.less_than(&r.g, i.clone(), r.n("lo"));
    let inside = r.s.less_than(&r.g, i, r.n("hi"));
    let bit = r.s.and(c(1) - below, inside);
    r.eq(bit, r.n("bit"));
    let fact = occ_fact(r, r.n("bit"));
    r.give_fact(fact);
}

/// `| .const n _ => names.contains n`, read as `IndMember(n, names)`.
fn occ_const(r: &mut Rule<'_>) {
    let [slot, ..] = r.ex(r.n("e"), CONST, &[]).fields;
    r.need(Bus::IndMember, [slot, r.n("names"), r.n("bit")]);
    let fact = occ_fact(r, r.n("bit"));
    r.give_fact(fact);
}

/// `| .app f a => nestOcc names lo hi f || nestOcc names lo hi a`, the same for `.lam` and
/// `.forallE`, `| .letE ty val body => … || … || …` and `| .proj _ _ sub => nestOcc names lo hi
/// sub`.
fn occ_children(r: &mut Rule<'_>, kind: u32) {
    let node = r.ex(r.n("e"), kind, &[]);
    let kids = children(kind, node.fields);
    let bits = child_bits(r, kids.len());
    for (child, bit) in kids.into_iter().zip(bits.clone()) {
        let [_, names, lo, hi] = ["e", "names", "lo", "hi"].map(|key| r.n(key));
        r.need_fact(np_occ(child, names, lo, hi, bit));
    }
    let bit = any(r, bits);
    r.eq(bit, r.n("bit"));
    let fact = occ_fact(r, r.n("bit"));
    r.give_fact(fact);
}

// `NpOccAny`: `List.any` of `nestOcc names lo hi` over `xs.drop j`.

/// The key `xs, names, lo, hi` of an `NpOccAny` row with index `j` and `bit`.
fn occany_fact(r: &Rule<'_>, j: E, bit: E) -> Fact<6> {
    let [xs, names, lo, hi] = ["xs", "names", "lo", "hi"].map(|key| r.n(key));
    np_occ_any(xs, names, lo, hi, j, bit)
}

/// `List.any`, `| [], _ => false`: `xs.drop j = []`, which is `|xs| ≤ j`.
fn occany_end(r: &mut Rule<'_>) {
    let len = array_len(r, r.n("xs"));
    r.le(len, r.n("j"));
    let fact = occany_fact(r, r.n("j"), c(0));
    r.give_fact(fact);
}

/// `List.any`, `| h :: t, p => p h || any t p`: `h` is entry `j` of `xs`.
fn occany_step(r: &mut Rule<'_>) {
    let [xs, names, lo, hi, j, e, b0, b1] =
        ["xs", "names", "lo", "hi", "j", "e", "b0", "b1"].map(|key| r.n(key));
    r.need(Bus::Get, [xs, j.clone(), e.clone()]);
    r.need_fact(np_occ(e, names, lo, hi, b0.clone()));
    let rest = occany_fact(r, j.clone() + c(1), b1.clone());
    r.need_fact(rest);
    let bit = r.bit_or(b0, b1);
    r.eq(bit, r.n("bit"));
    let fact = occany_fact(r, j, r.n("bit"));
    r.give_fact(fact);
}

// `NpMent`: `mentionsAny slots` (`fv/Spec/Rules/Families/NestedPublicLayout.lean:64`).

/// Give `NpMent(e, slots) = bit`.
fn ment_give(r: &mut Rule<'_>, bit: E) {
    let fact = np_ment(r.n("e"), r.n("slots"), bit);
    r.give_fact(fact);
}

/// `| .const c _ => slots.contains c`, read as `IndMember(c, slots)`.
fn ment_const(r: &mut Rule<'_>) {
    let [slot, ..] = r.ex(r.n("e"), CONST, &[]).fields;
    r.need(Bus::IndMember, [slot, r.n("slots"), r.n("bit")]);
    ment_give(r, r.n("bit"));
}

/// `| .fvar _ t => mentionsAny slots t`.
fn ment_fvar(r: &mut Rule<'_>) {
    let [_, ty, _] = r.ex(r.n("e"), FVAR, &[]).fields;
    r.need_fact(np_ment(ty, r.n("slots"), r.n("bit")));
    ment_give(r, r.n("bit"));
}

/// `| .app a b | .lam a b | .pi a b => mentionsAny slots a || mentionsAny slots b` (one rule
/// per alternative) and `| .letE t v b => … || … || …`.
fn ment_children(r: &mut Rule<'_>, kind: u32) {
    let node = r.ex(r.n("e"), kind, &[]);
    let kids = children(kind, node.fields);
    let bits = child_bits(r, kids.len());
    for (child, bit) in kids.into_iter().zip(bits.clone()) {
        r.need_fact(np_ment(child, r.n("slots"), bit));
    }
    let bit = any(r, bits);
    r.eq(bit, r.n("bit"));
    ment_give(r, r.n("bit"));
}

/// `| .proj c _ t => slots.contains c || mentionsAny slots t`.
fn ment_proj(r: &mut Rule<'_>) {
    let [owner, _, target] = r.ex(r.n("e"), PROJ, &[]).fields;
    let [b0, b1] = ["b0", "b1"].map(|key| r.n(key));
    r.need(Bus::IndMember, [owner, r.n("slots"), b0.clone()]);
    r.need_fact(np_ment(target, r.n("slots"), b1.clone()));
    let bit = r.bit_or(b0, b1);
    r.eq(bit, r.n("bit"));
    ment_give(r, r.n("bit"));
}

/// `| _ => false`: a term of none of the kinds above.
fn ment_leaf(r: &mut Rule<'_>) {
    let e = r.n("e");
    let kind = expression(&mut r.s, &r.g, e).kind;
    for other in [CONST, FVAR, APP, LAM, PI, LET, PROJ] {
        let is = r.s.is_zero(&r.g, kind.clone() - c(other));
        r.eq(is, c(0));
    }
    ment_give(r, c(0));
}

// `NpPiDomMent`: `piDomainsMention slots` (`NestedPublicLayout.lean:72`).

/// `| .pi a b => mentionsAny slots a || piDomainsMention slots b`.
fn pdm_pi(r: &mut Rule<'_>) {
    let [e, slots, b0, b1, bit] = ["e", "slots", "b0", "b1", "bit"].map(|key| r.n(key));
    let [dom, body, _] = r.ex(e.clone(), PI, &[]).fields;
    r.need_fact(np_ment(dom, slots.clone(), b0.clone()));
    r.need_fact(np_pi_dom_ment(body, slots.clone(), b1.clone()));
    let any = r.bit_or(b0, b1);
    r.eq(any, bit.clone());
    r.give_fact(np_pi_dom_ment(e, slots, bit));
}

/// `| _ => false`: `e` is not a `pi`.
fn pdm_other(r: &mut Rule<'_>) {
    let e = r.n("e");
    let kind = expression(&mut r.s, &r.g, e.clone()).kind;
    let is = r.s.is_zero(&r.g, kind - c(PI));
    r.eq(is, c(0));
    let fact = np_pi_dom_ment(e, r.n("slots"), c(0));
    r.give_fact(fact);
}

// `NpPiDomsOcc`: con-leche `Expr.piDomsOcc names lo hi n` (`Kernel/Inductives/Positivity.lean:1000`).

/// The key `e, names, lo, hi` of an `NpPiDomsOcc` row with count `n` and `bit`.
fn pdo_fact(r: &Rule<'_>, e: E, n: E, bit: E) -> Fact<6> {
    let [names, lo, hi] = ["names", "lo", "hi"].map(|key| r.n(key));
    np_pi_doms_occ(e, names, lo, hi, n, bit)
}

/// `| 0, _ => false`. The case inspects nothing, but `e` is an `Expr`: its `expression` field
/// reads the store record, as the replay does.
fn pdo_zero(r: &mut Rule<'_>) {
    let fact = pdo_fact(r, r.n("e"), c(0), c(0));
    r.give_fact(fact);
}

/// `| n + 1, .forallE d b => d.nestOcc names lo hi || piDomsOcc names lo hi n b`.
fn pdo_pi(r: &mut Rule<'_>) {
    let [e, names, lo, hi, n, b0, b1, bit] =
        ["e", "names", "lo", "hi", "n", "b0", "b1", "bit"].map(|key| r.n(key));
    r.le(c(1), n.clone());
    let [dom, body, _] = r.ex(e.clone(), PI, &[]).fields;
    r.need_fact(np_occ(dom, names, lo, hi, b0.clone()));
    let rest = pdo_fact(r, body, n.clone() - c(1), b1.clone());
    r.need_fact(rest);
    let any = r.bit_or(b0, b1);
    r.eq(any, bit.clone());
    let fact = pdo_fact(r, e, n, bit);
    r.give_fact(fact);
}

/// `| _ + 1, _ => false`: `n ≥ 1` and `e` is not a `forallE`.
fn pdo_short(r: &mut Rule<'_>) {
    let (e, n) = (r.n("e"), r.n("n"));
    r.le(c(1), n.clone());
    let kind = expression(&mut r.s, &r.g, e.clone()).kind;
    let is = r.s.is_zero(&r.g, kind - c(PI));
    r.eq(is, c(0));
    let fact = pdo_fact(r, e, n, c(0));
    r.give_fact(fact);
}

// `NpBOcc`: con-leche `Expr.hasLooseBVarB i e` (`Kernel/CoreDefs.lean:878–891`), the function
// `structUsedLater` calls (`:897–900`). The store's `lbr` is the exact `bvarB`.

/// `if e.bvarB ≤ i then false`.
fn bocc_skip(r: &mut Rule<'_>) {
    let (e, i) = (r.n("e"), r.n("i"));
    let lbr = expression(&mut r.s, &r.g, e.clone()).lbr;
    r.le(lbr, i.clone());
    r.give_fact(np_bocc(e, i, c(0)));
}

/// `else match e with`: the arms below are read only when `bvarB > i`.
fn bocc_past_skip(r: &mut Rule<'_>, lbr: E) {
    r.lt(r.n("i"), lbr);
}

/// `| .bvar j => i == j`.
fn bocc_bvar(r: &mut Rule<'_>) {
    let [e, i, bit] = ["e", "i", "bit"].map(|key| r.n(key));
    let node = r.ex(e.clone(), BVAR, &[]);
    bocc_past_skip(r, node.lbr);
    let [j, ..] = node.fields;
    let same = r.s.is_zero(&r.g, i.clone() - j);
    r.eq(same, bit.clone());
    r.give_fact(np_bocc(e, i, bit));
}

/// `| .fvar .. => false`, `| .sort _ => false` and `| .const .. => false` (unreachable: these
/// nodes have `bvarB = 0`).
fn bocc_leaf(r: &mut Rule<'_>, kind: u32) {
    let (e, i) = (r.n("e"), r.n("i"));
    let node = r.ex(e.clone(), kind, &[]);
    bocc_past_skip(r, node.lbr);
    r.give_fact(np_bocc(e, i, c(0)));
}

/// `| .lit _ => false` (unreachable: a literal has `bvarB = 0`).
fn bocc_lit(r: &mut Rule<'_>) {
    let (e, i) = (r.n("e"), r.n("i"));
    literal(r, e.clone());
    let lbr = expression(&mut r.s, &r.g, e.clone()).lbr;
    bocc_past_skip(r, lbr);
    r.give_fact(np_bocc(e, i, c(0)));
}

/// `| .app f a => hasLooseBVarB i f || hasLooseBVarB i a`, `| .lam ty b => hasLooseBVarB i ty
/// || hasLooseBVarB (i + 1) b` and the same for `.forallE`, `| .letE t v b => … t || … v ||
/// hasLooseBVarB (i + 1) b`, `| .proj _ _ e => hasLooseBVarB i e`.
fn bocc_children(r: &mut Rule<'_>, kind: u32) {
    let (e, i) = (r.n("e"), r.n("i"));
    let node = r.ex(e.clone(), kind, &[]);
    bocc_past_skip(r, node.lbr.clone());
    let kids = children(kind, node.fields);
    let count = kids.len();
    let bits = child_bits(r, count);
    for (k, (child, bit)) in kids.into_iter().zip(bits.clone()).enumerate() {
        // The body of a binder or a `let` is read one binder deeper.
        let under = matches!(kind, LAM | PI | LET) && k + 1 == count;
        let depth = if under { i.clone() + c(1) } else { i.clone() };
        r.need_fact(np_bocc(child, depth, bit));
    }
    let any = any(r, bits);
    r.eq(any, r.n("bit"));
    let fact = np_bocc(e, i, r.n("bit"));
    r.give_fact(fact);
}

// `NpDepth`: con-leche `Expr.depth` (`Kernel/Inductives/Positivity.lean:319`).

/// `max a b` of two range-checked values.
fn max(r: &mut Rule<'_>, a: E, b: E) -> E {
    let below = r.s.less_than(&r.g, a.clone(), b.clone());
    let lift = r.s.and(below, b - a.clone());
    a + lift
}

/// `| .app f a => max f.depth a.depth + 1`, the same for `.lam` and `.forallE`, `| .letE ty v
/// body => max (max ty.depth v.depth) body.depth + 1` and `| .proj _ _ x => x.depth + 1`.
fn depth_children(r: &mut Rule<'_>, kind: u32) {
    let (e, n) = (r.n("e"), r.n("n"));
    let node = r.ex(e.clone(), kind, &[]);
    let kids = children(kind, node.fields);
    let depths: Vec<E> = (0..kids.len()).map(|k| r.n(&format!("n{k}"))).collect();
    for (child, depth) in kids.into_iter().zip(depths.clone()) {
        r.need_fact(np_depth(child, depth));
    }
    let mut depths = depths.into_iter();
    let first = depths.next().expect("a child");
    let deepest = depths.fold(first, |acc, d| max(r, acc, d));
    r.eq(n.clone(), deepest + c(1));
    r.give_fact(np_depth(e, n));
}

/// `| _ => 1`: a term of none of the kinds above.
fn depth_leaf(r: &mut Rule<'_>) {
    let e = r.n("e");
    let kind = expression(&mut r.s, &r.g, e.clone()).kind;
    for other in [APP, LAM, PI, LET, PROJ] {
        let is = r.s.is_zero(&r.g, kind.clone() - c(other));
        r.eq(is, c(0));
    }
    r.give_fact(np_depth(e, c(1)));
}

// `NpWsc`: con-leche `WScoped d e` (`Verify/Shift.lean:93`).

/// `| d, .fvar idx ty => idx < d ∧ WScoped idx ty`.
fn wsc_fvar(r: &mut Rule<'_>) {
    let (e, d) = (r.n("e"), r.n("d"));
    let [i, ty, _] = r.ex(e.clone(), FVAR, &[]).fields;
    r.lt(i.clone(), d.clone());
    r.need_fact(np_wsc(ty, i));
    r.give_fact(np_wsc(e, d));
}

/// `| d, .app f a => WScoped d f ∧ WScoped d a`, `| d, .lam ty body | d, .forallE ty body =>
/// WScoped d ty ∧ WScoped d body` (one rule per alternative), `| d, .letE ty val body => … ∧ … ∧
/// …` and `| d, .proj _ _ e => WScoped d e`.
fn wsc_children(r: &mut Rule<'_>, kind: u32) {
    let (e, d) = (r.n("e"), r.n("d"));
    let node = r.ex(e.clone(), kind, &[]);
    for child in children(kind, node.fields) {
        r.need_fact(np_wsc(child, d.clone()));
    }
    r.give_fact(np_wsc(e, d));
}

/// `| _, .bvar _ | _, .sort _ | _, .const .. | _, .lit _ => True`, one rule per alternative:
/// `bvar`, `sort` and `const` here.
fn wsc_leaf(r: &mut Rule<'_>, kind: u32) {
    let (e, d) = (r.n("e"), r.n("d"));
    r.ex(e.clone(), kind, &[]);
    r.give_fact(np_wsc(e, d));
}

/// The `.lit _` alternative of the same arm.
fn wsc_lit(r: &mut Rule<'_>) {
    let (e, d) = (r.n("e"), r.n("d"));
    literal(r, e.clone());
    r.give_fact(np_wsc(e, d));
}

// `NpWscA`: `WScoped d` for every entry of `xs.drop j` (`List.all`, read by `ProgScoped`).

/// `xs.drop j = []`, which is `|xs| ≤ j`: `List.all`'s `[]` equation, for `ProgScoped`'s
/// `WScoped` premises (K57, con-leche `Verify/Inductives/PosDeriv.lean:166`).
fn wsca_end(r: &mut Rule<'_>) {
    let [xs, d, j] = ["xs", "d", "j"].map(|key| r.n(key));
    let len = array_len(r, xs.clone());
    r.le(len, j.clone());
    r.give_fact(np_wsc_a(xs, d, j));
}

/// Entry `j` of `xs` is `WScoped d`, and so is the rest from `j + 1`: `List.all`'s `a :: as`
/// equation, for `ProgScoped`'s `WScoped` premises (K57, `Verify/Inductives/PosDeriv.lean:166`).
fn wsca_step(r: &mut Rule<'_>) {
    let [xs, d, j, e] = ["xs", "d", "j", "e"].map(|key| r.n(key));
    r.need(Bus::Get, [xs.clone(), j.clone(), e.clone()]);
    r.need_fact(np_wsc(e, d.clone()));
    r.need_fact(np_wsc_a(xs.clone(), d.clone(), j.clone() + c(1)));
    r.give_fact(np_wsc_a(xs, d, j));
}

// `NpLpIn`: con-leche `Expr.allLevelParamsDefined ps` (`Kernel/Level.lean:254–265`) at the
// positional range `ps = [lo, hi)`.

/// The range `lo, hi` of a row.
fn range(r: &Rule<'_>) -> (E, E) {
    (r.n("lo"), r.n("hi"))
}

/// `| .bvar _ => true`.
fn lplow_leaf(r: &mut Rule<'_>, kind: u32) {
    let (e, (lo, hi)) = (r.n("e"), range(r));
    r.ex(e.clone(), kind, &[]);
    r.give_fact(np_lp_in(e, lo, hi));
}

/// `| .lit _ => true`.
fn lplow_lit(r: &mut Rule<'_>) {
    let (e, (lo, hi)) = (r.n("e"), range(r));
    literal(r, e.clone());
    r.give_fact(np_lp_in(e, lo, hi));
}

/// `| .fvar _ t => t.allLevelParamsDefined params`.
fn lplow_fvar(r: &mut Rule<'_>) {
    let (e, (lo, hi)) = (r.n("e"), range(r));
    let [_, ty, _] = r.ex(e.clone(), FVAR, &[]).fields;
    r.need_fact(np_lp_in(ty, lo.clone(), hi.clone()));
    r.give_fact(np_lp_in(e, lo, hi));
}

/// `| .sort u => u.allParamsDefined params`.
fn lplow_sort(r: &mut Rule<'_>) {
    let (e, (lo, hi)) = (r.n("e"), range(r));
    let [u, ..] = r.ex(e.clone(), SORT, &[]).fields;
    r.need_fact(np_lv_in(u, lo.clone(), hi.clone()));
    r.give_fact(np_lp_in(e, lo, hi));
}

/// `| .const _ us => us.all (Level.allParamsDefined params)`.
fn lplow_const(r: &mut Rule<'_>) {
    let (e, (lo, hi)) = (r.n("e"), range(r));
    let [_, us, _] = r.ex(e.clone(), CONST, &[]).fields;
    r.need_fact(np_lv_in_a(us, lo.clone(), hi.clone()));
    r.give_fact(np_lp_in(e, lo, hi));
}

/// `| .app f a => f.… && a.…`, `| .lam t b | .forallE t b => t.… && b.…` (one rule per
/// alternative), `| .letE t v b => t.… && v.… && b.…` and `| .proj _ _ e => e.…`.
fn lplow_children(r: &mut Rule<'_>, kind: u32) {
    let (e, (lo, hi)) = (r.n("e"), range(r));
    let node = r.ex(e.clone(), kind, &[]);
    for child in children(kind, node.fields) {
        r.need_fact(np_lp_in(child, lo.clone(), hi.clone()));
    }
    r.give_fact(np_lp_in(e, lo, hi));
}

// `NpLvIn`: con-leche `Level.allParamsDefined ps` (`Kernel/Level.lean:45–49`) at `ps = [lo, hi)`.

/// The fields of level `l`, of kind `kind`.
fn lv(r: &mut Rule<'_>, l: E, kind: u32) -> [E; 2] {
    let node = level(&mut r.s, &r.g, l);
    r.eq(node.kind, c(kind));
    node.fields
}

/// `| .zero => true`.
fn lvlow_zero(r: &mut Rule<'_>) {
    let (l, (lo, hi)) = (r.n("l"), range(r));
    lv(r, l.clone(), ZERO);
    r.give_fact(np_lv_in(l, lo, hi));
}

/// `| .succ l => allParamsDefined params l` and `| .max l r | .imax l r => allParamsDefined
/// params l && allParamsDefined params r` (one rule per alternative).
fn lvlow_children(r: &mut Rule<'_>, kind: u32) {
    let (l, (lo, hi)) = (r.n("l"), range(r));
    let [x, y] = lv(r, l.clone(), kind);
    r.need_fact(np_lv_in(x, lo.clone(), hi.clone()));
    if kind != SUCC {
        r.need_fact(np_lv_in(y, lo.clone(), hi.clone()));
    }
    r.give_fact(np_lv_in(l, lo, hi));
}

/// `| .param n => params.contains n`: the raw index is in `[lo, hi)`.
fn lvlow_param(r: &mut Rule<'_>) {
    let (l, (lo, hi)) = (r.n("l"), range(r));
    let [index, _] = lv(r, l.clone(), PARAM);
    r.le(lo.clone(), index.clone());
    r.lt(index, hi.clone());
    r.give_fact(np_lv_in(l, lo, hi));
}

// `NpLvInA`: core `List.all` of `Level.allParamsDefined ps` (`Kernel/Level.lean:258`).

/// `all [] p = true`.
fn lvlowa_nil(r: &mut Rule<'_>) {
    let (us, (lo, hi)) = (r.n("us"), range(r));
    let [snoc, ..] = r.la(us.clone());
    r.eq(snoc, c(0));
    r.give_fact(np_lv_in_a(us, lo, hi));
}

/// `all (a :: as) p = p a && all as p`, with `us = LConcat([a], as)` (`single = [a]` over the
/// empty array `nil`).
fn lvlowa_cons(r: &mut Rule<'_>) {
    let [us, nil, single, a, rest] = ["us", "nil", "single", "a", "rest"].map(|key| r.n(key));
    let (lo, hi) = range(r);
    let [snoc, ..] = r.la(nil.clone());
    r.eq(snoc, c(0));
    r.array(true, single.clone(), nil, a.clone());
    r.need_fact(lconcat(single, rest.clone(), us.clone()));
    r.need_fact(np_lv_in(a, lo.clone(), hi.clone()));
    r.need_fact(np_lv_in_a(rest, lo.clone(), hi.clone()));
    r.give_fact(np_lv_in_a(us, lo, hi));
}

// `NpLBB`: con-leche `looseBVarsBounded k e = true` (`Kernel/ExprOps.lean:47–56`).

/// `| .bvar i => i < k`.
fn lbb_bvar(r: &mut Rule<'_>) {
    let (e, k) = (r.n("e"), r.n("k"));
    let [i, ..] = r.ex(e.clone(), BVAR, &[]).fields;
    r.lt(i, k.clone());
    r.give_fact(np_lbb(e, k));
}

/// `| .fvar _ _ => true` and the alternatives `| .sort _ | .const _ _ => true`.
fn lbb_leaf(r: &mut Rule<'_>, kind: u32) {
    let (e, k) = (r.n("e"), r.n("k"));
    r.ex(e.clone(), kind, &[]);
    r.give_fact(np_lbb(e, k));
}

/// The alternative `| .lit _ => true`.
fn lbb_lit(r: &mut Rule<'_>) {
    let (e, k) = (r.n("e"), r.n("k"));
    literal(r, e.clone());
    r.give_fact(np_lbb(e, k));
}

/// `| .app f a => … k f && … k a`, `| .lam ty body | .forallE ty body => … k ty && … (k + 1)
/// body` (one rule per alternative), `| .letE ty val body => … k ty && … k val && … (k + 1)
/// body`, `| .proj _ _ e => … k e`.
fn lbb_children(r: &mut Rule<'_>, kind: u32) {
    let (e, k) = (r.n("e"), r.n("k"));
    let node = r.ex(e.clone(), kind, &[]);
    let kids = children(kind, node.fields);
    let count = kids.len();
    for (j, child) in kids.into_iter().enumerate() {
        let under = matches!(kind, LAM | PI | LET) && j + 1 == count;
        let depth = if under { k.clone() + c(1) } else { k.clone() };
        r.need_fact(np_lbb(child, depth));
    }
    r.give_fact(np_lbb(e, k));
}

// `NpNoFv`: con-leche `hasFvar e = false` (`Kernel/ExprOps.lean:61–67`); the `.fvar` arm is
// `true` and has no rule.

/// The alternatives of `| .bvar _ | .sort _ | .const .. | .lit _ => false`: `bvar`, `sort`,
/// `const` here.
fn nofv_leaf(r: &mut Rule<'_>, kind: u32) {
    let e = r.n("e");
    r.ex(e.clone(), kind, &[]);
    r.give_fact(np_no_fv(e));
}

/// The alternative `.lit _` of the same arm.
fn nofv_lit(r: &mut Rule<'_>) {
    let e = r.n("e");
    literal(r, e.clone());
    r.give_fact(np_no_fv(e));
}

/// `| .app f a => hasFvar f || hasFvar a`, `| .lam ty body | .forallE ty body => … || …` (one
/// rule per alternative), `| .letE ty val body => … || … || …`, `| .proj _ _ e => hasFvar e`, at
/// the outcome `false`: every child is `false`.
fn nofv_children(r: &mut Rule<'_>, kind: u32) {
    let e = r.n("e");
    let node = r.ex(e.clone(), kind, &[]);
    for child in children(kind, node.fields) {
        r.need_fact(np_no_fv(child));
    }
    r.give_fact(np_no_fv(e));
}

// `NpScopeA`: `(xs.drop j).all (fun x => x.bvarB == 0 && x.fvarB ≤ d)` (core `List.all`, by
// index); `bvarB`/`fvarB` are the store's `lbr`/`fvb`.

/// `all [] p = true`: `xs.drop j = []`, which is `|xs| ≤ j`.
fn scopea_nil(r: &mut Rule<'_>) {
    let [xs, d, j] = ["xs", "d", "j"].map(|key| r.n(key));
    let len = array_len(r, xs.clone());
    r.le(len, j.clone());
    r.give_fact(np_scope_a(xs, d, j));
}

/// `all (x :: as) p = p x && all as p`, at the outcome `true`: entry `j` has `lbr = 0` and
/// `fvb ≤ d`, and so does the rest from `j + 1`.
fn scopea_cons(r: &mut Rule<'_>) {
    let [xs, d, j, x] = ["xs", "d", "j", "x"].map(|key| r.n(key));
    r.need(Bus::Get, [xs.clone(), j.clone(), x.clone()]);
    let node = expression(&mut r.s, &r.g, x);
    r.eq(node.lbr, c(0));
    r.le(node.fvb, d.clone());
    r.need_fact(np_scope_a(xs.clone(), d.clone(), j.clone() + c(1)));
    r.give_fact(np_scope_a(xs, d, j));
}

/// The length of the expression array `a`.
fn array_len(r: &mut Rule<'_>, a: E) -> E {
    let [_, _, _, len, _, _] = r.ea(a);
    len
}

/// `a ≠ b` for two field values (naturals, slot ids, kinds).
fn differ(r: &mut Rule<'_>, a: E, b: E) {
    let same = r.s.is_zero(&r.g, a - b);
    r.eq(same, c(0));
}

/// The two compared terms `x`, `y` of an `NpNeq` row.
fn pair(r: &mut Rule<'_>) -> (E, E) {
    (r.n("x"), r.n("y"))
}

/// The fields of `x` and of `y`, both of kind `kind`.
fn both(r: &mut Rule<'_>, kind: u32) -> ([E; 3], [E; 3]) {
    let (x, y) = pair(r);
    let left = r.ex(x, kind, &[]).fields;
    let right = r.ex(y, kind, &[]).fields;
    (left, right)
}

fn conclude(r: &mut Rule<'_>) {
    let (x, y) = pair(r);
    r.give_fact(np_neq(x, y));
}

/// con-leche `Expr.decEq` (`Kernel/Expr.lean:884`), `| .bvar x0, .bvar y0 => if h0 : x0 = y0 …
/// else isFalse`.
fn neq_bvar(r: &mut Rule<'_>) {
    let ([i, ..], [j, ..]) = both(r, BVAR);
    differ(r, i, j);
    conclude(r);
}

/// `Expr.decEq`, `| .fvar x0 x1, .fvar y0 y1 => if h0 : x0 = y0 then … else isFalse`.
fn neq_fvar_level(r: &mut Rule<'_>) {
    let ([i, ..], [j, ..]) = both(r, FVAR);
    differ(r, i, j);
    conclude(r);
}

/// `Expr.decEq`, `| .fvar x0 x1, .fvar y0 y1 => if h0 : x0 = y0 then match decEq x1 y1 with
/// | isFalse h => isFalse …`.
fn neq_fvar_type(r: &mut Rule<'_>) {
    let ([i, t, _], [j, u, _]) = both(r, FVAR);
    r.eq(i, j);
    r.need_fact(np_neq(t, u));
    conclude(r);
}

/// `Expr.decEq`, `| .sort x0, .sort y0 => if h0 : x0 = y0 … else isFalse`; the levels differ
/// structurally (`ClNeq`).
fn neq_sort(r: &mut Rule<'_>) {
    let ([l, ..], [m, ..]) = both(r, SORT);
    r.need_fact(cl_neq(l, m));
    conclude(r);
}

/// `Expr.decEq`, `| .const x0 x1, .const y0 y1 => if h0 : x0 = y0 then … else isFalse`; names
/// compare as slot ids.
fn neq_const_slot(r: &mut Rule<'_>) {
    let ([s, ..], [t, ..]) = both(r, CONST);
    differ(r, s, t);
    conclude(r);
}

/// `Expr.decEq`, `| .const x0 x1, .const y0 y1 => if h0 : x0 = y0 then if h1 : x1 = y1 then …
/// else isFalse`; the level lists differ structurally (`NpLvNeqA`).
fn neq_const_levels(r: &mut Rule<'_>) {
    let ([s, us, _], [t, vs, _]) = both(r, CONST);
    r.eq(s, t);
    r.need_fact(np_lv_neq_a(us, vs));
    conclude(r);
}

/// `Expr.decEq`, `| .app x0 x1, .app y0 y1 => match decEq x0 y0 with | isFalse h => isFalse …`,
/// and the same for `.lam` and `.forallE` (`kind = LAM, PI`).
fn neq_binary_first(r: &mut Rule<'_>, kind: u32) {
    let ([a, ..], [b, ..]) = both(r, kind);
    r.need_fact(np_neq(a, b));
    conclude(r);
}

/// `Expr.decEq`, `| .app x0 x1, .app y0 y1 => match decEq x0 y0 with … | isTrue h0 => match
/// decEq x1 y1 with | isFalse h => isFalse …`, and the same for `.lam` and `.forallE`.
fn neq_binary_second(r: &mut Rule<'_>, kind: u32) {
    let ([a0, a1, _], [b0, b1, _]) = both(r, kind);
    r.eq(a0, b0);
    r.need_fact(np_neq(a1, b1));
    conclude(r);
}

/// `Expr.decEq`, `| .letE x0 x1 x2, .letE y0 y1 y2 => match decEq x0 y0 with | isFalse h =>
/// isFalse …`.
fn neq_let_t(r: &mut Rule<'_>) {
    let ([a, ..], [b, ..]) = both(r, LET);
    r.need_fact(np_neq(a, b));
    conclude(r);
}

/// `Expr.decEq`, `.letE`: `| isTrue h0 => match decEq x1 y1 with | isFalse h => isFalse …`.
fn neq_let_v(r: &mut Rule<'_>) {
    let ([a0, a1, _], [b0, b1, _]) = both(r, LET);
    r.eq(a0, b0);
    r.need_fact(np_neq(a1, b1));
    conclude(r);
}

/// `Expr.decEq`, `.letE`: `| isTrue h1 => match decEq x2 y2 with | isFalse h => isFalse …`.
fn neq_let_b(r: &mut Rule<'_>) {
    let ([a0, a1, a2], [b0, b1, b2]) = both(r, LET);
    r.eq(a0, b0);
    r.eq(a1, b1);
    r.need_fact(np_neq(a2, b2));
    conclude(r);
}

/// `Expr.decEq`, `| .lit x0, .lit y0 => if h0 : x0 = y0 … else isFalse`, through
/// `Literal.decEq` (`Kernel/Expr.lean:144`): `| .natVal n, .natVal m => if h : n = m … else
/// isFalse` (`kind = NAT`) and `| .strVal s, .strVal t => …` (`kind = STR`). The payloads are
/// compared by the validated literal digests of `ExprHash` (`literal.rs` `literal_hash`), never
/// by the unconstrained `LiteralCommit` witness of the store row.
fn neq_literal(r: &mut Rule<'_>, kind: u32) {
    let (x, y) = pair(r);
    both(r, kind);
    let left: [E; 8] = r.s.record(Bus::ExprHash, x, &r.g);
    let right: [E; 8] = r.s.record(Bus::ExprHash, y, &r.g);
    let same = r.s.digest_equal(&r.g, &left, &right);
    r.eq(same, c(0));
    conclude(r);
}

/// `Literal.decEq`, `| .natVal _, .strVal _ | .strVal _, .natVal _ => isFalse`: both terms are
/// literals of different kinds.
fn neq_lit_kind(r: &mut Rule<'_>) {
    let (x, y) = pair(r);
    let kx = expression(&mut r.s, &r.g, x).kind;
    let ky = expression(&mut r.s, &r.g, y).kind;
    let (lx, ly) = (is_literal(r, kx.clone()), is_literal(r, ky.clone()));
    r.eq(lx, c(1));
    r.eq(ly, c(1));
    differ(r, kx, ky);
    conclude(r);
}

/// `Expr.decEq`, `| .proj x0 x1 x2, .proj y0 y1 y2 => if h0 : x0 = y0 then … else isFalse`.
fn neq_proj_slot(r: &mut Rule<'_>) {
    let ([s, ..], [t, ..]) = both(r, PROJ);
    differ(r, s, t);
    conclude(r);
}

/// `Expr.decEq`, `.proj`: `if h0 : x0 = y0 then if h1 : x1 = y1 then … else isFalse`.
fn neq_proj_idx(r: &mut Rule<'_>) {
    let ([s, i, _], [t, j, _]) = both(r, PROJ);
    r.eq(s, t);
    differ(r, i, j);
    conclude(r);
}

/// `Expr.decEq`, `.proj`: `if h1 : x1 = y1 then match decEq x2 y2 with | isFalse h => isFalse …`.
fn neq_proj_e(r: &mut Rule<'_>) {
    let ([s, i, a], [t, j, b]) = both(r, PROJ);
    r.eq(s, t);
    r.eq(i, j);
    r.need_fact(np_neq(a, b));
    conclude(r);
}

/// `Expr.decEq`, the final alternatives `| .bvar .., .fvar .. | …`: different constructors. Two
/// literals have one constructor `.lit` and are compared by `Literal.decEq` instead.
fn neq_kind(r: &mut Rule<'_>) {
    let (x, y) = pair(r);
    let kx = expression(&mut r.s, &r.g, x).kind;
    let ky = expression(&mut r.s, &r.g, y).kind;
    let (lx, ly) = (is_literal(r, kx.clone()), is_literal(r, ky.clone()));
    let both_literal = r.s.and(lx, ly);
    r.eq(both_literal, c(0));
    differ(r, kx, ky);
    conclude(r);
}
