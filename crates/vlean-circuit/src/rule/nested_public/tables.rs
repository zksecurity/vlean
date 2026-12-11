//! The `tables` rules of the nested public certificate (`docs/nested-public/tables.md`): the
//! block's projection tables (`NestedPublicRelaxedCertificate.lean:304–305`), one rule per case
//! of `blockTables` and `structProjBodiesGo`, per constructor of `ResolvesAt` and per conjunct of
//! `ProjectionAt` (`NestedPublicReadings.lean:13–40`) (`docs/nested-public/contract.md` §1.17).

use super::contract::*;
use super::recursor::{hdr, key, CTOR_VIEW};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-tables-tables-nil" => tables_nil(r),
        "np-tables-tables-struct" => tables_struct(r),
        "np-tables-tables-skip-index" => tables_skip(r, true),
        "np-tables-tables-skip-ctors" => tables_skip(r, false),
        "np-tables-pb-step" => pb_step(r),
        "np-tables-pb-nil" => pb_nil(r),
        "np-tables-proj" => proj(r),
        "np-tables-projbody-nil" => projbody_nil(r),
        "np-tables-projbody-step" => projbody_step(r),
        "np-tables-projall-nil" => projall_nil(r),
        "np-tables-projall-step" => projall_step(r),
        "np-tables-done" => done(r),
        _ => res(r, rule),
    }
}

/// `x ≠ 0` on a valid row.
fn nonzero(r: &mut Rule<'_>, x: E) {
    let zero = r.s.is_zero(&r.g, x);
    r.eq(zero, c(0));
}

/// The member entry `NpMem(K, t, …)`, read from the row's `m_*` fields: `[slot, nIdx, nCtors]`.
fn mem(r: &mut Rule<'_>, key: &Key, t: E) -> [E; 3] {
    let [slot, n_idx, n_ctors, ty, ty_r] =
        ["slot", "n_idx", "n_ctors", "ty", "ty_r"].map(|name| r.n(&format!("m_{name}")));
    r.need_fact(np_mem(
        key,
        t,
        slot.clone(),
        n_idx.clone(),
        n_ctors.clone(),
        ty,
        ty_r,
    ));
    [slot, n_idx, n_ctors]
}

/// `c` resolves in the view at level `lvl`: an `NpViewAny` fact at a level `vl ≤ lvl` (views
/// only grow, `docs/nested-public/contract.md` §1.7).
fn view_any(r: &mut Rule<'_>, key: &Key, lvl: E, slot: E) {
    let [vl, arity, vty] = ["vl", "arity", "vty"].map(|name| r.n(name));
    r.le(vl.clone(), lvl);
    r.need_fact(np_view_any(key, vl, slot, arity, vty));
}

/// `blockTables p [] = some []` (`Install.lean:63–64`): past the last member, no table is left.
fn tables_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let h = hdr(r, &key);
    let n_tbls = r.n("h_n_tbls");
    r.give_fact(np_tables(&key, h.k, n_tbls));
}

/// `blockTables p (ms :: rest)`, `| some c => (structProjBodies ms.declared.name p.nP c.2
/// c.1.type).bind fun bodies => (blockTables p rest).map (⟨ms.declared.name, p.lps, p.nP,
/// c.1.name, c.2, bodies⟩ :: ·)` (`Install.lean:65–69`), with `ms.structCtor? = some c`
/// (`BlockShape.lean:105–107`, `| [c] => if ms.nIdx == 0 then some c`) and
/// `structProjBodies T nP nF cty` (`StructParts.lean:119–122`) at its `some` case: `cty.stripPis
/// nP = some (_, r)`, then `structProjBodiesGo T (structProjPs nP).reverse nF 0 r` with
/// `structProjPs nP = [bvar nP, …, bvar 1]` (`:84–85`). The constructor's type is the stored
/// type at the representation's levels (`typeR`, `docs/nested-public/contract.md` §0).
fn tables_struct(r: &mut Rule<'_>) {
    let key = key(r);
    let [t, i] = ["t", "i"].map(|name| r.n(name));
    let h = hdr(r, &key);
    let [slot, n_idx, n_ctors] = mem(r, &key, t.clone());
    let [c_slot, c_nf, c_ty, c_ty_r, pre, rest, ps, vs] =
        ["c_slot", "c_nf", "c_ty", "c_ty_r", "pre", "r", "ps", "vs"].map(|name| r.n(name));
    r.eq(n_ctors, c(1));
    r.eq(n_idx, c(0));
    r.need_fact(np_ctor_e(
        &key,
        t.clone(),
        c(0),
        c_slot.clone(),
        c_nf.clone(),
        c_ty,
        c_ty_r.clone(),
    ));
    r.need_fact(np_tbl(&key, i.clone(), t.clone(), c_slot, c_nf.clone()));
    r.need_fact(np_strip(c_ty_r, h.n_p.clone(), pre, rest.clone()));
    let [_, _, _, count, _, _] = r.ea(ps.clone());
    r.eq(count, h.n_p.clone());
    r.need_fact(np_bvar_seq(ps.clone(), h.n_p + c(1)));
    r.need(Bus::ArrayReverse, [ps, vs.clone()]);
    r.need_fact(np_proj_bodies(&key, slot, vs, c_nf, c(0), rest, i.clone()));
    r.need_fact(np_tables(&key, t.clone() + c(1), i.clone() + c(1)));
    r.give_fact(np_tables(&key, t, i));
}

/// `blockTables p (ms :: rest)`, `| none => blockTables p rest`, at the two `none` cases of
/// `structCtor?`: `| [c] => if ms.nIdx == 0 … else none` (`index`: one constructor, indices)
/// and `| _ => none` (`ctors`: not one constructor).
fn tables_skip(r: &mut Rule<'_>, index: bool) {
    let key = key(r);
    let [t, i] = ["t", "i"].map(|name| r.n(name));
    let [_, n_idx, n_ctors] = mem(r, &key, t.clone());
    if index {
        r.eq(n_ctors, c(1));
        nonzero(r, n_idx);
    } else {
        nonzero(r, n_ctors - c(1));
    }
    r.need_fact(np_tables(&key, t.clone() + c(1), i.clone()));
    r.give_fact(np_tables(&key, t, i));
}

/// `structProjBodiesGo T vs (k + 1) i (.forallE fdom body) = (structProjBodiesGo T
/// (structProjArgP T i :: vs) k (i + 1) body).map (fdom.instantiateLift vs :: ·)`
/// (`StructParts.lean:112–116`), `structProjArgP T i = .proj T i (bvar 0)` (`:96–97`); the
/// result's entry `i` is the table's body `i`.
fn pb_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [t, vs, k, i, rest, tb, fdom, body, p, b0, nil, one, vs2, bd] = [
        "struct_c", "vs", "k", "i", "rest", "tb", "fdom", "body", "p", "b0", "nil", "one", "vs2",
        "bd",
    ]
    .map(|name| r.n(name));
    // The pattern's `k + 1`: `k > 0`.
    r.lt(c(0), k.clone());
    r.ex(rest.clone(), PI, &[fdom.clone(), body.clone()]);
    r.ex(b0.clone(), BVAR, &[c(0)]);
    r.ex(p.clone(), PROJ, &[t.clone(), i.clone(), b0]);
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.array(false, one.clone(), nil, p);
    r.need(Bus::Concat, [one, vs.clone(), vs2.clone()]);
    r.need_fact(np_proj_bodies(
        &key,
        t.clone(),
        vs2,
        k.clone() - c(1),
        i.clone() + c(1),
        body,
        tb.clone(),
    ));
    r.need_fact(np_inst_lift(fdom, vs.clone(), c(0), bd.clone()));
    r.need_fact(np_tbl_body(&key, tb.clone(), i.clone(), bd));
    r.give_fact(np_proj_bodies(&key, t, vs, k, i, rest, tb));
}

/// `structProjBodiesGo T vs 0 _ _ = some []` (`StructParts.lean:111`): the table has no body
/// from `i` on (`i = nFields`).
fn pb_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let [t, vs, i, rest, tb, member, ctor] =
        ["struct_c", "vs", "i", "rest", "tb", "member", "ctor"].map(|name| r.n(name));
    r.need_fact(np_tbl(&key, tb.clone(), member, ctor, i.clone()));
    r.give_fact(np_proj_bodies(&key, t, vs, c(0), i, rest, tb));
}

/// `ProjectionAt before.1 ctorView t` (`NestedPublicReadings.lean:35–40`): `bodies` (the size is
/// the table's field count; each body by `NpProjBody`), `scopes` (`NpProjBody` up to `nF`), and
/// `former`: `(view.find? t.structName).isSome` with `structName` the member's slot.
fn proj(r: &mut Rule<'_>) {
    let key = key(r);
    let [tb, member, ctor, nf] = ["tb", "member", "ctor", "nf"].map(|name| r.n(name));
    r.need_fact(np_tbl(&key, tb.clone(), member.clone(), ctor, nf.clone()));
    let [slot, ..] = mem(r, &key, member);
    view_any(r, &key, c(CTOR_VIEW), slot);
    r.need_fact(np_proj_body(&key, tb.clone(), nf));
    r.give_fact(np_proj(&key, tb));
}

/// `ProjectionAt.scopes` below body `0`: nothing checked yet.
fn projbody_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let tb = r.n("tb");
    r.give_fact(np_proj_body(&key, tb, c(0)));
}

/// `ProjectionAt.scopes`, body `i` (`NestedPublicReadings.lean:40–41`): `b.hasFvar = false ∧
/// b.allLevelParamsDefined t.levelParams ∧ b.looseBVarsBounded (t.numParams + 1) ∧ ResolvesAt
/// source view b`, each read from its relation (`docs/nested-public/contract.md` §0, "Attribute
/// premises"), with `t.levelParams = p.lps` (the positional range `[L, nu + L)`,
/// `docs/nested-public/contract.md` §0) and `t.numParams = p.nP`.
fn projbody_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [tb, i, body] = ["tb", "i", "body"].map(|name| r.n(name));
    let h = hdr(r, &key);
    r.need_fact(np_proj_body(&key, tb.clone(), i.clone()));
    r.need_fact(np_tbl_body(&key, tb.clone(), i.clone(), body.clone()));
    r.need_fact(np_no_fv(body.clone()));
    r.need_fact(np_lp_in(body.clone(), h.large.clone(), h.nu + h.large));
    r.need_fact(np_lbb(body.clone(), h.n_p + c(1)));
    r.need_fact(np_res(&key, c(CTOR_VIEW), body));
    r.give_fact(np_proj_body(&key, tb, i + c(1)));
}

/// `ResolvesAt source view e` (`NestedPublicReadings.lean:13–33`), one rule per constructor, at
/// the view of level `lvl`.
fn res(r: &mut Rule<'_>, rule: &str) {
    let key = key(r);
    let [lvl, e] = ["lvl", "e"].map(|name| r.n(name));
    match rule {
        // `| sort u`, `| bvar i`.
        "np-tables-res-sort" => {
            r.ex(e.clone(), SORT, &[]);
        }
        "np-tables-res-bvar" => {
            r.ex(e.clone(), BVAR, &[]);
        }
        // `| const c us ci (stored : view.find? c = some ci)`.
        "np-tables-res-const" => {
            let [slot, _, _] = r.ex(e.clone(), CONST, &[]).fields;
            view_any(r, &key, lvl.clone(), slot);
        }
        // `| app`, `| pi`, `| lam`: both children resolve.
        "np-tables-res-app" | "np-tables-res-pi" | "np-tables-res-lam" => {
            let kind = match rule {
                "np-tables-res-app" => APP,
                "np-tables-res-pi" => PI,
                _ => LAM,
            };
            let [a, b] = ["a", "b"].map(|name| r.n(name));
            r.ex(e.clone(), kind, &[a.clone(), b.clone()]);
            r.need_fact(np_res(&key, lvl.clone(), a));
            r.need_fact(np_res(&key, lvl.clone(), b));
        }
        // `| letE`: type, value and body resolve.
        "np-tables-res-let" => {
            let [t, v, b] = ["t", "v", "b"].map(|name| r.n(name));
            r.ex(e.clone(), LET, &[t.clone(), v.clone(), b.clone()]);
            for child in [t, v, b] {
                r.need_fact(np_res(&key, lvl.clone(), child));
            }
        }
        // `| proj c i e ci (stored : view.find? c = some ci) (body : ResolvesAt … e)`: the view
        // of the projection's structure constant.
        "np-tables-res-proj" => {
            let x = r.n("x");
            let [slot, _, target] = r.ex(e.clone(), PROJ, &[]).fields;
            r.eq(target, x.clone());
            view_any(r, &key, lvl.clone(), slot);
            r.need_fact(np_res(&key, lvl.clone(), x));
        }
        // `| nat value slot provider type (address) (stored) (support)` and `| string …`: the
        // literal's support (`NpLit`, `docs/nested-public/contract.md` §1.7), read at the source.
        "np-tables-res-nat" | "np-tables-res-str" => {
            let slot = r.n("slot");
            let (kind, code) = if rule == "np-tables-res-nat" {
                (NAT, 0)
            } else {
                (STR, 1)
            };
            r.ex(e.clone(), kind, &[]);
            r.need_fact(np_lit(&key, c(code), slot));
        }
        _ => unreachable!("{rule} has no tables implementation"),
    }
    r.give_fact(np_res(&key, lvl, e));
}

/// `∀ t ∈ w.tables, ProjectionAt …` (C47) below table `0`.
fn projall_nil(r: &mut Rule<'_>) {
    let key = key(r);
    r.give_fact(np_proj_all(&key, c(0)));
}

/// C47 for table `tb`.
fn projall_step(r: &mut Rule<'_>) {
    let key = key(r);
    let tb = r.n("tb");
    r.need_fact(np_proj_all(&key, tb.clone()));
    r.need_fact(np_proj(&key, tb.clone()));
    r.give_fact(np_proj_all(&key, tb + c(1)));
}

/// `tables` (C46: `blockTables sh sh.members = some w.tables`, from member `0` and table `0`)
/// and `projections` (C47, every table up to `nTbls`).
fn done(r: &mut Rule<'_>) {
    let key = key(r);
    hdr(r, &key);
    let n_tbls = r.n("h_n_tbls");
    r.need_fact(np_tables(&key, c(0), c(0)));
    r.need_fact(np_proj_all(&key, n_tbls));
    r.give_fact(np_tables_done(&key));
}
