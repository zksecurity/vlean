//! The `view` rules of the nested public certificate (`docs/nested-public/view.md`): the source
//! view of `fv/Spec/Rules/Families/NestedSources.lean` and the block views over it
//! (`docs/nested-public/contract.md` §1.7).

use super::contract::*;
use vlean_hash::{self as hash, tag};

use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-view-ctorlist-nil" => ctorlist_nil(r),
        "np-view-ctorlist-step" => ctorlist_step(r),
        "np-view-blocktype" => block_type_rule(r),
        "np-view-all-nil" => all_nil(r),
        "np-view-all-step" => all_step(r),
        "np-view-src-thm" => src_thm(r),
        "np-view-src-ind" => src_ind(r),
        "np-view-src-ctor" => src_ctor(r),
        "np-view-src-alias" => src_alias(r),
        "np-view-src-defn" => src_defn(r),
        "np-view-not-ind" => not_kind(r, IND, 0),
        "np-view-not-ctor" => not_kind(r, CTOR, 2),
        "np-view-not-defn-kind" => not_kind(r, DEF, 3),
        "np-view-not-defn-natop" => not_natop(r),
        "np-view-not-defn-elim" => not_elim(r),
        "np-view-not-late" => not_late(r),
        "np-view-annrole-two" => annrole(r, 2),
        "np-view-annrole-one" => annrole(r, 1),
        "np-view-lit-nat" => lit(r, false),
        "np-view-lit-str" => lit(r, true),
        "np-view-blk-former" => blk_former(r),
        "np-view-blk-ctor" => blk_ctor(r),
        "np-view-gen-rec" => gen_rec(r),
        "np-view-stage-src-family" => stage_src(r, true),
        "np-view-stage-src-stuck" => stage_src(r, false),
        "np-view-stage-blk" => stage_blk(r),
        _ => unreachable!("{rule} has no view implementation"),
    }
}

/// `NestedSources.lean:62` `ctors := m.ctors.map (fun x => indexNames.constant x.index)`: the
/// empty prefix.
fn ctorlist_nil(r: &mut Rule<'_>) {
    let [ind, cs] = ["c", "cs"].map(|key| r.n(key));
    let [snoc, ..] = r.ea(cs.clone());
    r.eq(snoc, c(0));
    r.give_fact(np_ctor_list(ind, c(0), cs));
}

/// `NestedSources.lean:62`: the prefix of length `j + 1` appends constructor `j` of `c`
/// (`CtorOf(k, c, j)`) as the name `const(k, [])`.
fn ctorlist_step(r: &mut Rule<'_>) {
    let [ind, j, p, k, lnil, x, cs] = ["c", "j", "p", "k", "lnil", "x", "cs"].map(|key| r.n(key));
    r.need_fact(np_ctor_list(ind.clone(), j.clone(), p.clone()));
    r.need(Bus::CtorOf, [k.clone(), ind.clone(), j.clone()]);
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.ex(x.clone(), CONST, &[k, lnil]);
    r.array(false, cs.clone(), p, x);
    r.give_fact(np_ctor_list(ind, j + c(1), cs));
}

/// The structural root closes the prefix of `count` member specs. Publish the bound root used
/// by the address so every lookup in a source group also agrees on the interface.
/// A private member would have its address under the structural root, not the bound one, and
/// have no `BlockType`; no accepted certificate holds one: the only producer of a private
/// inductive slot is a private family seal, whose `PrivateFamilyUse` (`rule/family.rs:351–356`)
/// has no consumer and which refcheck's `finish` rejects (`ranked.rs:194–199`); the recorder
/// publishes every other inductive admission as public (`vlean-trace` `emission/inductive.rs:229`).
fn block_type_rule(r: &mut Rule<'_>) {
    let [ind, i, count, u, params] = ["c", "i", "count", "u", "params"].map(|key| r.n(key));
    let root = r.s.digest("root");
    r.need_fact(block_spec_prefix(
        u.clone(),
        params.clone(),
        count.clone(),
        count.clone(),
        root.clone(),
    ));
    r.lt(i.clone(), count.clone());
    let member = slot(&mut r.s, &r.g, ind.clone());
    r.eq(member.kind, c(IND));
    r.eq(member.u, u.clone());
    let interfaces = r.s.digest("interfaces");
    let bound = crate::interface::bound_root(&mut r.s, &r.g, root, interfaces);
    let address = r.s.declaration_address(
        &r.g,
        tag::ADDR_MEMBER,
        &[c(0), i.clone(), c(0)],
        std::slice::from_ref(&bound),
    );
    r.need(Bus::Address, std::iter::once(ind.clone()).chain(address));
    r.give_fact(block_type(bound, u, params, count, i, ind));
}

/// `NestedSources.lean:60` `all := g.members.map (fun x => indexNames.constant x.former.index)`:
/// the empty prefix.
fn all_nil(r: &mut Rule<'_>) {
    let [count, first, all] = ["count", "first", "all"].map(|key| r.n(key));
    let root = r.s.digest("root");
    let [snoc, ..] = r.ea(all.clone());
    r.eq(snoc, c(0));
    r.give_fact(np_all(root, count, first, c(0), all));
}

/// `NestedSources.lean:60`: the prefix of length `j + 1` appends member `j` of the block
/// (`BlockType(root, u, np, count, j, c)`) as the name `const(c, [])`; `c` lies before the block
/// (`rank(c) < first`, `docs/nested-public/contract.md` §0, decision 4).
fn all_step(r: &mut Rule<'_>) {
    let [count, first, j, u, np, p, ind, lnil, x, all] = [
        "count", "first", "j", "u", "np", "p", "c", "lnil", "x", "all",
    ]
    .map(|key| r.n(key));
    let root = r.s.digest("root");
    r.need_fact(np_all(
        root.clone(),
        count.clone(),
        first.clone(),
        j.clone(),
        p.clone(),
    ));
    r.need_fact(block_type(
        root.clone(),
        u,
        np,
        count.clone(),
        j.clone(),
        ind.clone(),
    ));
    let member = slot(&mut r.s, &r.g, ind.clone());
    r.lt(member.rank, first.clone());
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.ex(x.clone(), CONST, &[ind, lnil]);
    r.array(false, all.clone(), p, x);
    r.give_fact(np_all(root, count, first, j + c(1), all));
}

/// An R@first row (`docs/nested-public/contract.md` §0): its rank is `first`, so its ranked
/// premises lie before the block. Returns the key `K = (block, first)`.
pub(super) fn at_first(r: &mut Rule<'_>) -> Key {
    let [block, first] = ["block", "first"].map(|key| r.n(key));
    r.eq(r.rank.clone(), first.clone());
    [block, first]
}

/// `Syntax arity e` (`NestedLiteral.lean:14–15`): `lbr = 0`, `fvb = 0`, `lpb ≤ arity`.
pub(super) fn syntax(r: &mut Rule<'_>, e: E, arity: E) {
    let node = expression(&mut r.s, &r.g, e);
    declaration_expr(&mut r.s, &r.g, &node, arity);
}

/// S2 (`NestedSources.lean:68`): `∃ q, before.1.constType e.index e.arity e.type q` and
/// `Syntax e.arity e.type`, as ranked premise 0. Returns the premise's rank `q`.
fn source_type(r: &mut Rule<'_>, c: E, u: E, t: E) -> E {
    let q = r.premise(0, Bus::ConstType, [c, u.clone(), t.clone()]);
    syntax(r, t, u);
    q
}

/// `NestedSources.lean:70` `| .typeOnly _ _ _ => True`, record `thmInfo` (`:58`).
fn src_thm(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, u, t] = ["c", "u", "t"].map(|name| r.n(name));
    source_type(r, ind.clone(), u.clone(), t.clone());
    r.give_fact(np_view_any(&key, c(0), ind, u, t));
}

/// `NestedSources.lean:71–72` `| .former g m => g ∈ groups ∧ m ∈ g.members ∧
/// before.2.indData m.former.index g.numParams m.numIndices m.ctors.length g.recursive.toNat`,
/// record `indInfo` (`:59–62`). `g ∈ groups ∧ m ∈ g.members` is member `i` of the block `root`
/// (`BlockType`); `all` and `ctors` are its member and constructor names.
fn src_ind(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, u, t, np, nidx, nctors, rec, count, i, all, ctors] = [
        "c", "u", "t", "np", "nidx", "nctors", "rec", "count", "i", "all", "ctors",
    ]
    .map(|name| r.n(name));
    let root = r.s.digest("root");
    source_type(r, ind.clone(), u.clone(), t.clone());
    r.premise(
        1,
        Bus::IndData,
        [ind.clone(), np.clone(), nidx.clone(), nctors.clone(), rec],
    );
    r.need_fact(block_type(
        root.clone(),
        u.clone(),
        np.clone(),
        count.clone(),
        i,
        ind.clone(),
    ));
    r.need_fact(np_all(
        root,
        count.clone(),
        key[1].clone(),
        count,
        all.clone(),
    ));
    r.need_fact(np_ctor_list(ind.clone(), nctors, ctors.clone()));
    r.give_fact(np_view_ind(
        &key,
        c(0),
        ind.clone(),
        u.clone(),
        t.clone(),
        np,
        nidx,
        all,
        ctors,
    ));
    r.give_fact(np_view_any(&key, c(0), ind, u, t));
}

/// `NestedSources.lean:73–74` `| .ctor g m c j nf => g ∈ groups ∧ m ∈ g.members ∧
/// m.ctors[j]? = some c ∧ before.2.ctorOf c.index m.former.index j ∧
/// ∃ q, before.2.ctorData c.index g.numParams nf q`, record
/// `ctorInfo e.value g.numParams nf (m.former)` (`:63`) at arity `g.numUniverses` (`:42`).
/// `g ∈ groups ∧ m ∈ g.members` is member `i` of the block `root` (`BlockType`, which gives
/// `g.numUniverses` and `g.numParams`); `F k` is this record (`pushDelta` keeps it).
fn src_ctor(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [k, u, t, ind, j, np, nf, count, i] =
        ["k", "u", "t", "ind", "j", "np", "nf", "count", "i"].map(|name| r.n(name));
    let root = r.s.digest("root");
    source_type(r, k.clone(), u.clone(), t.clone());
    r.need_fact(block_type(
        root,
        u.clone(),
        np.clone(),
        count,
        i,
        ind.clone(),
    ));
    // The parent is before the block (`docs/nested-public/contract.md` §0, decision 4): its own
    // slot record, not its constructor's.
    let parent = slot(&mut r.s, &r.g, ind.clone());
    r.lt(parent.rank, key[1].clone());
    r.need(Bus::CtorOf, [k.clone(), ind.clone(), j]);
    r.premise(1, Bus::CtorData, [k.clone(), np.clone(), nf.clone()]);
    r.give_fact(np_view_ctor(
        &key,
        c(0),
        k.clone(),
        u.clone(),
        t.clone(),
        np.clone(),
        nf.clone(),
        ind,
    ));
    r.give_fact(np_view_any(&key, c(0), k.clone(), u.clone(), t.clone()));
    r.give_fact(np_fctor(&key, k, u, t, np, nf));
}

/// `before.1.kind i = .definition ∧ before.1.natOpClass i = 0 ∧ before.1.eliminator i = false`
/// (`NestedSources.lean:75–76`, `:79–80`).
fn plain_definition(r: &mut Rule<'_>, ind: E) {
    let record = slot(&mut r.s, &r.g, ind.clone());
    r.eq(record.kind, c(DEF));
    r.need(Bus::NatOp, [ind, c(0), c(0)]);
}

/// `NestedSources.lean:75–77` `| .alias i target _ => … ∧ ∃ q, before.1.constType i 0 e.type q
/// ∧ before.1.constValue i (.const target []) q`, type `.sort u` (`:50`), arity 0 (`:43`),
/// record `defnInfo e.value (.const target []) .abbrev` (`:64`).
fn src_alias(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, s, t, target, lnil, v] = ["c", "s", "t", "target", "lnil", "v"].map(|name| r.n(name));
    r.ex(t.clone(), SORT, &[s]);
    let q = source_type(r, ind.clone(), c(0), t.clone());
    plain_definition(r, ind.clone());
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.ex(v.clone(), CONST, &[target, lnil]);
    let value = r.premise(1, Bus::ConstValue, [ind.clone(), v.clone()]);
    r.eq(value, q);
    r.give_fact(np_view_defn(&key, c(0), ind.clone(), c(0), t.clone(), v));
    r.give_fact(np_view_any(&key, c(0), ind, c(0), t));
}

/// `NestedSources.lean:78–81` `| .definition i arity type body => Syntax arity body ∧ … ∧
/// ∃ q, before.1.constType i arity type q ∧ before.1.constValue i body q`, record
/// `defnInfo e.value (encode body) .abbrev` (`:65`).
fn src_defn(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, u, t, v] = ["c", "u", "t", "v"].map(|name| r.n(name));
    let q = source_type(r, ind.clone(), u.clone(), t.clone());
    syntax(r, v.clone(), u.clone());
    plain_definition(r, ind.clone());
    let value = r.premise(1, Bus::ConstValue, [ind.clone(), v.clone()]);
    r.eq(value, q);
    r.give_fact(np_view_defn(
        &key,
        c(0),
        ind.clone(),
        u.clone(),
        t.clone(),
        v,
    ));
    r.give_fact(np_view_any(&key, c(0), ind, u, t));
}

/// `c` has no source record of kind `tag` because its slot kind cannot carry one: a `former`
/// entry is a block member (`BlockType`: kind `IND`, tag 0), a `ctor` entry has `ctorOf`
/// (kind `CTOR`, tag 2), an `alias` or `definition` entry has `kind i = .definition` (tag 3)
/// (`NestedSources.lean:71–81`).
fn not_kind(r: &mut Rule<'_>, kind: u32, tag: u32) {
    let key = at_first(r);
    let ind = r.n("c");
    let record = slot(&mut r.s, &r.g, ind.clone());
    let same = r.s.is_zero(&r.g, record.kind - c(kind));
    r.eq(same, c(0));
    r.give_fact(np_view_not(&key, ind, c(tag)));
}

/// No `alias` or `definition` entry (tag 3): `before.1.natOpClass i ≠ 0`
/// (`NestedSources.lean:75`, `:79`).
fn not_natop(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, class, elim] = ["c", "class", "elim"].map(|name| r.n(name));
    r.need(Bus::NatOp, [ind.clone(), class.clone(), elim]);
    let zero = r.s.is_zero(&r.g, class);
    r.eq(zero, c(0));
    r.give_fact(np_view_not(&key, ind, c(3)));
}

/// No `alias` or `definition` entry (tag 3): `before.1.eliminator i = true`
/// (`NestedSources.lean:76`, `:80`).
fn not_elim(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, class] = ["c", "class"].map(|name| r.n(name));
    r.need(Bus::NatOp, [ind.clone(), class, c(1)]);
    r.give_fact(np_view_not(&key, ind, c(3)));
}

/// No source record of any kind: every entry has `∃ q, before.1.constType e.index …` in the
/// context before the block (`NestedSources.lean:68`), and `c` is admitted at or after `first`.
fn not_late(r: &mut Rule<'_>) {
    let key = at_first(r);
    let [ind, tag] = ["c", "tag"].map(|name| r.n(name));
    let record = slot(&mut r.s, &r.g, ind.clone());
    r.le(key[1].clone(), record.rank);
    r.give_fact(np_view_not(&key, ind, tag));
}

/// `Reserved.annotations` (`fv/Spec/TermAdmission/Reserved.lean:38–43`), the branch giving
/// `some arity`: `if n = optParam ∨ n = autoParam then some 2` and
/// `else if n = outParam ∨ n = semiOutParam then some 1`. `h i = some n` is a slot of the context
/// before the block (`rank(c) < first`) whose address is the pinned address of `n`; the two
/// names of a branch are the disjuncts, and at most one pinned address matches.
fn annrole(r: &mut Rule<'_>, arity: u64) {
    let key = at_first(r);
    let ind = r.n("c");
    let record = slot(&mut r.s, &r.g, ind.clone());
    r.lt(record.rank, key[1].clone());
    let mut matches = c(0);
    for (address, count) in hash::reserved::binder_annotations() {
        if count == arity {
            let pin = address.map(E::constant);
            matches = matches + r.s.digest_equal(&r.g, &record.address, &pin);
        }
    }
    r.eq(matches, c(1));
    r.give_fact(np_ann_role(&key, ind, c(arity as u32)));
}

/// `Address(id)` is the pinned `address`.
fn pinned(r: &mut Rule<'_>, id: E, address: hash::Digest) {
    r.need(
        Bus::Address,
        std::iter::once(id).chain(address.map(E::constant)),
    );
}

/// The literal support of `ResolvesAt.nat`/`.string` (`NestedPublicReadings.lean:29–35`) and
/// `InferAt.nat`/`.string` (`NestedPublicInference.lean:52–61`) in the context before the block:
/// `source.natAddress slot = true` (`stringAddress slot = some .stringType`),
/// `source.constType slot 0 type provider`, and `NatSlots source` (`StringSlots source`,
/// `fv/Spec/Rules/Strings.lean:36–47`).
fn lit(r: &mut Rule<'_>, string: bool) {
    let key = at_first(r);
    let [id, t, zero, t_zero, succ, t_succ] =
        ["c", "t", "nat_zero", "t_zero", "nat_succ", "t_succ"].map(|name| r.n(name));
    let address = if string {
        hash::string_address()
    } else {
        hash::nat_address()
    };
    // Keep the existing ranked premises together. Check the sets of all implicit slots,
    // including the two constructors, just as ordinary literal typing does.
    let mut implicit = vec![id.clone(), zero.clone(), succ.clone()];
    pinned(r, id.clone(), address);
    r.premise(0, Bus::ConstType, [id.clone(), c(0), t]);
    // `NatCtorSlot s succ := ∃ c p t, s.natCtorAddress c = some succ ∧ s.constType c 0 t p`.
    pinned(r, zero.clone(), hash::nat_constructor_address(false));
    r.premise(1, Bus::ConstType, [zero, c(0), t_zero]);
    pinned(r, succ.clone(), hash::nat_constructor_address(true));
    r.premise(2, Bus::ConstType, [succ, c(0), t_succ]);
    if string {
        // `StringSlot s pin arity := ∃ c p, stringConstant s c pin arity p`, with
        // `stringConstant env c pin arity provider := env.stringAddress c = some pin ∧
        // env.constType c arity (env.slotType c) provider`.
        for (index, (name, address, arity)) in [
            ("string_of_list", hash::string_of_list_address(), 0),
            ("list_nil", hash::list_nil_address(), 1),
            ("list_cons", hash::list_cons_address(), 1),
            ("char_of_nat", hash::char_of_nat_address(), 0),
        ]
        .into_iter()
        .enumerate()
        {
            let member = r.n(name);
            implicit.push(member.clone());
            pinned(r, member.clone(), address);
            let ty = slot(&mut r.s, &r.g, member.clone()).ty;
            r.premise(3 + index, Bus::ConstType, [member, c(arity), ty]);
        }
    }
    for member in implicit {
        r.implicit_pin(member);
    }
    r.give_fact(np_lit(&key, c(u32::from(string)), id));
}

/// The member entry `NpMem(K, t, …)` of the row's fields.
fn read_mem(r: &mut Rule<'_>, key: &Key) -> [E; 6] {
    let fields = ["t", "slot", "nidx", "nctors", "type", "typer"].map(|name| r.n(name));
    let [t, slot_id, nidx, nctors, ty, typer] = fields.clone();
    r.need_fact(np_mem(key, t, slot_id, nidx, nctors, ty, typer));
    fields
}

/// `formerView = src.environment ++ [thmInfo ⟨num f, formals nu, encode f.type⟩ | f ∈ formers]`
/// (`NestedPublicLayout.lean:52–60`, `typedEntry`/`extendView`, `NestedPublicWalk.lean:20–25`):
/// block former `t` resolves from view F1 at arity `nu`, with its raw stored type
/// (`docs/nested-public/contract.md` §0 "View representation").
fn blk_former(r: &mut Rule<'_>) {
    let key = ["block", "first"].map(|name| r.n(name));
    let h = super::header::read_hdr(r, key.clone());
    let [_, slot_id, _, _, ty, _] = read_mem(r, &key);
    r.give_fact(np_view_any(&key, c(1), slot_id, h.get("nu"), ty));
}

/// `ctorView` adds `thmInfo ⟨num k, formals nu, encode k.type⟩` for the constructors (view C2), and
/// `F = (src.environment.pushDelta (blockConstants sh) w.tables).find?` sees the block
/// constructor as `.ctorInfo c.1 p.nP c.2 g.1` (`CL:Kernel/Install.lean:31–33`).
fn blk_ctor(r: &mut Rule<'_>) {
    let key = ["block", "first"].map(|name| r.n(name));
    let h = super::header::read_hdr(r, key.clone());
    let [t, j, slot_id, nf, ty, typer] =
        ["t", "j", "slot", "nf", "type", "typer"].map(|name| r.n(name));
    r.need_fact(np_ctor_e(
        &key,
        t,
        j,
        slot_id.clone(),
        nf.clone(),
        ty.clone(),
        typer,
    ));
    r.give_fact(np_view_any(
        &key,
        c(2),
        slot_id.clone(),
        h.get("nu"),
        ty.clone(),
    ));
    r.give_fact(np_fctor(&key, slot_id, h.get("nu"), ty, h.get("np"), nf));
}

/// `generatedView base cvs` with `generatedConsts recs gtys = [{rc.cvR with type := gty}]`
/// (`NestedPublicRelaxedCertificate.lean:58–64`): recursor `r` resolves from view G3 at
/// `recursorFormals` (`nu + L`) with its generated type.
fn gen_rec(r: &mut Rule<'_>) {
    let key = ["block", "first"].map(|name| r.n(name));
    let h = super::header::read_hdr(r, key.clone());
    let [index, slot_id, nidx, tgt, nrules, ty, cls, gty] =
        ["r", "slot", "nidx", "tgt", "nrules", "type", "cls", "gty"].map(|name| r.n(name));
    r.need_fact(np_rec_e(
        &key,
        index,
        slot_id.clone(),
        nidx,
        tgt,
        nrules,
        ty,
        cls,
        gty.clone(),
    ));
    r.give_fact(np_view_any(
        &key,
        c(3),
        slot_id,
        h.get("nu") + h.get("large"),
        gty,
    ));
}

/// A slot of the context before the block at any stage `s ≤ 3` (`withTypes` and `auxTypes`
/// change only block entries, `Block.lean:83–106`, `NestedPublicData.lean:52–76`):
/// `Inert.family` (`stage.1.constType i arity template provider`, `stage.2.isInd i = true`,
/// `isInd` being slot kind `IND`, `RecursorRows.lean:8`) or `Inert.constant` (`constType`,
/// `kind i = .axiomSlot ∨ kind i = .opaqueSlot`, `eliminator i = false`, `natOpClass i = 0`)
/// (`NestedLiteral.lean:37–46`).
fn stage_src(r: &mut Rule<'_>, family: bool) {
    let key = at_first(r);
    let [s, ind, u, t] = ["s", "c", "u", "t"].map(|name| r.n(name));
    r.lt(s.clone(), c(4));
    r.premise(0, Bus::ConstType, [ind.clone(), u, t]);
    let record = slot(&mut r.s, &r.g, ind.clone());
    if family {
        r.eq(record.kind, c(IND));
    } else {
        let axiom = r.s.is_zero(&r.g, record.kind.clone() - c(AXIOM));
        let opaque = r.s.is_zero(&r.g, record.kind - c(OPAQUE));
        r.eq(axiom + opaque, c(1));
        r.need(Bus::NatOp, [ind.clone(), c(0), c(0)]);
    }
    r.give_fact(np_stage(&key, s, ind, c(u32::from(family))));
}

/// `Inert.family` for block former `t` at the stages that type it: `formerStage`, `ctorStage`
/// and `ruleStage` (`s = 1, 2, 3`) list the formers with `constType` and set `isInd = true`
/// (`NestedLiteral.lean:18–25`, `Block.lean:92–93, 106`).
fn stage_blk(r: &mut Rule<'_>) {
    let key = ["block", "first"].map(|name| r.n(name));
    let s = r.n("s");
    r.lt(c(0), s.clone());
    r.lt(s.clone(), c(4));
    let [_, slot_id, ..] = read_mem(r, &key);
    r.give_fact(np_stage(&key, s, slot_id, c(1)));
}
