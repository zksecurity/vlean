import Proof.K.Nested.View.BlockType
import Proof.K.Nested.View.Definitions

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Agreement between the authenticated source groups and the prior
declaration context. Group membership, prior types and constructor order
are needed only for a member that is already typed before the block.
The same batch may also request members of later blocks. -/
structure SourceTables (events : List Event) (d : Decoders) (before : Context)
    (tables : J0.Digest → SourceGroup) (groups : List SourceGroup)
    (ctors : Nat → List Constant) : Prop where
  blocks : BlockMembers events d tables
  positions : CtorPositions events d ctors
  present : ∀ {root u np count i id},
    root.length = 8 → ((249, blockMessage root u np count i id), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot id) → tables root ∈ groups
  member : ∀ {root u np count i id m},
    root.length = 8 → ((249, blockMessage root u np count i id), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot id) →
    (tables root).members[i.val]? = some m → m.former.index = d.slot id →
    ctors (d.slot id) = m.ctors ∧
    (∀ n t q, before.1.constType (d.slot id) n t q → t = m.former.type) ∧
    (∀ j nc recursion rank, ((84, [id, np, j, nc, recursion, rank]), (1 : F)) ∈ events →
      j.val = m.numIndices ∧ nc.val = m.ctors.length ∧ recursion.val = (tables root).recursive.toNat)
  constructorType : ∀ {id parent j ctor},
    ((86, [id, parent, j]), (1 : F)) ∈ events →
    (ctors (d.slot parent))[j.val]? = some ctor →
    ∀ n t q, before.1.constType (d.slot id) n t q → t = ctor.type

/-- Ranked data from the earlier declaration table. Its providers have
bounded rank fields, permitting the checked differences to be lifted to Nat. -/
structure SourceData (events : List Event) (d : Decoders) (before : Context) : Prop where
  ind : ∀ {id np ni nc rec rank}, ((84, [id, np, ni, nc, rec, rank]), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot id) → rank.val < 2 ^ 28 ∧ before.2.indData (d.slot id) np.val ni.val nc.val rec.val
  ctor : ∀ {id np nf rank}, ((85, [id, np, nf, rank]), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot id) → rank.val < 2 ^ 28 ∧ before.2.ctorData (d.slot id) np.val nf.val rank.val
  owner : ∀ {id parent j}, ((86, [id, parent, j]), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot id) → before.2.ctorOf (d.slot id) (d.slot parent) j.val ∧
      TermAdmission.HasType before (d.slot parent)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {r : Frame} {tables : J0.Digest → SourceGroup}
  {groups : List SourceGroup} {ctors : Nat → List Constant}

/-- NpViewInd reconstructs the literal SourceEntry and both name arrays.
The arrays use raw `const(_, [])` terms, as in the certificate contract. -/
def SourceInd (d : Decoders) (traces : List (Option Trace))
    (before : Context) (groups : List SourceGroup)
    (id u ty np ni all ctors : F) : Prop :=
  ∃ g m, SourceRecord before groups (d.slot id) u.val (readExpr d traces ty) (.former g m) ∧
    g.numParams = np.val ∧ m.numIndices = ni.val ∧
    Arrays.readArray d traces all = g.members.map (fun x => .const x.former.index []) ∧
    Arrays.readArray d traces ctors = m.ctors.map (fun x => .const x.index [])

def SourceCtor (d : Decoders) (traces : List (Option Trace))
    (before : Context) (groups : List SourceGroup)
    (id u ty np nf parent : F) : Prop :=
  ∃ g m ctor j, SourceRecord before groups (d.slot id) u.val (readExpr d traces ty)
    (.ctor g m ctor j nf.val) ∧ g.numParams = np.val ∧ m.former.index = d.slot parent

theorem srcInd_of_live (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    (live : Active params events srcInd r)
    (history : Prefix key params pvs traces events d before (cell r.cur 131).val)
    (table : SourceTables events d before tables groups ctors) (data : SourceData events d before)
    (reader : d.readLevels = Arrays.readLevels traces) :
    SourceInd d traces before groups (cell r.cur 97) (cell r.cur 158) (cell r.cur 149)
      (cell r.cur 143) (cell r.cur 140) (cell r.cur 83) (cell r.cur 124) := by
  have same : cell r.cur 161 = cell r.cur 131 := live.column (col := 161) (rhs := c 131) (by decide)
  have ty := constType_of_live store live (first := 161) (same.symm ▸ history)
    (slot := 97) (ty := 149) (rank := 174) (lo := 175) (arity := c 158) (by decide) (by decide) (by decide)
  have typeSyntax := syntax_of_live store live (start := 149) (lo := 177) (arity := c 158)
    (diff := (c 156 *ₑ k (-1)) +ₑ c 158) (by decide) (by decide) (by decide) (by decide)
    (by simp only [total]; grind)
  let root := L.cols r.cur 166 8
  have memberReq : ((249, blockMessage root (cell r.cur 158) (cell r.cur 143) (cell r.cur 121)
      (cell r.cur 134) (cell r.cur 97)), (1 : F)) ∈ events :=
    live.request (bus := 249) (message := (List.range' 166 8).map c ++ [c 158, c 143, c 121, c 134, c 97])
      (by decide)
  have allReq : ((251, allMessage root (cell r.cur 121) (cell r.cur 131) (cell r.cur 121) (cell r.cur 83)),
      (1 : F)) ∈ events :=
    live.request (bus := 251) (message := (List.range' 166 8).map c ++ [c 121, c 131, c 121, c 83]) (by decide)
  have indReq : ((84, [cell r.cur 97, cell r.cur 143, cell r.cur 140, cell r.cur 137, cell r.cur 146,
      cell r.cur 179]), (1 : F)) ∈ events :=
    live.request (bus := 84) (message := [c 97, c 143, c 140, c 137, c 146, c 179]) (by decide)
  have ind := data.ind indReq ⟨_, _, _, ty.2⟩
  have _rank := earlier live (first := 161) (q := c 179) (lo := 180) (by decide) ind.1
  obtain ⟨arity, np, count, m, memberAt, slot⟩ := table.blocks (by simp [root]) memberReq
  obtain ⟨ctorOrder, typeEq, metadata⟩ :=
    table.member (by simp [root]) memberReq ⟨_, _, _, ty.2⟩ memberAt slot
  obtain ⟨ni, nc, rec⟩ := metadata _ _ _ _ indReq
  have typed := ty.2
  have typeMatch := typeEq _ _ _ typed
  change before.1.constType (d.slot (cell r.cur 97)) (cell r.cur 158).val _ _ at typed
  rw [← slot, ← arity, typeMatch] at typed
  simp only [total] at typeSyntax
  rw [typeMatch, ← arity] at typeSyntax
  have caps := ind.2
  rw [← slot, ← np, ni, nc, rec] at caps
  have all := (all_of_request store checked reader table.blocks (by simp [root]) allReq).1
  have cs := (ctorList_of_request store checked reader table.positions
    (live.request (bus := 252) (message := [c 97, c 137, c 124]) (by decide))).1
  simp only [total] at cs
  rw [← count, List.take_length] at all
  rw [ctorOrder, nc, List.take_length] at cs
  exact ⟨tables root, m, ⟨⟨⟨_, typed⟩, typeSyntax,
    table.present (by simp [root]) memberReq ⟨_, _, _, ty.2⟩, List.mem_of_getElem? memberAt, caps⟩,
    slot, arity, typeMatch.symm⟩, np, ni.symm, all, cs⟩

theorem srcCtor_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events srcCtor r)
    (history : Prefix key params pvs traces events d before (cell r.cur 93).val)
    (table : SourceTables events d before tables groups ctors) (data : SourceData events d before)
    (owner : Slot.checkOwner key = true) :
    SourceCtor d traces before groups (cell r.cur 126) (cell r.cur 165)
      (cell r.cur 156) (cell r.cur 153) (cell r.cur 150) (cell r.cur 99) := by
  have same : cell r.cur 168 = cell r.cur 93 := live.column (col := 168) (rhs := c 93) (by decide)
  have ty := constType_of_live store live (first := 168) (same.symm ▸ history)
    (slot := 126) (ty := 156) (rank := 181) (lo := 182) (arity := c 165) (by decide) (by decide) (by decide)
  have typeSyntax := syntax_of_live store live (start := 156) (lo := 184) (arity := c 165)
    (diff := (c 163 *ₑ k (-1)) +ₑ c 165) (by decide) (by decide) (by decide) (by decide)
    (by simp only [total]; grind)
  let root := L.cols r.cur 173 8
  have memberReq : ((249, blockMessage root (cell r.cur 165) (cell r.cur 153) (cell r.cur 90)
      (cell r.cur 96) (cell r.cur 99)), (1 : F)) ∈ events :=
    live.request (bus := 249) (message := (List.range' 173 8).map c ++ [c 165, c 153, c 90, c 96, c 99])
      (by decide)
  have parentReq : ((86, [cell r.cur 126, cell r.cur 99, cell r.cur 123]), (1 : F)) ∈ events :=
    live.request (bus := 86) (message := [c 126, c 99, c 123]) (by decide)
  have ctorReq : ((85, [cell r.cur 126, cell r.cur 153, cell r.cur 150, cell r.cur 188]), (1 : F)) ∈ events :=
    live.request (bus := 85) (message := [c 126, c 153, c 150, c 188]) (by decide)
  have dataAtRank := data.ctor ctorReq ⟨_, _, _, ty.2⟩
  have _rank := earlier live (first := 168) (q := c 188) (lo := 189) (by decide) dataAtRank.1
  have slotRead := live.record (bus := 7) (start := 99) (width := 24) (by decide)
  change ((7, cell r.cur 99 :: cell r.cur 100 :: cell r.cur 101 :: cell r.cur 102 :: cell r.cur 103 ::
    cell r.cur 104 :: cell r.cur 105 :: cell r.cur 106 :: _), (1 : F)) ∈ events at slotRead
  have parent := Slot.owner_of_request store.batch owner slotRead
  have _parentEarlier := earlier live (first := 93) (q := c 106) (lo := 186) (by decide) parent.rankBound
  obtain ⟨arity, np, _, m, memberAt, parentSlot⟩ := table.blocks (by simp [root]) memberReq
  obtain ⟨ctorOf, prior⟩ := data.owner parentReq ⟨_, _, _, ty.2⟩
  have ctorOrder := (table.member (by simp [root]) memberReq prior memberAt parentSlot).1
  obtain ⟨ctor, atIndex, slot⟩ := table.positions parentReq
  have typeMatch := table.constructorType parentReq atIndex _ _ _ ty.2
  rw [ctorOrder] at atIndex
  have typed := ty.2
  change before.1.constType (d.slot (cell r.cur 126)) (cell r.cur 165).val _ _ at typed
  rw [← slot, ← arity, typeMatch] at typed
  simp only [total] at typeSyntax
  rw [← arity, typeMatch] at typeSyntax
  have ctorData := dataAtRank.2
  rw [← slot, ← np] at ctorData
  rw [← slot, ← parentSlot] at ctorOf
  exact ⟨tables root, m, ctor, (cell r.cur 123).val,
    ⟨⟨⟨_, typed⟩, typeSyntax, table.present (by simp [root]) memberReq prior,
      List.mem_of_getElem? memberAt,
      atIndex, ctorOf, ⟨_, ctorData⟩⟩, slot, arity, typeMatch.symm⟩, np, parentSlot⟩

theorem viewInd_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) {b first level i u ty np ni all cs : F}
    (history : Prefix key params pvs traces events d before first.val)
    (table : SourceTables events d before tables groups ctors) (data : SourceData events d before)
    (reader : d.readLevels = Arrays.readLevels traces)
    (sent : ((241, [b, first, level, i, u, ty, np, ni, all, cs]), (1 : F)) ∈ events) :
    level = 0 ∧ SourceInd d traces before groups i u ty np ni all cs := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus241) (by simp [buses]) (by decide) sent
  have same : row = srcInd := List.mem_singleton.mp among
  subst row
  simp only [srcInd, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  exact ⟨rfl, srcInd_of_live store checked live history table data reader⟩

theorem viewCtor_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) {b first level i u ty np nf parent : F}
    (history : Prefix key params pvs traces events d before first.val)
    (table : SourceTables events d before tables groups ctors) (data : SourceData events d before)
    (owner : Slot.checkOwner key = true)
    (sent : ((242, [b, first, level, i, u, ty, np, nf, parent]), (1 : F)) ∈ events) :
    level = 0 ∧ SourceCtor d traces before groups i u ty np nf parent := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus242) (by simp [buses]) (by decide) sent
  have same : row = srcCtor := List.mem_singleton.mp among
  subst row
  simp only [srcCtor, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  exact ⟨rfl, srcCtor_of_live store live history table data owner⟩

end VLean.K.Nested.View
