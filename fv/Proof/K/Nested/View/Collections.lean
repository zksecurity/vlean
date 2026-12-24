import Proof.K.Nested.View.Rows
import Proof.K.Slot.Owner

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Judgment.Application (Store)
open Judgment.Normal (record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Each constructor request is read at the requested ordinal in the
authenticated declaration table of its parent. -/
def CtorPositions (events : List Event) (d : Decoders) (ctors : Nat → List Constant) : Prop :=
  ∀ {kid parent j}, ((86, [kid, parent, j]), (1 : F)) ∈ events →
    ∃ ctor, (ctors (d.slot parent))[j.val]? = some ctor ∧ ctor.index = d.slot kid

def blockMessage (root : J0.Digest) (u np count i id : F) : List F :=
  root ++ [u, np, count, i, id]

/-- Meaning of the authenticated source-member address, established by
`blockType_of_request`. Each root denotes one group across its requests. -/
def BlockMembers (events : List Event) (d : Decoders) (groups : J0.Digest → SourceGroup) : Prop :=
  ∀ {root u np count i id}, root.length = 8 →
    ((249, blockMessage root u np count i id), (1 : F)) ∈ events →
    let g := groups root
    g.numUniverses = u.val ∧ g.numParams = np.val ∧ g.members.length = count.val ∧
      ∃ m, g.members[i.val]? = some m ∧ m.former.index = d.slot id

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem ctorList_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    {ctors : Nat → List Constant} (positions : CtorPositions events d ctors) {id j cs : F}
    (sent : ((252, [id, j, cs]), (1 : F)) ∈ events) :
    Arrays.readArray d traces cs =
      ((ctors (d.slot id)).take j.val).map (fun x => .const x.index []) ∧
      j.val ≤ (ctors (d.slot id)).length := by
  induction size : j.val using Nat.strong_induction_on generalizing j cs with
  | ind _ ih =>
    obtain ⟨row, among, r, live, msg⟩ :=
      viewProvider store.batch checked (rows := bus252) (by simp [buses]) (by decide) sent
    simp only [bus252, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [ctorListNil, ctorListStep, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
    · subst_vars
      exact ⟨array_nil store live (start := 107) (by decide) (by decide), Nat.zero_le _⟩
    · subst_vars
      have step := valAddOne (live.natBound (col := 114) (by decide))
      have older := ih _ (by omega : (cell r.cur 114).val < _)
        (live.request (bus := 252) (message := [c 83, c 114, c 147]) (by decide)) rfl
      obtain ⟨entry, atIndex, slot⟩ := positions
        (live.request (bus := 86) (message := [c 117, c 83, c 114]) (by decide))
      have snoc := array_snoc store live (start := 107) (prior := 147) (entry := 154)
        (by decide) (by decide) (by decide) (by decide)
      have node := const_nil store live (start := 154) (slot := 117) (levels := 141)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) reader
      simp only [total] at older atIndex slot
      rw [step, snoc, older.1, node, ← slot, List.take_add_one, atIndex, Option.toList_some, List.map_append]
      exact ⟨rfl, Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp atIndex).1⟩

def allMessage (root : J0.Digest) (count first j xs : F) : List F :=
  root ++ [count, first, j, xs]

/-- The extra guard on an all-prefix step is a comparison with the
member's own admission rank, read from its authenticated slot record. -/
theorem allStep_member_earlier (batch : Batch key params pvs heights traces events)
    (owner : Slot.checkOwner key = true) {r : Frame}
    (live : Judgment.Normal.Active params events allStep r) :
    (cell r.cur 97).val < (cell r.cur 117).val := by
  have sent := live.record (bus := 7) (start := 90) (width := 24) (by decide)
  change ((7, cell r.cur 90 :: cell r.cur 91 :: cell r.cur 92 :: cell r.cur 93 :: cell r.cur 94 ::
    cell r.cur 95 :: cell r.cur 96 :: cell r.cur 97 :: _), (1 : F)) ∈ events at sent
  have bound := (Slot.owner_of_request batch owner sent).rankBound
  exact (Range.lt28 bound (live.natBound (col := 117) (by decide))
    (live.bound (s := splitAt 61 ((k (-1) +ₑ (c 97 *ₑ k (-1))) +ₑ c 117) 159)
      (by decide) live.live) (by simp only [splitAt, total]; grind)).1

theorem all_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (reader : d.readLevels = Arrays.readLevels traces)
    {groups : J0.Digest → SourceGroup} (members : BlockMembers events d groups)
    {root : J0.Digest} (width : root.length = 8) {count first j xs : F}
    (sent : ((251, allMessage root count first j xs), (1 : F)) ∈ events) :
    Arrays.readArray d traces xs =
      ((groups root).members.take j.val).map (fun x => .const x.former.index []) ∧
      j.val ≤ (groups root).members.length := by
  induction size : j.val using Nat.strong_induction_on generalizing j xs with
  | ind _ ih =>
    obtain ⟨row, among, r, live, msg⟩ :=
      viewProvider store.batch checked (rows := bus251) (by simp [buses]) (by decide) sent
    simp only [bus251, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · have parts : L.cols r.cur 96 8 ++ [cell r.cur 90, cell r.cur 93, 0, cell r.cur 83] =
          root ++ [count, first, j, xs] := msg
      obtain ⟨_, tail⟩ := List.append_inj parts (by simpa using width.symm)
      simp only [List.cons.injEq, and_true] at tail
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tail
      subst_vars
      exact ⟨array_nil store live (start := 83) (by decide) (by decide), Nat.zero_le _⟩
    · have parts : L.cols r.cur 151 8 ++ [cell r.cur 114, cell r.cur 117, 1 + cell r.cur 120, cell r.cur 83] =
          root ++ [count, first, j, xs] := msg
      obtain ⟨rfl, tail⟩ := List.append_inj parts (by simpa using width.symm)
      simp only [List.cons.injEq, and_true] at tail
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tail
      subst_vars
      have step := valAddOne (live.natBound (col := 120) (by decide))
      have sentPrev : ((251, allMessage (L.cols r.cur 151 8)
          (cell r.cur 114) (cell r.cur 117) (cell r.cur 120) (cell r.cur 132)), (1 : F)) ∈ events :=
        live.request (bus := 251) (message := (List.range' 151 8).map c ++ [c 114, c 117, c 120, c 132])
          (by decide)
      have older := ih _ (by omega : (cell r.cur 120).val < _) sentPrev rfl
      have sentMember : ((249, blockMessage (L.cols r.cur 151 8)
          (cell r.cur 139) (cell r.cur 129) (cell r.cur 114) (cell r.cur 120) (cell r.cur 90)), (1 : F)) ∈ events :=
        live.request (bus := 249) (message := (List.range' 151 8).map c ++ [c 139, c 129, c 114, c 120, c 90])
          (by decide)
      obtain ⟨_, _, _, entry, atIndex, slot⟩ := members (by simp) sentMember
      have snoc := array_snoc store live (start := 83) (prior := 132) (entry := 142)
        (by decide) (by decide) (by decide) (by decide)
      have node := const_nil store live (start := 142) (slot := 90) (levels := 123)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) reader
      rw [step, snoc, older.1, node, ← slot, List.take_add_one, atIndex, Option.toList_some, List.map_append]
      exact ⟨rfl, Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp atIndex).1⟩

end VLean.K.Nested.View
