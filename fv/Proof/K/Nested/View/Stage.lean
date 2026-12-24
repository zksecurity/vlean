import Proof.TermAdmission.Publication
import Proof.K.Nested.View.Rows
import Proof.Families.NestedPublicLookups
import Proof.Families.NestedSourceEnv
import Spec.Rules.Families.NestedPublicWalk
import Spec.TermAdmission.PointDeclarations

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active record tagTests)
open LevelNorm (need on)
open FamilySoundness.NestedSourceEnv (former_entry)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The source stage and definition rows first establish that the slot has
a type in this prefix. The same batch may also read slots of the new block. -/
structure SourceObservations (before : Context) (d : Decoders) (events : List Event) : Prop where
  axiomSlot : ∀ {i tail}, ((7, i :: 0 :: tail), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot i) → before.1.kind (d.slot i) = .axiomSlot
  opaqueSlot : ∀ {i tail}, ((7, i :: 3 :: tail), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot i) → before.1.kind (d.slot i) = .opaqueSlot
  definition : ∀ {i tail}, ((7, i :: 1 :: tail), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot i) → before.1.kind (d.slot i) = .definition
  inductiveSlot : ∀ {i tail}, ((7, i :: 4 :: tail), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot i) → before.2.isInd (d.slot i) = true
  natOp : ∀ {i cls elim}, ((147, [i, cls, elim]), (1 : F)) ∈ events →
    TermAdmission.HasType before (d.slot i) → before.1.natOpClass (d.slot i) = cls.val ∧ before.1.eliminator (d.slot i) = (elim != 0)

/-- At the key of the enclosing certificate, the member request opens the
indicated entry in the public block. The row also carries the translated
type for other families of rules, which the View rules never inspect. -/
def MemberReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) : Prop :=
  ∀ {i slot ni nc ty typer}, ((226, [b, first, i, slot, ni, nc, ty, typer]), (1 : F)) ∈ events →
    ∃ m, p.original.members[i.val]? = some m ∧ m.former.index = d.slot slot ∧
      m.numIndices = ni.val ∧ m.ctors.length = nc.val ∧ m.former.type = readExpr d traces ty

def stageContext (before : Context) (p : PublicBlock) (roles : Roles) (s : Nat) : Context :=
  match s with
  | 0 => before
  | 1 => formerStage before p roles
  | 2 => ctorStage before p roles
  | _ => ruleStage before p roles

/-- Freshness is the declaration admission condition at the prefix, applied
to original and auxiliary slots before any of the stages is installed. -/
structure StageLayout (before : Context) (p : PublicBlock) : Prop where
  fresh : ∀ x ∈ p.constants, Core.Admission.Fresh before x.index
  originalDistinct : (p.original.entries.map (·.constant.index)).Nodup
  auxiliaryApart : ∀ a ∈ p.auxiliary, ∀ e ∈ p.original.entries, a.constant.index ≠ e.constant.index

/-- The head facts consumed by the two constant-spine constructors of
`PublicCheck.Inert`. The stage's own type fact, including its provider,
is retained even though NpStage has no provider field. -/
def StageHead (stage : Context) (i : Nat) (family : Bool) : Prop :=
  ∃ n ty q, stage.1.constType i n ty q ∧
    if family then stage.2.isInd i = true else
      (stage.1.kind i = .axiomSlot ∨ stage.1.kind i = .opaqueSlot) ∧
        stage.1.eliminator i = false ∧ stage.1.natOpClass i = 0

theorem StageHead.inert {stage : Context} {i : Nat} {family : Bool} {e : VLean.Expr}
    {us : List Level} {args : List VLean.Expr}
    (h : StageHead stage i family) (spine : Spine e (.const i us) args) : Inert stage e := by
  obtain ⟨n, ty, q, ht, h⟩ := h
  cases family
  · exact .constant _ _ _ _ _ _ _ spine ht h.1 h.2.1 h.2.2
  · exact .family _ _ _ _ _ _ _ spine ht h

private theorem sourceHead_staged {before : Context} {p : PublicBlock} {roles : Roles}
    {i s : Nat} {family : Bool}
    (layout : StageLayout before p) (inside : s < 4)
    (h : StageHead before i family) : StageHead (stageContext before p roles s) i family := by
  obtain ⟨n, ty, q, ht, hf⟩ := h
  have orig : p.original.entries.find? (fun e => e.constant.index == i) = none := by
    apply List.find?_eq_none.mpr
    intro e mem hit
    have same : e.constant.index = i := by simpa using hit
    have new : e.constant ∈ p.constants :=
      List.mem_append_left _ (List.mem_map_of_mem mem)
    exact layout.fresh _ new _ _ _ (same ▸ ht)
  have aux : p.auxiliary.find? (fun a => a.constant.index == i) = none := by
    apply List.find?_eq_none.mpr
    intro a mem hit
    have same : a.constant.index = i := by simpa using hit
    have new : a.constant ∈ p.constants :=
      List.mem_append_right _ (List.mem_map_of_mem mem)
    exact layout.fresh _ new _ _ _ (same ▸ ht)
  have sameFacts (entries : List Families.Entry) :
      StageHead (withTypes before p.original roles entries) i family := by
    refine ⟨n, ty, q, .inl ht, ?_⟩
    cases family <;> simpa [withTypes, orig] using hf
  have stageCases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases stageCases with rfl | rfl | rfl | rfl
  · exact ⟨n, ty, q, ht, hf⟩
  · exact sameFacts _
  · exact sameFacts _
  · refine ⟨n, ty, q, .inl (.inl ht), ?_⟩
    cases family <;> simpa [stageContext, ruleStage, PublicBlock.staged, PublicBlock.auxTypes,
      withTypes, aux, orig] using hf

private theorem blockHead_staged {before : Context} {p : PublicBlock} {roles : Roles}
    {i s : Nat}
    (layout : StageLayout before p) (low : 0 < s) (high : s < 4)
    {member : Families.Member} (hit : p.original.members[i]? = some member) :
    StageHead (stageContext before p roles s) member.former.index true := by
  let e : Families.Entry := ⟨member.former, .former i, p.original.numUniverses⟩
  have mem : e ∈ p.original.entries := former_entry hit
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  have orig : p.original.entries.find? (fun x => x.constant.index == member.former.index) =
      some e := FamilySoundness.NestedPublicLookups.find?_nodup_at
        (fun x : Families.Entry => x.constant.index) _ layout.originalDistinct hj
  have aux : p.auxiliary.find? (fun a => a.constant.index == member.former.index) = none := by
    apply List.find?_eq_none.mpr
    intro a ha same
    exact layout.auxiliaryApart a ha e mem (by simpa [e] using same)
  have inFormers : e ∈ p.original.formers :=
    List.mem_map.mpr ⟨(member, i), List.mk_mem_zipIdx_iff_getElem?.mpr hit, rfl⟩
  have typed (entries : List Families.Entry) (inEntries : e ∈ entries) :
      StageHead (withTypes before p.original roles entries) member.former.index true :=
    ⟨p.original.numUniverses, member.former.type, 0,
      .inr ⟨e, inEntries, rfl, rfl, rfl⟩, by simp [withTypes, orig, e]⟩
  have stageCases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases stageCases with rfl | rfl | rfl
  · exact typed _ inFormers
  · exact typed _ (List.mem_append_left _ inFormers)
  · refine ⟨p.original.numUniverses, member.former.type, 0, .inl (.inr ⟨e, mem, rfl, rfl, rfl⟩), ?_⟩
    simp [stageContext, ruleStage, PublicBlock.staged, PublicBlock.auxTypes, withTypes, orig, aux, e]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem stageUpper {row : LevelNorm.Member} {r : Frame}
    (live : Active params events row r) {s lo : Nat}
    (bound : LevelNorm.natural row.selector s ∈ row.splits)
    (slack : splitAt row.selector (k 3 +ₑ (c s *ₑ k (-1))) lo ∈ row.splits) :
    (cell r.cur s).val < 4 := by
  have le := Expressions.le28 (left := cell r.cur s) (right := (3 : F))
    (live.natBound bound) (live.bound slack live.live) (by simp only [splitAt, total]; grind)
  change (cell r.cur s).val ≤ 3 at le
  omega

theorem stage_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    {before : Context} {p : PublicBlock} {roles : Roles} {b first s i fam : F}
    (history : Prefix key params pvs traces events d before first.val)
    (source : SourceObservations before d events)
    (members : MemberReads events d traces b first p) (layout : StageLayout before p)
    (sent : ((246, [b, first, s, i, fam]), (1 : F)) ∈ events) :
    s.val < 4 ∧
      ((fam = 1 ∧ StageHead (stageContext before p roles s.val) (d.slot i) true) ∨
       (fam = 0 ∧ StageHead (stageContext before p roles s.val) (d.slot i) false)) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus246) (by simp [buses]) (by decide) sent
  simp only [bus246, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  all_goals
    simp only [stageSrcFamily, stageSrcStuck, stageBlk, member, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := msg
  · have upper := stageUpper live (s := 117) (lo := 137) (by decide) (by decide)
    have atFirst : cell r.cur 132 = cell r.cur 114 := live.column (col := 132) (rhs := c 114) (by decide)
    have ty := constType_of_live store live (first := 132) (history := atFirst.symm ▸ history)
      (slot := 90) (ty := 120) (rank := 139) (lo := 140) (arity := c 129) (by decide) (by decide) (by decide)
    have slot := live.record (bus := 7) (start := 90) (width := 24) (by decide)
    change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at slot
    rw [show cell r.cur 91 = 4 from live.column (col := 91) (rhs := k 4) (by decide)] at slot
    exact ⟨upper, .inl ⟨rfl, sourceHead_staged layout upper ⟨_, _, _, ty.2, source.inductiveSlot slot ⟨_, _, _, ty.2⟩⟩⟩⟩
  · have upper := stageUpper live (s := 117) (lo := 137) (by decide) (by decide)
    have atFirst : cell r.cur 132 = cell r.cur 114 := live.column (col := 132) (rhs := c 114) (by decide)
    have ty := constType_of_live store live (first := 132) (history := atFirst.symm ▸ history)
      (slot := 90) (ty := 120) (rank := 139) (lo := 140) (arity := c 129) (by decide) (by decide) (by decide)
    have ax := live.poly (e := c 91 *ₑ c 142) (by decide)
    have op := live.poly (e := (k (-3) +ₑ c 91) *ₑ c 144) (by decide)
    have sum := live.poly (e := .sub (c 142 +ₑ c 144) (k 1)) (by decide)
    simp only [total] at ax op sum
    have tag : cell r.cur 91 = 0 ∨ cell r.cur 91 = 3 := by
      by_cases zero : cell r.cur 91 = 0
      · exact .inl zero
      by_cases isOpaque : cell r.cur 91 = 3
      · exact .inr isOpaque
      have ax0 := ((babyBear_mul_eq_zero _ _).mp ax).resolve_left zero
      have op0 := ((babyBear_mul_eq_zero _ _).mp op).resolve_left (by grind)
      rw [ax0, op0] at sum
      exact ((by decide : (0 : F) + 0 - 1 ≠ 0) sum).elim
    have slot := live.record (bus := 7) (start := 90) (width := 24) (by decide)
    change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at slot
    have kind : before.1.kind (d.slot (cell r.cur 90)) = .axiomSlot ∨
        before.1.kind (d.slot (cell r.cur 90)) = .opaqueSlot := by
      rcases tag with h | h <;> rw [h] at slot
      · exact .inl (source.axiomSlot slot ⟨_, _, _, ty.2⟩)
      · exact .inr (source.opaqueSlot slot ⟨_, _, _, ty.2⟩)
    have cls := source.natOp (live.request (bus := 147) (message := [c 90, k 0, k 0]) (by decide)) ⟨_, _, _, ty.2⟩
    exact ⟨upper, .inr ⟨rfl, sourceHead_staged layout upper ⟨_, _, _, ty.2, kind, cls.2, cls.1⟩⟩⟩
  · have upper := stageUpper live (s := 99) (lo := 149) (by decide) (by decide)
    have low := Expressions.le28 (left := (1 : F)) (right := cell r.cur 99) (by decide)
      (live.bound (s := splitAt 82 (k (-1) +ₑ c 99) 147) (by decide) live.live)
      (by simp only [splitAt, total]; grind)
    obtain ⟨m, hm, slot, _, _, _⟩ := members
      (live.request (bus := 226) (message := [c 83, c 90, c 126, c 102, c 96, c 93, c 129, c 138]) (by decide))
    refine ⟨upper, .inl ⟨rfl, ?_⟩⟩
    simp only [total] at slot hm
    rw [← slot]
    exact blockHead_staged layout low upper hm

end VLean.K.Nested.View
