import Proof.K.Judgment.Rule

/-! The definition and opaque admission rows use the same registers for
their premises. Both read a slot with a body, and both check that body
before the admission rank. -/

set_option autoImplicit false
namespace VLean.K.Point.Definition

open Swirl Expressions ExportCore Judgment
open JudgmentRouting (HasProvider IsJudgmentBus)
open private optional_count from Proof.K.Point.Admission
open private point_routes from Proof.K.Point.Opening

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def IsAdmission (id : Nat) : Prop := id = 202 ∨ id = 204

instance (id : Nat) : Decidable (IsAdmission id) :=
  inferInstanceAs (Decidable (id = 202 ∨ id = 204))

def slotTag (id : Nat) : F := if id = 202 then 1 else 3

private def requirements (id : Nat) : List Requirement :=
  [equalWhen 0 31 (k (slotTag id)), equalWhen 0 35 (k 1),
   equalWhen 0 37 (c 91), equalWhen 0 62 (k 2), equalWhen 0 63 (c 54),
   .split (c 0) (c 91) 92 93, .split (c 0) (.add (k (-1)) (c 91)) 94 95,
   Rule.smaller 91 96, Rule.smaller 91 185,
   .split (c 101) (Rule.gap 91 102) 103 104,
   .split (c 190) (Rule.gap 91 191) 192 193] ++
    ((optionalZeros 1 61 99 100 101 ++ optionalZeros 10 33 188 189 190).map .zero) ++
    (List.range 8).map (fun i => equalWhen 0 (153 + i) (c (46 + i)))

private def typeCheck : Interaction := ⟨18, [c 33, c 1, c 96], c 0, 1⟩
private def bodyCheck : Interaction := ⟨18, [c 34, c 10, c 185], c 0, 1⟩
private def reduceType : Interaction := ⟨20, [c 1, c 61, c 102], c 101, 1⟩
private def convertBody : Interaction := ⟨21, [c 10, c 33, k 0, c 191], c 190, 1⟩
private def admitted : Interaction := ⟨26, [c 30, c 91], .neg (c 238), 0⟩

private def registers : List (Nat × Interaction) :=
  [(3, Point.record 7 30 24), (5, Point.record 3 61 9),
   (17, typeCheck), (20, reduceType), (33, bodyCheck), (36, convertBody), (45, admitted)]

/-- Check each required polynomial and the exact registers on both AIRs. -/
def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (fun a => a.id == 202) &&
  key.circuit.airs.any (fun a => a.id == 204) &&
  key.circuit.airs.all fun a =>
    if IsAdmission a.id then
      (requirements a.id).all (Requirement.matches a) &&
      registers.all (fun (i, it) => decide (a.interactions[i]? = some it))
    else true

#guard Generated.candidateCircuit.any checkInventory

/-- Slot and sort records are shared by both admission AIRs. A lookup's
rank is precisely the last field of the matched provider message. -/
structure Premises (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (id : Nat) (r : Frame) : Prop where
  slot : ((7, L.cols r.cur 30 24), (1 : F)) ∈ events
  address : digest r 153 = digest r 46
  slotKind : cell r.cur 31 = slotTag id
  hasValue : cell r.cur 35 = 1
  slotRank : cell r.cur 37 = Ranks.parentRank r
  parentPositive : 0 < (Ranks.parentRank r).val
  parentBound : (Ranks.parentRank r).val < 2 ^ 28
  sort : ((3, L.cols r.cur 61 9), (1 : F)) ∈ events
  sortKind : cell r.cur 62 = 2
  sortLevel : cell r.cur 63 = cell r.cur 54
  typeCheck : (cell r.cur 96).val < (Ranks.parentRank r).val ∧
    HasProvider key params pvs traces events 18 [cell r.cur 33, cell r.cur 1, cell r.cur 96]
  bodyCheck : (cell r.cur 185).val < (Ranks.parentRank r).val ∧
    HasProvider key params pvs traces events 18 [cell r.cur 34, cell r.cur 10, cell r.cur 185]
  typeReduction : (cell r.cur 101 = 0 ∧ cell r.cur 1 = cell r.cur 61) ∨
    (cell r.cur 101 = 1 ∧ (cell r.cur 102).val < (Ranks.parentRank r).val ∧
      HasProvider key params pvs traces events 20 [cell r.cur 1, cell r.cur 61, cell r.cur 102])
  bodyConversion : (cell r.cur 190 = 0 ∧ cell r.cur 10 = cell r.cur 33) ∨
    (cell r.cur 190 = 1 ∧ (cell r.cur 191).val < (Ranks.parentRank r).val ∧
      HasProvider key params pvs traces events 21 [cell r.cur 10, cell r.cur 33, 0, cell r.cur 191])

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {r : Frame} {out events : List Event}
  {route : Route} {a : Air} {bus : Nat} {index : F} {core : J0.Digest}

private theorem point_air (admission : IsAdmission route.air) : route.air ∈ [201,202,203,204] := by
  rcases admission with h | h <;> rw [h] <;> decide

theorem provider_address (provider : ProviderRow route a params r out events bus index core)
    (admission : IsAdmission route.air) : (route.entry params r).address = digest r 153 := by
  rcases point_routes provider.listed (point_air admission) with rfl | rfl | rfl | rfl <;>
    first | exact ExportCore.read_row params r 153 | rcases admission with e | e <;> contradiction

/-- Extract the admission premises from the accepted export provider and
match each active judgment request in the same execution. -/
theorem premises_of_provider
    (inventory : checkInventory key = true)
    (routing : Judgment.Routing key params pvs traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (admission : IsAdmission route.air) : Premises key params pvs traces events route.air r := by
  have inv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 a member
  rw [provider.airId, ite_eq_left admission] at inv
  obtain ⟨requirementsOK, registersOK⟩ := Bool.and_eq_true_iff.mp inv
  rw [← provider.airId] at requirementsOK
  have live : cell r.cur 0 = 1 := by
    rcases point_routes provider.listed (point_air admission) with rfl | rfl | rfl | rfl <;>
      exact provider.live
  have current : (requirements a.id).all Requirement.current = true := by
    have selected : IsAdmission a.id := provider.airId.symm ▸ admission
    rcases selected with eq | eq <;> rw [eq] <;> decide
  have checked := Checked.of_row routing.range provider.accepted provider.included live
    current requirementsOK rfl
  rw [provider.airId] at checked
  have send (i : Nat) (it : Interaction) (mem : (i, it) ∈ registers) :
      emit params r it ∈ events :=
    provider.included _ (L.row_emit provider.accepted (List.mem_of_getElem?
      (of_decide_eq_true (List.all_eq_true.mp registersOK _ mem))))
  have recordAt (i bus start width : Nat) (mem : (i, Point.record bus start width) ∈ registers) :
      ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
    simpa only [emit, Point.record, List.map_map, Function.comp_def, total, live, L.cols] using
      send i _ mem
  have col {i : Nat} {rhs : Swirl.Expr} (mem : equalWhen 0 i rhs ∈ requirements route.air) :
      cell r.cur i = total #[] r rhs :=
    checked.equalAt mem live
  have parentBound : (Ranks.parentRank r).val < 2 ^ 28 :=
    checked.splitAt (gate := c 0) (value := c 91) (lo := 92) (hi := 93)
      (by simp [requirements]) live
  have positive := checked.splitAt (gate := c 0) (value := .add (k (-1)) (c 91))
    (lo := 94) (hi := 95) (by simp [requirements]) live
  have ranked {bus gate child lo hi : Nat} {pre : List F}
      (on : cell r.cur gate = 1) (judgment : IsJudgmentBus bus)
      (request : ((bus, pre ++ [cell r.cur child]), (1 : F)) ∈ events)
      (split : Requirement.split (c gate) (Rule.gap 91 child) lo hi ∈ requirements route.air) :
      (cell r.cur child).val < (Ranks.parentRank r).val ∧
      HasProvider key params pvs traces events bus (pre ++ [cell r.cur child]) := by
    obtain ⟨bound, matched⟩ := routing.ranked judgment request
    exact ⟨(Range.lt28 bound parentBound (checked.splitAt split on)
      (by simp only [Rule.gap, Ranks.parentRank, total]; grind)).1, matched⟩
  have optional {left right bit inv gate : Nat}
      (polys : ∀ e ∈ optionalZeros left right bit inv gate,
        Requirement.zero e ∈ requirements route.air) :=
    optional_count (params := #[]) live (fun e he => checked.zeroAt (polys e he))
  have red := optional (left := 1) (right := 61) (bit := 99) (inv := 100) (gate := 101)
    (by intro e he; exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)))
  have conv := optional (left := 10) (right := 33) (bit := 188) (inv := 189) (gate := 190)
    (by intro e he; exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩)))
  refine {
    slot := recordAt 3 7 30 24 (by decide)
    address := ?_
    slotKind := col (i := 31) (rhs := k (slotTag route.air)) (by simp [requirements])
    hasValue := col (rhs := k 1) (by simp [requirements])
    slotRank := col (rhs := c 91) (by simp [requirements])
    parentPositive := (Range.lt28 (show (0 : F).val < 2 ^ 28 by decide) parentBound positive
      (by simp only [Ranks.parentRank, total]; grind)).1
    parentBound
    sort := recordAt 5 3 61 9 (by decide)
    sortKind := col (rhs := k 2) (by simp [requirements])
    sortLevel := col (rhs := c 54) (by simp [requirements])
    typeCheck := ?_
    bodyCheck := ?_
    typeReduction := ?_
    bodyConversion := ?_ }
  · apply List.map_congr_left
    intro i hi
    exact col (rhs := c (46 + i)) (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · apply ranked (gate := 0) (lo := 97) (hi := 98) (pre := [cell r.cur 33, cell r.cur 1])
      live (by decide)
    · simpa only [emit, typeCheck, total, live, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        send 17 typeCheck (by decide)
    · simp [requirements, Rule.smaller]
  · apply ranked (gate := 0) (lo := 186) (hi := 187) (pre := [cell r.cur 34, cell r.cur 10])
      live (by decide)
    · simpa only [emit, bodyCheck, total, live, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        send 33 bodyCheck (by decide)
    · simp [requirements, Rule.smaller]
  · by_cases eq : cell r.cur 1 = cell r.cur 61
    · exact .inl ⟨red.trans (ite_eq_left eq), eq⟩
    · have on := red.trans (ite_eq_right eq)
      refine .inr ⟨on, ranked (gate := 101) (lo := 103) (hi := 104)
        (pre := [cell r.cur 1, cell r.cur 61]) on (by decide) ?_ (by simp [requirements])⟩
      simpa only [emit, reduceType, total, on, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        send 20 reduceType (by decide)
  · by_cases eq : cell r.cur 10 = cell r.cur 33
    · exact .inl ⟨conv.trans (ite_eq_left eq), eq⟩
    · have on := conv.trans (ite_eq_right eq)
      refine .inr ⟨on, ranked (gate := 190) (lo := 192) (hi := 193)
        (pre := [cell r.cur 10, cell r.cur 33, 0]) on (by decide) ?_ (by simp [requirements])⟩
      simpa only [emit, convertBody, total, on, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        send 36 convertBody (by decide)

end VLean.K.Point.Definition
