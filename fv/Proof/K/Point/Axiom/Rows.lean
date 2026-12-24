import Proof.K.Judgment.Rule

/-! AIR 201 reads a slot without a value and checks its type at a smaller
rank. The singleton axiom-set request uses the same address as the export. -/

set_option autoImplicit false
namespace VLean.K.Point.Axiom

open Swirl Expressions ExportCore Judgment
open JudgmentRouting (HasProvider IsJudgmentBus)
open private optional_count from Proof.K.Point.Admission
open private point_routes from Proof.K.Point.Opening

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def parentRank (r : Frame) : F := cell r.cur 73

private def requirements : List Requirement :=
  [equalWhen 0 22 (k 0), equalWhen 0 26 (k 0),
   equalWhen 0 23 (c 70), equalWhen 0 24 (c 61), equalWhen 0 27 (c 10),
   equalWhen 0 28 (c 73), equalWhen 0 53 (k 2), equalWhen 0 54 (c 45),
   .split (c 0) (c 70) 71 72,
   .split (c 0) (c 73) 74 75, .split (c 0) (.add (k (-1)) (c 73)) 76 77,
   Rule.smaller 73 78, .split (c 83) (Rule.gap 73 84) 85 86] ++
    (optionalZeros 1 52 81 82 83).map .zero ++
    (List.range 8).map (fun i => equalWhen 0 (119 + i) (c (37 + i)))

private def typeCheck : Interaction := ⟨18, [c 24, c 1, c 78], c 0, 1⟩
private def reduceType : Interaction := ⟨20, [c 1, c 52, c 84], c 83, 1⟩
private def singleton : Interaction := ⟨39, c 143 :: (Limbs.row 119).exprs, c 0, 1⟩
private def union : Interaction := ⟨38, [c 27, c 94, c 143, k 0], c 0, 1⟩
private def admitted : Interaction := ⟨26, [c 21, c 73], .neg (c 180), 0⟩
private def constType : Interaction := ⟨24, [c 21, c 23, c 24, c 73], .neg (c 181), 0⟩

private def registers : List (Nat × Interaction) :=
  [(2, Point.record 7 21 24), (4, Point.record 3 52 9),
   (15, typeCheck), (18, reduceType), (19, ⟨3, c 24 :: (List.range' 87 8).map c, c 0, 1⟩),
   (26, singleton), (28, union), (34, admitted), (35, constType)]

/-- Check the exact premise registers and require the judgment interactions
to be exactly Check and Red. Bus 25 (ConstValue) is absent. -/
def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (fun a => a.id == 201) &&
  key.circuit.airs.all fun a =>
    if a.id = 201 then
      (requirements.all (Requirement.matches a) &&
        registers.all (fun (i, it) => decide (a.interactions[i]? = some it))) &&
      decide (a.interactions.filter (fun it => [18, 19, 20, 21, 25].contains it.bus) =
        [typeCheck, reduceType])
    else true

#guard Generated.candidateCircuit.any checkInventory

structure Premises (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (r : Frame) : Prop where
  slot : ((7, L.cols r.cur 21 24), (1 : F)) ∈ events
  address : digest r 119 = digest r 37
  slotKind : cell r.cur 22 = 0
  hasNoValue : cell r.cur 26 = 0
  arityBound : (cell r.cur 23).val < 2 ^ 28
  slotAxioms : cell r.cur 27 = cell r.cur 10
  slotRank : cell r.cur 28 = parentRank r
  parentPositive : 0 < (parentRank r).val
  parentBound : (parentRank r).val < 2 ^ 28
  sort : ((3, L.cols r.cur 52 9), (1 : F)) ∈ events
  sortKind : cell r.cur 53 = 2
  sortLevel : cell r.cur 54 = cell r.cur 45
  typeCheck : (cell r.cur 78).val < (parentRank r).val ∧
    HasProvider key params pvs traces events 18 [cell r.cur 24, cell r.cur 1, cell r.cur 78]
  typeReduction : (cell r.cur 83 = 0 ∧ cell r.cur 1 = cell r.cur 52) ∨
    (cell r.cur 83 = 1 ∧ cell r.cur 1 ≠ cell r.cur 52 ∧ (cell r.cur 84).val < (parentRank r).val ∧
      HasProvider key params pvs traces events 20 [cell r.cur 1, cell r.cur 52, cell r.cur 84])
  typeRecord : ((3, cell r.cur 24 :: L.cols r.cur 87 8), (1 : F)) ∈ events
  axiomSingleton : ((39, cell r.cur 143 :: digest r 119), (1 : F)) ∈ events
  axiomUnion : ((38, [cell r.cur 27, cell r.cur 94, cell r.cur 143, 0]), (1 : F)) ∈ events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {r : Frame} {out events : List Event}
  {route : Route} {a : Air} {bus : Nat} {index : F} {core : J0.Digest}

private theorem route_of_provider (provider : ProviderRow route a params r out events bus index core)
    (admission : route.air = 201) :
    route = ⟨201, 33, 45, 21, 179, 0, .chain 30 (.row 119) (.row 135) (.row 146) 155⟩ := by
  have point : route.air ∈ [201, 202, 203, 204] :=
    admission ▸ (by decide : 201 ∈ [201, 202, 203, 204])
  rcases point_routes provider.listed point with rfl | rfl | rfl | rfl <;>
    first | rfl | contradiction

theorem provider_address (provider : ProviderRow route a params r out events bus index core)
    (admission : route.air = 201) : (route.entry params r).address = digest r 119 := by
  rw [route_of_provider provider admission]
  exact ExportCore.read_row params r 119

/-- Recover the slot and the sort from the accepted provider. Each judgment
request is matched in the same execution and its rank bound comes from the
matched judgment row. -/
theorem premises_of_provider
    (inventory : checkInventory key = true)
    (routing : Judgment.Routing key params pvs traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (admission : route.air = 201) : Premises key params pvs traces events r := by
  have inv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 a member
  rw [ite_eq_left (provider.airId.trans admission)] at inv
  obtain ⟨requirementsOK, registersOK⟩ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1)
  have live := provider.live
  rw [route_of_provider provider admission] at live
  change cell r.cur 0 = 1 at live
  have checked := Checked.of_row routing.range provider.accepted provider.included live
    (by decide : requirements.all Requirement.current = true) requirementsOK rfl
  have send (i : Nat) (it : Interaction) (mem : (i, it) ∈ registers) :
      emit params r it ∈ events :=
    provider.included _ (L.row_emit provider.accepted (List.mem_of_getElem?
      (of_decide_eq_true (List.all_eq_true.mp registersOK _ mem))))
  have recordAt (i bus start width : Nat) (mem : (i, Point.record bus start width) ∈ registers) :
      ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
    simpa only [emit, Point.record, List.map_map, Function.comp_def, total, live, L.cols] using
      send i _ mem
  have col {i : Nat} {rhs : Swirl.Expr} (mem : equalWhen 0 i rhs ∈ requirements) :
      cell r.cur i = total #[] r rhs :=
    checked.equalAt mem live
  have parentBound : (parentRank r).val < 2 ^ 28 :=
    checked.splitAt (gate := c 0) (value := c 73) (lo := 74) (hi := 75) (by decide) live
  have positive := checked.splitAt (gate := c 0) (value := .add (k (-1)) (c 73))
    (lo := 76) (hi := 77) (by decide) live
  have ranked {bus gate child lo hi : Nat} {pre : List F}
      (on : cell r.cur gate = 1) (judgment : IsJudgmentBus bus)
      (request : ((bus, pre ++ [cell r.cur child]), (1 : F)) ∈ events)
      (split : Requirement.split (c gate) (Rule.gap 73 child) lo hi ∈ requirements) :
      (cell r.cur child).val < (parentRank r).val ∧
      HasProvider key params pvs traces events bus (pre ++ [cell r.cur child]) := by
    obtain ⟨bound, matched⟩ := routing.ranked judgment request
    exact ⟨(Range.lt28 bound parentBound (checked.splitAt split on)
      (by simp only [Rule.gap, parentRank, total]; grind)).1, matched⟩
  have red := optional_count (left := 1) (right := 52) (indicator := 81) (inverse := 82)
    (gate := 83) (params := #[]) live (fun e he =>
      checked.zeroAt (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨e, he, rfl⟩))))
  refine {
    slot := recordAt 2 7 21 24 (by decide)
    address := ?_
    slotKind := col (rhs := k 0) (by decide)
    hasNoValue := col (rhs := k 0) (by decide)
    arityBound := by
      have arity := col (i := 23) (rhs := c 70) (by decide)
      rw [arity]
      exact checked.splitAt (gate := c 0) (value := c 70) (lo := 71) (hi := 72) (by decide) live
    slotAxioms := col (rhs := c 10) (by decide)
    slotRank := col (rhs := c 73) (by decide)
    parentPositive := (Range.lt28 (show (0 : F).val < 2 ^ 28 by decide) parentBound positive
      (by simp only [parentRank, total]; grind)).1
    parentBound
    sort := recordAt 4 3 52 9 (by decide)
    sortKind := col (rhs := k 2) (by decide)
    sortLevel := col (rhs := c 45) (by decide)
    typeCheck := ?_
    typeReduction := ?_
    typeRecord := ?_
    axiomSingleton := ?_
    axiomUnion := ?_ }
  · apply List.map_congr_left
    intro i hi
    exact col (rhs := c (37 + i)) (List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · apply ranked (gate := 0) (lo := 79) (hi := 80) (pre := [cell r.cur 24, cell r.cur 1])
      live (by decide)
    · simpa only [emit, typeCheck, total, live, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        send 15 typeCheck (by decide)
    · decide
  · by_cases eq : cell r.cur 1 = cell r.cur 52
    · exact .inl ⟨red.trans (ite_eq_left eq), eq⟩
    · have on := red.trans (ite_eq_right eq)
      refine .inr ⟨on, eq, ranked (gate := 83) (lo := 85) (hi := 86)
        (pre := [cell r.cur 1, cell r.cur 52]) on (by decide) ?_ (by decide)⟩
      simpa only [emit, reduceType, total, on, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        send 18 reduceType (by decide)
  · simpa only [emit, total, live, L.cols, List.map_cons, List.map_map, Function.comp_def] using
      send 19 ⟨3, c 24 :: (List.range' 87 8).map c, c 0, 1⟩ (by decide)
  · simpa only [emit, singleton, Limbs.exprs, digest, total, live, List.map_cons,
      List.map_map, Function.comp_def] using send 26 singleton (by decide)
  · simpa only [emit, union, total, live, List.map_cons, List.map_nil] using send 28 union (by decide)

end VLean.K.Point.Axiom
