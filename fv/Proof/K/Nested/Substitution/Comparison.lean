import Proof.K.Nested.Substitution.ByCases

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax CoreSoundness
open VLean.K.Nested.Levels (Live.column Live.need clNeq_of_request)
open LevelNorm (on eq need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def member (sel : Nat) (message : List Swirl.Expr) (zeros : List Swirl.Expr)
    (levels : List Nat) (requests : List Interaction := []) : Member :=
  ⟨241, true, sel, 286 + sel, message, zeros, levels.map (levelRecord (c sel)) ++ requests, []⟩

def leqTop := member 67 [c 118, c 132, c 139] [] [118, 125, 132, 142]
  [need 67 211 [c 118, c 125], need 67 211 [c 132, c 142],
    need 67 212 [k 10000, c 125, c 142, k 1048576, c 139]]

def equivId := member 68 [c 118, c 125, k 2] [eq 68 118 (c 125)] [118, 125]

def equivSimp := member 69 [c 118, c 125, k 2] [] [118, 125, 132]
  [need 69 211 [c 118, c 132], need 69 211 [c 125, c 132]]

def equivLeq (sel : Nat) (leftTrue : Bool) :=
  member sel [c 118, c 132, c 139]
    (if leftTrue then [] else [on sel (.mul (c 139) (.add (k (-1)) (c 139)))])
    [118, 125, 132, 142]
    ([need sel 211 [c 118, c 125], need sel 211 [c 132, c 142], need sel 217 [c 125, c 142]] ++
      (if leftTrue then [need sel 213 [c 118, c 132, k 2], need sel 213 [c 132, c 118, c 139]]
        else [need sel 213 [c 118, c 132, c 139]]))

def never := member 76 [c 121, c 118] [eq 76 118 (c 127)] [121]

def checkLeqTop (key : OracleCircuit) : Bool := checkBus key 213 [leqTop]
def checkEquiv (key : OracleCircuit) : Bool :=
  checkBus key 214 [equivId, equivSimp, equivLeq 70 true, equivLeq 71 false]
def checkNever (key : OracleCircuit) : Bool := checkBus key 216 [never]

abbrev namedLevel := level (positionalNames fun _ => .anonymous)

theorem namedLevel_injective : Function.Injective namedLevel := by
  intro u v h
  induction u generalizing v <;> cases v <;> simp_all [namedLevel, level, positionalNames] <;> grind

private theorem positive_eq_never (u : Level) : Core.positive u = (namedLevel u).isNeverZero := by
  induction u <;> simp_all [namedLevel, level, Core.positive, ConLeche.Level.isNeverZero]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem clNever_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (inventory : checkNever key = true)
    {l bit : F} (sent : ((216, [l, bit]), (1 : F)) ∈ events) :
    bit = if (namedLevel (K.Levels.read traces l)).isNeverZero then 1 else 0 := by
  obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 216 ≠ 2) inventory sent
  have same : m = never := List.mem_singleton.mp among
  subst m
  change [l, bit] = [cell row.cur 121, cell row.cur 118] at message
  simp only [List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  have bitEq := Live.column live (col := 118) (rhs := c 127) (by decide)
  have flag := (live.record batch levelStore (start := 121) (gate := c 76)
    (by decide) live.selected).positive
  simpa only [total, bitEq, ← positive_eq_never] using flag

theorem clLeqTop_of_request (batch : Batch key params pvs heights traces events)
    (inventory : checkLeqTop key = true)
    (simpReads : ReadsClSimp traces events) (leqReads : ReadsClLeq traces events)
    {l r res : F} (sent : ((213, [l, r, res]), (1 : F)) ∈ events) :
    levelResultCode ((namedLevel (K.Levels.read traces l)).leq (namedLevel (K.Levels.read traces r))) =
      res := by
  obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 213 ≠ 2) inventory sent
  have same : m = leqTop := List.mem_singleton.mp among
  subst m
  change [l, r, res] = [cell row.cur 118, cell row.cur 132, cell row.cur 139] at message
  simp only [List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  have l := simpReads (Live.need live (bus := 211) (message := [c 118, c 125]) (by decide))
  have r := simpReads (Live.need live (bus := 211) (message := [c 132, c 142]) (by decide))
  have res := leqReads
    (Live.need live (bus := 212) (message := [k 10000, c 125, c 142, k 1048576, c 139]) (by decide))
  simp only [total] at l r res
  unfold namedLevel
  rw [ConLeche.Level.leq, ← l, ← r]
  have fuel : (10000 : F).val = ConLeche.Level.defaultFuel := by decide
  have diff : levelDiff (1048576 : F) = 0 := by decide
  rwa [fuel, diff] at res

theorem clEq_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (neq : Levels.checkClNeq key = true)
    (top : checkLeqTop key = true) (inventory : checkEquiv key = true)
    (simpReads : ReadsClSimp traces events) (leqReads : ReadsClLeq traces events)
    {l r res : F} (sent : ((214, [l, r, res]), (1 : F)) ∈ events) :
    levelResultCode ((namedLevel (K.Levels.read traces l)).isEquiv (namedLevel (K.Levels.read traces r))) =
      res := by
  obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 214 ≠ 2) inventory sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl
  · change [l, r, res] = [cell row.cur 118, cell row.cur 125, (2 : F)] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have same := Live.column live (col := 118) (rhs := c 125) (by decide)
    simp only [total] at same
    simp [same, ConLeche.Level.isEquiv, levelResultCode]
  · change [l, r, res] = [cell row.cur 118, cell row.cur 125, (2 : F)] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have left := simpReads (Live.need live (bus := 211) (message := [c 118, c 132]) (by decide))
    have right := simpReads (Live.need live (bus := 211) (message := [c 125, c 132]) (by decide))
    simp only [total] at left right
    unfold namedLevel
    simp [ConLeche.Level.isEquiv, ← left, ← right, levelResultCode]
  · change [l, r, res] = [cell row.cur 118, cell row.cur 132, cell row.cur 139] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have left := simpReads (Live.need live (bus := 211) (message := [c 118, c 125]) (by decide))
    have right := simpReads (Live.need live (bus := 211) (message := [c 132, c 142]) (by decide))
    have ne := clNeq_of_request batch levelStore neq
      (Live.need live (bus := 217) (message := [c 125, c 142]) (by decide))
    simp only [total] at left right ne
    have diff : _ ≠ _ := fun eq => ne (namedLevel_injective eq)
    unfold namedLevel at diff
    rw [left, right] at diff
    have raw : _ ≠ _ := fun eq => diff (congrArg ConLeche.Level.simplify eq)
    have fwd := code_eq_two (clLeqTop_of_request batch top simpReads leqReads
      (Live.need live (bus := 213) (message := [c 118, c 132, k 2]) (by decide)))
    have rev := clLeqTop_of_request batch top simpReads leqReads
      (Live.need live (bus := 213) (message := [c 132, c 118, c 139]) (by decide))
    simp only [total] at fwd rev
    simp [ConLeche.Level.isEquiv, beq_iff_eq, raw, diff, fwd, rev]
  · change [l, r, res] = [cell row.cur 118, cell row.cur 132, cell row.cur 139] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have left := simpReads (Live.need live (bus := 211) (message := [c 118, c 125]) (by decide))
    have right := simpReads (Live.need live (bus := 211) (message := [c 132, c 142]) (by decide))
    have ne := clNeq_of_request batch levelStore neq
      (Live.need live (bus := 217) (message := [c 125, c 142]) (by decide))
    simp only [total] at left right ne
    have diff : _ ≠ _ := fun eq => ne (namedLevel_injective eq)
    unfold namedLevel at diff
    rw [left, right] at diff
    have raw : _ ≠ _ := fun eq => diff (congrArg ConLeche.Level.simplify eq)
    have fwd := clLeqTop_of_request batch top simpReads leqReads
      (Live.need live (bus := 213) (message := [c 118, c 132, c 139]) (by decide))
    have bit := live.gated (poly := .mul (c 139) (.add (k (-1)) (c 139))) (by decide)
    have notTrue : cell row.cur 139 ≠ 2 := by
      intro two
      simp only [total, two] at bit
      exact (by decide : (2 : F) * (-1 + 2) ≠ 0) bit
    simp only [total] at fwd
    simp only [ConLeche.Level.isEquiv, beq_iff_eq, raw, diff, ite_false]
    cases h : (namedLevel (K.Levels.read traces (cell row.cur 118))).leq
        (namedLevel (K.Levels.read traces (cell row.cur 132))) with
    | none => simpa [h] using fwd
    | some b =>
      cases b
      · simpa [h] using fwd
      · exact (notTrue (by simpa [h, levelResultCode] using fwd.symm)).elim

end VLean.K.Nested.Substitution
