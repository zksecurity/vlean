import Proof.K.Nested.Substitution.Translation

/-! The two consumers of single-parameter substitution that provide ClByCases.
The assumptions interpret their actual ClSimp and ClLeq unit requests. -/

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax CoreSoundness
open VLean.K.Nested.Levels (Live.column Live.need)
open LevelNorm (on eq need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def byCasesStop : Member :=
  ⟨241, true, 65, 351, [121, 145, 124, 148, 118, 162].map c,
    [on 65 (c 173), on 65 (.mul (c 162) (.add (k (-1)) (c 162)))],
    [levelRecord (c 65) 172, need 65 209 [c 124, c 145, c 172, c 131],
      need 65 209 [c 148, c 145, c 172, c 155], need 65 211 [c 131, c 138],
      need 65 211 [c 155, c 165], need 65 212 [c 121, c 138, c 165, c 118, c 162]], []⟩

def byCasesSecond : Member :=
  ⟨241, true, 66, 352, [121, 159, 124, 162, 118, 183].map c,
    [on 66 (c 208), eq 66 201 (k 2), eq 66 214 (k 1), eq 66 215 (c 159)],
    [levelRecord (c 66) 207, levelRecord (c 66) 200,
      need 66 4 [c 202, c 214, c 215, c 216, c 217, c 218, c 219],
      need 66 209 [c 124, c 159, c 207, c 131], need 66 209 [c 162, c 159, c 207, c 169],
      need 66 211 [c 131, c 145], need 66 211 [c 169, c 186],
      need 66 212 [c 121, c 145, c 186, c 118, k 2],
      need 66 209 [c 124, c 159, c 200, c 138], need 66 209 [c 162, c 159, c 200, c 176],
      need 66 211 [c 138, c 152], need 66 211 [c 176, c 193],
      need 66 212 [c 121, c 152, c 193, c 118, c 183]], []⟩

def checkByCases (key : OracleCircuit) : Bool := checkBus key 220 [byCasesStop, byCasesSecond]

def levelResultCode : Option Bool → F
  | none => 0
  | some false => 1
  | some true => 2

def levelDiff (diff : F) : Int := (diff.val : Int) - 2 ^ 20

def ReadsClSimp (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {l out : F}, ((211, [l, out]), (1 : F)) ∈ events →
    level (positionalNames fun _ => .anonymous) (K.Levels.read traces out) =
      (level (positionalNames fun _ => .anonymous) (K.Levels.read traces l)).simplify

/-- The comparison reads needed by one by-cases row all have its conclusion fuel. -/
def ReadsClLeqAt (traces : List (Option Trace)) (events : List Event) (f : F) : Prop :=
  ∀ {l r diff res : F}, ((212, [f, l, r, diff, res]), (1 : F)) ∈ events →
    levelResultCode
      (ConLeche.Level.leqCore f.val
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces l))
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces r)) (levelDiff diff)) = res

def ReadsClLeq (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {f : F}, ReadsClLeqAt traces events f

theorem code_eq_two {r : Option Bool} (h : levelResultCode r = 2) : r = some true := by
  cases r with
  | none => exact (by decide : (0 : F) ≠ 2) h |>.elim
  | some b => cases b <;> first | rfl | exact (by decide : (1 : F) ≠ 2) h |>.elim

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem substRead (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (check : checkSubst1 key = true)
    {l p v out : F} (sent : ((209, [l, p, v, out]), (1 : F)) ∈ events) :
    level (positionalNames fun _ => .anonymous) (K.Levels.read traces out) =
      ConLeche.Level.subst [.num .anonymous p.val]
        [level (positionalNames fun _ => .anonymous) (K.Levels.read traces v)]
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces l)) := by
  rw [npLSubst1_of_request batch levelStore check sent, level_subst_single]

theorem clByCases_of_request_at (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (subst1 : checkSubst1 key = true)
    (inventory : checkByCases key = true)
    (simpReads : ReadsClSimp traces events)
    {f p l r diff res : F} (leqReads : ReadsClLeqAt traces events f) (sent : ((220, [f, p, l, r, diff, res]), (1 : F)) ∈ events) :
    levelResultCode
      (ConLeche.Level.byCases f.val (.num .anonymous p.val)
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces l))
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces r)) (levelDiff diff)) = res := by
  obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 220 ≠ 2) inventory sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · change [f, p, l, r, diff, res] =
      [cell row.cur 121, cell row.cur 145, cell row.cur 124, cell row.cur 148,
        cell row.cur 118, cell row.cur 162] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    have zero := (live.record batch levelStore (start := 172) (gate := c 65)
      (by decide) live.selected).shape.isZero (live.gated (poly := c 173) (by decide))
    have l0 := substRead batch levelStore subst1
      (Live.need live (bus := 209) (message := [c 124, c 145, c 172, c 131]) (by decide))
    have r0 := substRead batch levelStore subst1
      (Live.need live (bus := 209) (message := [c 148, c 145, c 172, c 155]) (by decide))
    have ls := simpReads (Live.need live (bus := 211) (message := [c 131, c 138]) (by decide))
    have rs := simpReads (Live.need live (bus := 211) (message := [c 155, c 165]) (by decide))
    have first := leqReads
      (Live.need live (bus := 212) (message := [c 121, c 138, c 165, c 118, c 162]) (by decide))
    have bit := live.gated (poly := .mul (c 162) (.add (k (-1)) (c 162))) (by decide)
    have notTrue : cell row.cur 162 ≠ 2 := by
      intro two
      simp only [total, two] at bit
      exact (by decide : (2 : F) * (-1 + 2) ≠ 0) bit
    simp only [total] at l0 r0 ls rs first
    rw [zero] at l0 r0
    simp only [level] at l0 r0
    rw [ConLeche.Level.byCases, ← l0, ← r0, ← ls, ← rs]
    cases h : ConLeche.Level.leqCore (cell row.cur 121).val
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces (cell row.cur 138)))
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces (cell row.cur 165)))
        (levelDiff (cell row.cur 118)) with
    | none => simpa [h] using first
    | some b =>
      cases b
      · simpa [h] using first
      · exact (notTrue (by simpa [h, levelResultCode] using first.symm)).elim
  · change [f, p, l, r, diff, res] =
      [cell row.cur 121, cell row.cur 159, cell row.cur 124, cell row.cur 162,
        cell row.cur 118, cell row.cur 183] at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    have zero := (live.record batch levelStore (start := 207) (gate := c 66)
      (by decide) live.selected).shape.isZero (live.gated (poly := c 208) (by decide))
    have succ := (live.record batch levelStore (start := 200) (gate := c 66)
      (by decide) live.selected).shape.isSucc (Live.column live (col := 201) (rhs := k 2) (by decide))
    have child := record batch levelStore
      (Live.need live (bus := 4) (message := [c 202, c 214, c 215, c 216, c 217, c 218, c 219])
        (by decide))
    have param := child.shape.isParam (Live.column live (col := 214) (rhs := k 1) (by decide))
    have paramIndex := Live.column live (col := 215) (rhs := c 159) (by decide)
    have positive : K.Levels.read traces (cell row.cur 200) = .succ (.param (cell row.cur 159).val) := by
      simp only [total] at param paramIndex
      rw [succ.2, param, paramIndex]
    have l0 := substRead batch levelStore subst1
      (Live.need live (bus := 209) (message := [c 124, c 159, c 207, c 131]) (by decide))
    have r0 := substRead batch levelStore subst1
      (Live.need live (bus := 209) (message := [c 162, c 159, c 207, c 169]) (by decide))
    have ls0 := simpReads (Live.need live (bus := 211) (message := [c 131, c 145]) (by decide))
    have rs0 := simpReads (Live.need live (bus := 211) (message := [c 169, c 186]) (by decide))
    have first := code_eq_two (leqReads
      (Live.need live (bus := 212) (message := [c 121, c 145, c 186, c 118, k 2]) (by decide)))
    have l1 := substRead batch levelStore subst1
      (Live.need live (bus := 209) (message := [c 124, c 159, c 200, c 138]) (by decide))
    have r1 := substRead batch levelStore subst1
      (Live.need live (bus := 209) (message := [c 162, c 159, c 200, c 176]) (by decide))
    have ls1 := simpReads (Live.need live (bus := 211) (message := [c 138, c 152]) (by decide))
    have rs1 := simpReads (Live.need live (bus := 211) (message := [c 176, c 193]) (by decide))
    have second := leqReads
      (Live.need live (bus := 212) (message := [c 121, c 152, c 193, c 118, c 183]) (by decide))
    simp only [total] at l0 r0 ls0 rs0 first l1 r1 ls1 rs1 second
    rw [zero] at l0 r0
    rw [positive] at l1 r1
    simp only [level, positionalNames] at l0 r0 l1 r1 ls0 rs0 ls1 rs1 first second ⊢
    rw [ConLeche.Level.byCases, ← l0, ← r0, ← ls0, ← rs0, first]
    rw [← l1, ← r1, ← ls1, ← rs1]
    exact second

theorem clByCases_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (subst1 : checkSubst1 key = true)
    (inventory : checkByCases key = true)
    (simpReads : ReadsClSimp traces events) (leqReads : ReadsClLeq traces events)
    {f p l r diff res : F} (sent : ((220, [f, p, l, r, diff, res]), (1 : F)) ∈ events) :
    levelResultCode
      (ConLeche.Level.byCases f.val (.num .anonymous p.val)
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces l))
        (level (positionalNames fun _ => .anonymous) (K.Levels.read traces r)) (levelDiff diff)) = res :=
  clByCases_of_request_at batch levelStore subst1 inventory simpReads leqReads sent

end VLean.K.Nested.Substitution
