import Proof.K.Nested.Levels.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Levels
open Swirl Expressions LevelMax
open LevelNorm (on eq need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem Live.column {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    {col : Nat} {rhs : Swirl.Expr} (mem : eq m.selector col rhs ∈ m.zeros) :
    cell r.cur col = total params r rhs :=
  eq_of_sub (live.gated (poly := .sub (c col) rhs) mem)

theorem Live.need {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    {bus : Nat} {message : List Swirl.Expr} (mem : need m.selector bus message ∈ m.requests) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events :=
  live.request (count := c m.selector) mem live.selected

private theorem differ_columns {m : Member} {r : Frame} (live : LevelMax.Live events m params r)
    {a b : Nat} (mem : ∀ poly ∈ differ m.selector a b, poly ∈ m.zeros) :
    cell r.cur a ≠ cell r.cur b := by
  have inv := live.gated (poly := .sub (.mul (.add (c a) (.mul (c b) (k (-1)))) (c 133))
    (.add (k 1) (.mul (c 132) (k (-1))))) (mem _ (by simp [differ, on]))
  have off := live.gated (poly := c 132) (mem _ (by simp [differ, on]))
  have nonzero := nonzero_of_indicator inv off
  intro same
  apply nonzero
  change cell r.cur a + cell r.cur b * -1 = 0
  rw [same]
  grind

private theorem Shape.neq_of_tag_ne {read : F → Level} {l r lt rt lx ly rx ry : F}
    (left : Shape read l lt lx ly) (right : Shape read r rt rx ry) (different : lt ≠ rt) :
    read l ≠ read r := by
  cases left <;> cases right <;> simp_all

/-- Every unit ClNeq read in the checked batch separates the decoded levels
structurally. Recursive providers descend by the level store's child indices. -/
theorem clNeq_of_request (batch : Batch key params pvs heights traces events)
    (levels : VLean.K.Levels.checkAir key = true) (inventory : checkClNeq key = true)
    {l r : F} (sent : ((217, [l, r]), (1 : F)) ∈ events) :
    VLean.K.Levels.read traces l ≠ VLean.K.Levels.read traces r := by
  induction rank : l.val using Nat.strong_induction_on generalizing l r with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 217 ≠ 2) inventory sent
    change m ∈ [neqKind, neqParam, neqSucc, neqMaxLeft, neqMaxRight, neqIMaxLeft, neqIMaxRight]
      at among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change [l, r] = [cell row.cur 118, cell row.cur 125] at message
       simp only [List.cons.injEq, and_true] at message
       obtain ⟨rfl, rfl⟩ := message
       have left := (live.record batch levels (start := 118) (gate := c _)
         (by decide) live.selected).shape
       have right := (live.record batch levels (start := 125) (gate := c _)
         (by decide) live.selected).shape)
    · exact Shape.neq_of_tag_ne left right
        (differ_columns live (a := 119) (b := 126) (fun _ mem => mem))
    · have l := left.isParam (Live.column live (col := 119) (rhs := k 1) (by decide))
      have r := right.isParam (Live.column live (col := 126) (rhs := k 1) (by decide))
      have different := differ_columns live (a := 120) (b := 127)
        (fun _ mem => List.mem_append_right _ mem)
      rw [l, r]
      exact fun same => different (Fin.ext (Level.param.inj same))
    · obtain ⟨lt, l⟩ := left.isSucc (Live.column live (col := 119) (rhs := k 2) (by decide))
      obtain ⟨_, r⟩ := right.isSucc (Live.column live (col := 126) (rhs := k 2) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 217) (message := [c 120, c 127]) (by decide)) rfl
      rw [l, r]
      exact fun same => child (Level.succ.inj same)
    · obtain ⟨lt, _, l⟩ := left.isMax (Live.column live (col := 119) (rhs := k 3) (by decide))
      obtain ⟨_, _, r⟩ := right.isMax (Live.column live (col := 126) (rhs := k 3) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 217) (message := [c 120, c 127]) (by decide)) rfl
      rw [l, r]
      exact fun same => child (Level.max.inj same).1
    · obtain ⟨_, lt, l⟩ := left.isMax (Live.column live (col := 119) (rhs := k 3) (by decide))
      obtain ⟨_, _, r⟩ := right.isMax (Live.column live (col := 126) (rhs := k 3) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 217) (message := [c 121, c 128]) (by decide)) rfl
      rw [l, r]
      exact fun same => child (Level.max.inj same).2
    · obtain ⟨lt, _, l⟩ := left.isIMax (Live.column live (col := 119) (rhs := k 4) (by decide))
      obtain ⟨_, _, r⟩ := right.isIMax (Live.column live (col := 126) (rhs := k 4) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 217) (message := [c 120, c 127]) (by decide)) rfl
      rw [l, r]
      exact fun same => child (Level.imax.inj same).1
    · obtain ⟨_, lt, l⟩ := left.isIMax (Live.column live (col := 119) (rhs := k 4) (by decide))
      obtain ⟨_, _, r⟩ := right.isIMax (Live.column live (col := 126) (rhs := k 4) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 217) (message := [c 121, c 128]) (by decide)) rfl
      rw [l, r]
      exact fun same => child (Level.imax.inj same).2

end VLean.K.Nested.Levels
