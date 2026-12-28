import Proof.K.Nested.Substitution.Inventory
import Proof.CoreSoundness.Levels

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax
open VLean.K.Nested.Levels (Live.column Live.need Live.arrayView Live.arrayNil Live.arraySnoc)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- Structural level substitution, with the original parameter retained on a miss. -/
def substLevel (lookup : Nat → Option Level) : Level → Level
  | .zero => .zero
  | .param i => (lookup i).getD (.param i)
  | .succ u => .succ (substLevel lookup u)
  | .max u v => .max (substLevel lookup u) (substLevel lookup v)
  | .imax u v => .imax (substLevel lookup u) (substLevel lookup v)

def positionalLookup (us : List Level) (i : Nat) : Option Level := us[i]?

def singleLookup (p : Nat) (v : Level) (i : Nat) : Option Level :=
  if p = i then some v else none

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Bus 207 gives positional structural substitution on the decoded level. -/
theorem npLSubst_of_request (batch : Batch key params pvs heights traces events)
    (level : K.Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (inventory : checkSubst key = true)
    {l us out : F} (sent : ((207, [l, us, out]), (1 : F)) ∈ events) :
    K.Levels.read traces out =
      substLevel (positionalLookup (Arrays.readLevels traces us)) (K.Levels.read traces l) := by
  induction rank : l.val using Nat.strong_induction_on generalizing l us out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 207 ≠ 2) inventory sent
    simp only [substMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change [l, us, out] = [cell row.cur 118, cell row.cur 132, cell row.cur 125] at message
       simp only [List.cons.injEq, and_true] at message
       obtain ⟨rfl, rfl, rfl⟩ := message
       have source := (live.record batch level (start := 118) (gate := c _)
         (by decide) live.selected).shape
       have target := (live.record batch level (start := 125) (gate := c _)
         (by decide) live.selected).shape)
    · rw [source.isZero (live.gated (poly := c 119) (by decide)),
        target.isZero (live.gated (poly := c 126) (by decide))]
      rfl
    · obtain ⟨lt, src⟩ := source.isSucc (Live.column live (col := 119) (rhs := k 2) (by decide))
      obtain ⟨_, dst⟩ := target.isSucc (Live.column live (col := 126) (rhs := k 2) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 207) (message := [c 120, c 132, c 127]) (by decide)) rfl
      simp only [total] at child
      rw [src, dst, child, substLevel]
    · obtain ⟨lt₁, lt₂, src⟩ := source.isMax
        (Live.column live (col := 119) (rhs := k 3) (by decide))
      obtain ⟨_, _, dst⟩ := target.isMax (Live.column live (col := 126) (rhs := k 3) (by decide))
      have left := ih _ (rank ▸ lt₁)
        (Live.need live (bus := 207) (message := [c 120, c 132, c 127]) (by decide)) rfl
      have right := ih _ (rank ▸ lt₂)
        (Live.need live (bus := 207) (message := [c 121, c 132, c 128]) (by decide)) rfl
      simp only [total] at left right
      rw [src, dst, left, right, substLevel]
    · obtain ⟨lt₁, lt₂, src⟩ := source.isIMax
        (Live.column live (col := 119) (rhs := k 4) (by decide))
      obtain ⟨_, _, dst⟩ := target.isIMax (Live.column live (col := 126) (rhs := k 4) (by decide))
      have left := ih _ (rank ▸ lt₁)
        (Live.need live (bus := 207) (message := [c 120, c 132, c 127]) (by decide)) rfl
      have right := ih _ (rank ▸ lt₂)
        (Live.need live (bus := 207) (message := [c 121, c 132, c 128]) (by decide)) rfl
      simp only [total] at left right
      rw [src, dst, left, right, substLevel]
    · have src := source.isParam (Live.column live (col := 119) (rhs := k 1) (by decide))
      have entry := CoreSoundness.lookupLevel (Arrays.lget batch arrays get
        (Live.need live (bus := 9) (message := [c 132, c 120, c 125]) (by decide)))
      simp only [total] at entry
      simp [src, substLevel, positionalLookup, entry]
    · have src := source.isParam (Live.column live (col := 119) (rhs := k 1) (by decide))
      have dst := target.isParam (Live.column live (col := 126) (rhs := k 1) (by decide))
      have index := Live.column live (col := 127) (rhs := c 120) (by decide)
      have view := Live.arrayView live batch arrays (start := 132) (by decide)
      have diff := live.bound (value := .add (c 120) (.mul (c 136) (k (-1))))
        (lo := 138) (hi := 139) (List.mem_cons_self)
      have le := le28 (right := cell row.cur 120) view.bound diff (by simp only [total]; grind)
      have length : (Arrays.readLevels traces (cell row.cur 132)).length = (cell row.cur 136).val :=
        by simpa only [Arrays.readLevels, List.length_map] using view.length
      have outside : (Arrays.readLevels traces (cell row.cur 132))[(cell row.cur 120).val]? = none :=
        List.getElem?_eq_none (length ▸ le)
      simp [src, dst, substLevel, positionalLookup, total] at index ⊢
      rw [index, outside]
      rfl

/-- Bus 209 gives structural substitution for exactly one parameter. -/
theorem npLSubst1_of_request (batch : Batch key params pvs heights traces events)
    (level : K.Levels.checkAir key = true) (inventory : checkSubst1 key = true)
    {l p v out : F} (sent : ((209, [l, p, v, out]), (1 : F)) ∈ events) :
    K.Levels.read traces out =
      substLevel (singleLookup p.val (K.Levels.read traces v)) (K.Levels.read traces l) := by
  induction rank : l.val using Nat.strong_induction_on generalizing l p v out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 209 ≠ 2) inventory sent
    simp only [subst1Members, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inl =>
      change [l, p, v, out] = [cell row.cur 118, cell row.cur 125, cell row.cur 128, cell row.cur 128]
        at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have source := (live.record batch level (start := 118) (gate := c 25)
        (by decide) live.selected).shape
      have src := source.isParam (Live.column live (col := 119) (rhs := k 1) (by decide))
      have hit := Live.column live (col := 120) (rhs := c 125) (by decide)
      simp [src, hit, total, substLevel, singleLookup]
    all_goals
      change [l, p, v, out] = [cell row.cur 118, cell row.cur 132, cell row.cur 135, cell row.cur 125]
        at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      have source := (live.record batch level (start := 118) (gate := c _)
        (by decide) live.selected).shape
      have target := (live.record batch level (start := 125) (gate := c _)
        (by decide) live.selected).shape
    · rw [source.isZero (live.gated (poly := c 119) (by decide)),
        target.isZero (live.gated (poly := c 126) (by decide))]
      rfl
    · obtain ⟨lt, src⟩ := source.isSucc (Live.column live (col := 119) (rhs := k 2) (by decide))
      obtain ⟨_, dst⟩ := target.isSucc (Live.column live (col := 126) (rhs := k 2) (by decide))
      have child := ih _ (rank ▸ lt)
        (Live.need live (bus := 209) (message := [c 120, c 132, c 135, c 127]) (by decide)) rfl
      simp only [total] at child
      rw [src, dst, child, substLevel]
    · obtain ⟨lt₁, lt₂, src⟩ := source.isMax
        (Live.column live (col := 119) (rhs := k 3) (by decide))
      obtain ⟨_, _, dst⟩ := target.isMax (Live.column live (col := 126) (rhs := k 3) (by decide))
      have left := ih _ (rank ▸ lt₁)
        (Live.need live (bus := 209) (message := [c 120, c 132, c 135, c 127]) (by decide)) rfl
      have right := ih _ (rank ▸ lt₂)
        (Live.need live (bus := 209) (message := [c 121, c 132, c 135, c 128]) (by decide)) rfl
      simp only [total] at left right
      rw [src, dst, left, right, substLevel]
    · obtain ⟨lt₁, lt₂, src⟩ := source.isIMax
        (Live.column live (col := 119) (rhs := k 4) (by decide))
      obtain ⟨_, _, dst⟩ := target.isIMax (Live.column live (col := 126) (rhs := k 4) (by decide))
      have left := ih _ (rank ▸ lt₁)
        (Live.need live (bus := 209) (message := [c 120, c 132, c 135, c 127]) (by decide)) rfl
      have right := ih _ (rank ▸ lt₂)
        (Live.need live (bus := 209) (message := [c 121, c 132, c 135, c 128]) (by decide)) rfl
      simp only [total] at left right
      rw [src, dst, left, right, substLevel]
    · have src := source.isParam (Live.column live (col := 119) (rhs := k 1) (by decide))
      have dst := target.isParam (Live.column live (col := 126) (rhs := k 1) (by decide))
      have index := Live.column live (col := 127) (rhs := c 120) (by decide)
      have inv := live.gated (poly := .sub (.mul (.add (c 120) (.mul (c 132) (k (-1)))) (c 143))
        (.add (k 1) (.mul (c 142) (k (-1))))) (by decide)
      have off := live.gated (poly := c 142) (by decide)
      have ne : (cell row.cur 132).val ≠ (cell row.cur 120).val := by
        intro same
        have eq : cell row.cur 132 = cell row.cur 120 := Fin.ext same
        have nz := nonzero_of_indicator inv off
        apply nz
        simp only [total, eq]
        grind
      simp [src, dst, substLevel, singleLookup, ne, index, total]

end VLean.K.Nested.Substitution
