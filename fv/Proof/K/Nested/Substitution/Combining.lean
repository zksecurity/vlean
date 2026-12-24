import Proof.K.Nested.Substitution.Comparison

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions LevelMax
open VLean.K.Nested.Levels (Live.column Live.need)
open LevelNorm (on eq need)
open Judgment.Normal (tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def combMember (sel out : Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction := []) : Member :=
  ⟨241, true, sel, 286 + sel, [c 118, c 125, c out], zeros,
    [levelRecord (c sel) 118, levelRecord (c sel) 125] ++ requests, []⟩

def clearTest (sel : Nat) (value : Swirl.Expr) (bit inverse : Nat) : List Swirl.Expr :=
  tagTests sel value bit inverse ++ [on sel (c bit)]

def combZeroLeft := combMember 27 125 [on 27 (c 119)]
def combZeroRight := combMember 28 118 (clearTest 28 (c 119) 132 133 ++ [on 28 (c 126)])
def combSucc := combMember 29 132 [eq 29 119 (k 2), eq 29 126 (k 2), eq 29 133 (k 2)]
  [levelRecord (c 29) 132, need 29 210 [c 120, c 127, c 134]]
def combMax := combMember 30 132
  (clearTest 30 (c 119) 139 140 ++ clearTest 30 (c 126) 141 142 ++
    tagTests 30 (.add (k (-2)) (c 119)) 143 144 ++
    tagTests 30 (.add (k (-2)) (c 126)) 145 146 ++
    [on 30 (.sub (.mul (c 143) (c 145)) (c 147)), on 30 (c 147),
      eq 30 133 (k 3), eq 30 134 (c 118), eq 30 135 (c 125)])
  [levelRecord (c 30) 132]

def checkComb (key : OracleCircuit) : Bool :=
  checkBus key 210 [combZeroLeft, combZeroRight, combSucc, combMax]

theorem test {events : List Event} {m : Member} {params : Array F} {r : Frame}
    (live : Live events m params r) {value : Swirl.Expr} {bit inverse : Nat}
    (mem : ∀ poly ∈ tagTests m.selector value bit inverse, poly ∈ m.zeros) :
    cell r.cur bit = (if total params r value = 0 then 1 else 0) := by
  have prod := live.gated (poly := .mul value (c bit)) (mem _ (by simp [tagTests, on]))
  have inv := live.gated (poly := .sub (.mul value (c inverse)) (.add (k 1) (.mul (c bit) (k (-1)))))
    (mem _ (by simp [tagTests, on]))
  simp only [total] at prod inv
  split
  · next same => rw [same] at inv; grind
  · next ne => exact ((babyBear_mul_eq_zero _ _).mp prod).resolve_left ne

theorem clear_of_test {events : List Event} {m : Member} {params : Array F} {r : Frame}
    (live : Live events m params r) {value : Swirl.Expr} {bit inverse : Nat}
    (mem : ∀ poly ∈ clearTest m.selector value bit inverse, poly ∈ m.zeros) :
    total params r value ≠ 0 := by
  intro zero
  have tested := test live (fun p h => mem p (List.mem_append_left _ h))
  have clear := live.gated (poly := c bit) (mem _ (by simp [clearTest, on]))
  simp only [total] at clear tested zero
  simp [zero, clear] at tested

theorem named_ne_zero {read : F → Level} {id tag x y : F}
    (shape : Shape read id tag x y) (ne : tag ≠ 0) : namedLevel (read id) ≠ .zero := by
  cases shape <;> simp_all [namedLevel, CoreSoundness.level]

theorem named_ne_succ {read : F → Level} {id tag x y : F}
    (shape : Shape read id tag x y) (ne : tag ≠ 2) (u : ConLeche.Level) :
    namedLevel (read id) ≠ .succ u := by
  cases shape <;> simp_all [namedLevel, CoreSoundness.level]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem clComb_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (inventory : checkComb key = true)
    {l r out : F} (sent : ((210, [l, r, out]), (1 : F)) ∈ events) :
    namedLevel (K.Levels.read traces out) =
      (namedLevel (K.Levels.read traces l)).combining (namedLevel (K.Levels.read traces r)) := by
  induction rank : l.val using Nat.strong_induction_on generalizing l r out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ := receive batch (by decide : 210 ≠ 2) inventory sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    · change [l, r, out] = [cell row.cur 118, cell row.cur 125, cell row.cur 125] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have l := (live.record batch levelStore (start := 118) (gate := c 27)
        (by decide) live.selected).shape.isZero (live.gated (poly := c 119) (by decide))
      rw [l]
      rfl
    · change [l, r, out] = [cell row.cur 118, cell row.cur 125, cell row.cur 118] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have l := (live.record batch levelStore (start := 118) (gate := c 28)
        (by decide) live.selected).shape
      have r := (live.record batch levelStore (start := 125) (gate := c 28)
        (by decide) live.selected).shape.isZero (live.gated (poly := c 126) (by decide))
      have nz := named_ne_zero l (clear_of_test live (value := c 119) (bit := 132) (inverse := 133)
        (fun _ h => List.mem_append_left _ h))
      rw [r]
      change namedLevel (K.Levels.read traces (cell row.cur 118)) =
        (namedLevel (K.Levels.read traces (cell row.cur 118))).combining .zero
      generalize namedLevel (K.Levels.read traces (cell row.cur 118)) = x at *
      cases x <;> simp [ConLeche.Level.combining]
    · change [l, r, out] = [cell row.cur 118, cell row.cur 125, cell row.cur 132] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      obtain ⟨lt, l⟩ := (live.record batch levelStore (start := 118) (gate := c 29)
        (by decide) live.selected).shape.isSucc (Live.column live (col := 119) (rhs := k 2) (by decide))
      obtain ⟨_, r⟩ := (live.record batch levelStore (start := 125) (gate := c 29)
        (by decide) live.selected).shape.isSucc (Live.column live (col := 126) (rhs := k 2) (by decide))
      obtain ⟨_, out⟩ := (live.record batch levelStore (start := 132) (gate := c 29)
        (by decide) live.selected).shape.isSucc (Live.column live (col := 133) (rhs := k 2) (by decide))
      have child :=  ih _ (rank ▸ lt)
        (Live.need live (bus := 210) (message := [c 120, c 127, c 134]) (by decide)) rfl
      simp only [total] at child
      rw [out, l, r]
      exact congrArg ConLeche.Level.succ child
    · change [l, r, out] = [cell row.cur 118, cell row.cur 125, cell row.cur 132] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have l := (live.record batch levelStore (start := 118) (gate := c 30) (by decide) live.selected).shape
      have r := (live.record batch levelStore (start := 125) (gate := c 30) (by decide) live.selected).shape
      have noZeroL := named_ne_zero l (clear_of_test live (value := c 119) (bit := 139) (inverse := 140)
        (fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))
      have noZeroR := named_ne_zero r (clear_of_test live (value := c 126) (bit := 141) (inverse := 142)
        (fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
      have testL := test live (value := .add (k (-2)) (c 119)) (bit := 143) (inverse := 144)
        (fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
      have testR := test live (value := .add (k (-2)) (c 126)) (bit := 145) (inverse := 146)
        (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
      have product := live.gated (poly := .sub (.mul (c 143) (c 145)) (c 147)) (by decide)
      have clear := live.gated (poly := c 147) (by decide)
      have either : cell row.cur 119 ≠ 2 ∨ cell row.cur 126 ≠ 2 := by
        by_cases hl : cell row.cur 119 = 2
        · right
          intro hr
          have a := shift_of_eq hl
          have b := shift_of_eq hr
          simp only [total, a, b, ite_true] at testL testR
          simp only [total] at product clear
          rw [testL, testR, clear] at product
          exact (by decide : (1 : F) * 1 - 0 ≠ 0) product
        · exact .inl hl
      obtain ⟨_, _, out⟩ := (live.record batch levelStore (start := 132) (gate := c 30)
        (by decide) live.selected).shape.isMax (Live.column live (col := 133) (rhs := k 3) (by decide))
      have x := Live.column live (col := 134) (rhs := c 118) (by decide)
      have y := Live.column live (col := 135) (rhs := c 125) (by decide)
      simp only [total] at x y
      rw [out, x, y]
      change ConLeche.Level.max (namedLevel (K.Levels.read traces (cell row.cur 118)))
        (namedLevel (K.Levels.read traces (cell row.cur 125))) = _
      have noBoth : ∀ a b, namedLevel (K.Levels.read traces (cell row.cur 118)) ≠ .succ a ∨
          namedLevel (K.Levels.read traces (cell row.cur 125)) ≠ .succ b :=
        fun a b => either.imp (fun h => named_ne_succ l h a) (fun h => named_ne_succ r h b)
      generalize namedLevel (K.Levels.read traces (cell row.cur 118)) = a at noZeroL noBoth ⊢
      generalize namedLevel (K.Levels.read traces (cell row.cur 125)) = b at noZeroR noBoth ⊢
      cases a <;> cases b <;> simp_all [ConLeche.Level.combining]
      exact (noBoth _ _).elim (fun h => h rfl) (fun h => h rfl)

end VLean.K.Nested.Substitution
