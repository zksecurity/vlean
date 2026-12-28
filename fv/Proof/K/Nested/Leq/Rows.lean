import Proof.K.Nested.Leq.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Leq
open Swirl LevelMax Expressions CoreSoundness Substitution

deriving instance DecidableEq for LevelMax.Split
open LevelNorm (on eq need)
open VLean.K.Nested.Levels (Live.column Live.need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

section Arithmetic

private theorem val_prev {x : F} (small : (-1 + x).val < 2 ^ 28) :
    x.val = (-1 + x).val + 1 := by
  have eq : (1 : F) + (-1 + x) = x := by grind
  exact (congrArg Fin.val eq).symm.trans (valAddOne small)

theorem fuel_step {params : Array F} {row : Frame} {m : Member} {events : List Event}
    (live : Live events m params row) {lo : Nat}
    (split : splitAt (c m.selector) prev lo ∈ m.splits) :
    (cell row.cur 121).val = (total params row prev).val + 1 :=
  val_prev (live.bound split)

theorem bound_diff {params : Array F} {row : Frame} {m : Member} {events : List Event}
    (live : Live events m params row)
    (split : splitAt (c m.selector) (c 118) 119 ∈ m.splits) :
    (cell row.cur 118).val < 2 ^ 28 :=
  live.bound split

private theorem diff_neg {d : F} (small : d.val < 2 ^ 28)
    (difference : (1048575 + d * -1).val < 2 ^ 28) : levelDiff d < 0 := by
  have less := (Range.lt28 (right := (1048576 : F)) small (by decide)
    difference (by grind)).1
  change d.val < 1048576 at less
  unfold levelDiff
  omega

private theorem diff_nonneg {d : F}
    (difference : (-1048576 + d).val < 2 ^ 28) : 0 ≤ levelDiff d := by
  have less := le28 (left := (1048576 : F)) (right := d) (by decide)
    difference (by grind)
  change 1048576 ≤ d.val at less
  unfold levelDiff
  omega

theorem row_neg {params : Array F} {row : Frame} {m : Member} {events : List Event}
    (live : Live events m params row) (small : (cell row.cur 118).val < 2 ^ 28)
    {gate : Swirl.Expr} {lo : Nat}
    (split : splitAt gate diffNeg lo ∈ m.splits) (active : total params row gate = 1) :
    levelDiff (cell row.cur 118) < 0 :=
  diff_neg small (live.split _ split active)

theorem row_nonneg {params : Array F} {row : Frame} {m : Member} {events : List Event}
    (live : Live events m params row) {gate : Swirl.Expr} {lo : Nat}
    (split : splitAt gate diffNonneg lo ∈ m.splits) (active : total params row gate = 1) :
    0 ≤ levelDiff (cell row.cur 118) :=
  diff_nonneg (live.split _ split active)

theorem diff_pred {params : Array F} {row : Frame} {m : Member} {events : List Event}
    (live : Live events m params row) {lo : Nat}
    (split : splitAt (c m.selector) diffPred lo ∈ m.splits) :
    levelDiff (total params row diffPred) = levelDiff (cell row.cur 118) - 1 := by
  have pred : (cell row.cur 118).val = (total params row diffPred).val + 1 :=
    val_prev (live.bound split)
  unfold levelDiff
  omega

theorem diff_succ {params : Array F} {row : Frame} (small : (cell row.cur 118).val < 2 ^ 28) :
    levelDiff (total params row diffSucc) = levelDiff (cell row.cur 118) + 1 := by
  have succ := valAddOne small
  unfold levelDiff
  simp only [diffSucc, total]
  omega

theorem activeGate {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {bit : Nat} (h : cell row.cur bit = 1) :
    total params row (selectGate m.selector bit) = 1 := by
  simp only [selectGate, total, live.selected, h, Fin.one_mul]

theorem row_bit {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {bit : Nat}
    (mem : on m.selector (.mul (c bit) (.add (k (-1)) (c bit))) ∈ m.zeros) :
    cell row.cur bit = 0 ∨ cell row.cur bit = 1 := by
  have h := live.gated mem
  exact babyBear_bit _ (by simp only [total] at h; grind)

theorem zeroGate {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {tag bit gate : Nat}
    (mem : ∀ p ∈ zeroGuard m.selector tag bit gate, p ∈ m.zeros)
    (h : cell row.cur tag = 0) : total params row (selectGate m.selector gate) = 1 := by
  have indicator := test live (value := c tag) (bit := bit) (inverse := bit + 1)
    (fun p hp => mem p (List.mem_append_left _ hp))
  have copy := Live.column live (col := bit) (rhs := c gate) (mem _ (by simp [zeroGuard]))
  simp only [total, h, ite_true] at indicator
  exact activeGate live (copy.symm.trans indicator)

theorem zeroGateChecked {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {tag bit gate : Nat}
    (mem : (zeroGuard m.selector tag bit gate).all m.zeros.contains = true)
    (h : cell row.cur tag = 0) : total params row (selectGate m.selector gate) = 1 :=
  zeroGate live (fun p hp => List.contains_iff_mem.mp (List.all_eq_true.mp mem p hp)) h

theorem checkedTest {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {value : Swirl.Expr} {bit inverse : Nat}
    (mem : (Judgment.Normal.tagTests m.selector value bit inverse).all m.zeros.contains = true) :
    cell row.cur bit = (if total params row value = 0 then 1 else 0) :=
  test live (fun p hp => List.contains_iff_mem.mp (List.all_eq_true.mp mem p hp))

theorem checkedClear {events : List Event} {m : Member} {params : Array F} {row : Frame}
    (live : Live events m params row) {value : Swirl.Expr} {bit inverse : Nat}
    (mem : (clearTest m.selector value bit inverse).all m.zeros.contains = true) :
    total params row value ≠ 0 :=
  clear_of_test live (fun p hp => List.contains_iff_mem.mp (List.all_eq_true.mp mem p hp))

theorem selectedRecord {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {m : Member} {row : Frame} (live : Live events m params row)
    (batch : Batch key params pvs heights traces events) (levelStore : K.Levels.checkAir key = true)
    {start : Nat} (listed : levelRecord (c m.selector) start ∈ m.requests) :
    Record traces (cell row.cur start) (cell row.cur (start + 1)) (cell row.cur (start + 2))
      (cell row.cur (start + 3)) (cell row.cur (start + 6)) :=
  live.record batch levelStore listed live.selected

end Arithmetic

theorem code_eq_zero {o : Option Bool} (h : levelResultCode o = 0) : o = none := by
  cases o with
  | none => rfl
  | some b => cases b <;> first | exact False.elim ((by decide : (1 : F) ≠ 0) h)
                                | exact False.elim ((by decide : (2 : F) ≠ 0) h)

theorem code_eq_one {o : Option Bool} (h : levelResultCode o = 1) : o = some false := by
  cases o with
  | none => exact False.elim ((by decide : (0 : F) ≠ 1) h)
  | some b => cases b <;> first | rfl | exact False.elim ((by decide : (2 : F) ≠ 1) h)

theorem read_param {read : F → Level} {id kind x y : F}
    (shape : Shape read id kind x y) (tag : kind = 1) :
    namedLevel (read id) = .param (.num .anonymous x.val) := by
  rw [shape.isParam tag]
  rfl

theorem read_succ {read : F → Level} {id kind x y : F}
    (shape : Shape read id kind x y) (tag : kind = 2) :
    namedLevel (read id) = .succ (namedLevel (read x)) := by
  rw [(shape.isSucc tag).2]
  rfl

theorem read_max {read : F → Level} {id kind x y : F}
    (shape : Shape read id kind x y) (tag : kind = 3) :
    namedLevel (read id) = .max (namedLevel (read x)) (namedLevel (read y)) := by
  rw [(shape.isMax tag).2.2]
  rfl

theorem read_imax {read : F → Level} {id kind x y : F}
    (shape : Shape read id kind x y) (tag : kind = 4) :
    namedLevel (read id) = .imax (namedLevel (read x)) (namedLevel (read y)) := by
  rw [(shape.isIMax tag).2.2]
  rfl

theorem tag_zero {read : F → Level} {id kind x y : F}
    (shape : Shape read id kind x y) (h : namedLevel (read id) = .zero) : kind = 0 := by
  cases shape <;> simp_all [namedLevel, CoreSoundness.level]

theorem zero_rest (n : Nat) (l r : ConLeche.Level) (d : Int)
    (lz : l = .zero → d < 0) (rz : r = .zero → 0 ≤ d) :
    ConLeche.Level.leqCore (n + 1) l r d = ConLeche.Level.rest n l r d := by
  rw [ConLeche.Level.leqCore, ite_eq_right, ite_eq_right]
  · exact fun h => (Int.not_lt.mpr (rz h.1)) h.2
  · exact fun h => (Int.not_le.mpr (lz h.1)) h.2

theorem rest_succ_right (n : Nat) (l r : ConLeche.Level) (d : Int)
    (ns : ∀ x, l ≠ .succ x) :
    ConLeche.Level.rest n l (.succ r) d = ConLeche.Level.leqCore n l r (d + 1) := by
  cases l <;> simp_all [ConLeche.Level.rest]

theorem rest_max_left (n : Nat) (a b r : ConLeche.Level) (d : Int)
    (ns : ∀ x, r ≠ .succ x) :
    ConLeche.Level.rest n (.max a b) r d =
      (do if ← ConLeche.Level.leqCore n a r d then ConLeche.Level.leqCore n b r d else pure false) := by
  cases r <;> simp_all [ConLeche.Level.rest]

end VLean.K.Nested.Leq
