import Proof.K.Nested.Occur.Rows
import Proof.K.Nested.Levels.LConcat
import ConLeche.Kernel.Level

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term level)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The universe names at positional indices in the half-open interval. -/
def paramNames (names : Names) (lo hi : Nat) : List ConLeche.Name :=
  (List.range' lo (hi - lo)).map names.levelParam

private theorem param_mem {names : Names} {lo hi i : Nat} (lower : lo ≤ i) (upper : i < hi) :
    (paramNames names lo hi).contains (names.levelParam i) = true := by
  apply List.contains_iff_mem.mpr
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨lower, by omega⟩, rfl⟩

private theorem level_bound (names : Names) (hi : Nat) (u : VLean.Level) (h : Core.lpb u ≤ hi) :
    (level names u).allParamsDefined (paramNames names 0 hi) = true := by
  induction u with
  | param i =>
    simp only [Core.lpb] at h
    exact param_mem (Nat.zero_le i) (by omega)
  | max u v ihU ihV | imax u v ihU ihV =>
    obtain ⟨hu, hv⟩ := Nat.max_le.mp h
    simp [level, ConLeche.Level.allParamsDefined, ihU hu, ihV hv]
  | succ u ih => exact ih h
  | zero => rfl

private theorem levels_bound (names : Names) (hi : Nat) (us : List VLean.Level)
    (h : us.foldr (fun u b => max (Core.lpb u) b) 0 ≤ hi) :
    (us.map (level names)).all (ConLeche.Level.allParamsDefined (paramNames names 0 hi)) = true := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨hu, hus⟩ := Nat.max_le.mp h
    simp [level_bound names hi u hu, ih hus]

private theorem term_level_bound (names : Names) (hi : Nat) (e : VLean.Expr)
    (h : Core.exprLpb e ≤ hi) : (term names id e).allLevelParamsDefined (paramNames names 0 hi) = true := by
  induction e with
  | sort u => exact level_bound names hi u h
  | const _ us => exact levels_bound names hi us h
  | fvar _ ty ih => exact ih h
  | app a b ihA ihB | lam a b ihA ihB | pi a b ihA ihB =>
    obtain ⟨ha, hb⟩ := Nat.max_le.mp h
    simp [term, ConLeche.Expr.allLevelParamsDefined, ihA ha, ihB hb]
  | letE ty v b ihT ihV ihB =>
    obtain ⟨ht, ⟨hv, hb⟩⟩ := Nat.max_le.mp h |>.imp id Nat.max_le.mp
    simp [term, ConLeche.Expr.allLevelParamsDefined, ihT ht, ihV hv, ihB hb]
  | proj _ _ e ih => exact ih h
  | bvar _ | natLit _ | strLit _ => rfl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem level_shape (batch : Batch key params pvs heights traces events) (checked : Levels.checkAir key = true)
    {r : Frame} {m : LevelNorm.Member} (live : Active params events m r) {start : Nat}
    (mem : LevelNorm.level m.selector start ∈ m.reads) :
    LevelMax.Shape (Levels.read traces) (cell r.cur start) (cell r.cur (start+1))
      (cell r.cur (start+2)) (cell r.cur (start+3)) :=
  (LevelMax.record (positive := cell r.cur (start+6)) batch checked
    (live.record (bus := 4) (start := start) (width := 7) mem)).shape

private theorem param_range {i lo hi x y : F} (small : lo.val < 2 ^ 28)
    (lower : x.val < 2 ^ 28) (upper : y.val < 2 ^ 28)
    (eq1 : x = i - lo) (eq2 : y = hi - i - 1) : lo.val ≤ i.val ∧ i.val < hi.val := by
  have lowerEq : lo + x = i := by grind
  have upperEq : (i + 1) + y = hi := by grind
  have l := congrArg Fin.val lowerEq
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : lo.val + x.val < 2013265921)] at l
  have h := congrArg Fin.val upperEq
  rw [Fin.val_add, Fin.val_add] at h
  change ((i.val + 1) % 2013265921 + y.val) % 2013265921 = hi.val at h
  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < 2013265921),
    Nat.mod_eq_of_lt (by omega : i.val + 1 + y.val < 2013265921)] at h
  omega

/-- A unit NpLvIn request establishes well-defined parameters for the
production level reading over the named positional range. -/
theorem npLvIn_of_request (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (checked : checkLvIn key = true)
    (names : Names) {l lo hi : F} (sent : ((191, [l, lo, hi]), (1 : F)) ∈ events) :
    (level names (Levels.read traces l)).allParamsDefined (paramNames names lo.val hi.val) = true := by
  induction rank : l.val using Nat.strong_induction_on generalizing l with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request batch checked (by decide : 191 ≠ 2) sent
    simp only [lvMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lvNode, lvParam, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have shape := level_shape batch levels live (start := 118) (by decide)
    · rw [shape.isZero (kind_of_live live (start := 118) (by decide))]
      rfl
    · obtain ⟨smaller, decode⟩ := shape.isSucc (kind_of_live live (start := 118) (by decide))
      rw [decode]
      exact ih _ (rank ▸ smaller) (live.request (bus := 191) (message := [c 120, c 125, c 115]) (by decide)) rfl
    · obtain ⟨smallL, smallR, decode⟩ := shape.isMax (kind_of_live live (start := 118) (by decide))
      have x := ih _ (rank ▸ smallL) (live.request (bus := 191) (message := [c 120, c 125, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ smallR) (live.request (bus := 191) (message := [c 121, c 125, c 115]) (by decide)) rfl
      simpa only [total, decode, level, ConLeche.Level.allParamsDefined, Bool.and_eq_true] using And.intro x y
    · obtain ⟨smallL, smallR, decode⟩ := shape.isIMax (kind_of_live live (start := 118) (by decide))
      have x := ih _ (rank ▸ smallL) (live.request (bus := 191) (message := [c 120, c 125, c 115]) (by decide)) rfl
      have y := ih _ (rank ▸ smallR) (live.request (bus := 191) (message := [c 121, c 125, c 115]) (by decide)) rfl
      simpa only [total, decode, level, ConLeche.Level.allParamsDefined, Bool.and_eq_true] using And.intro x y
    · have lo := live.natBound (col := 125) (by decide)
      have x := live.bound (s := splitAt 68 (c 120 +ₑ c 125 *ₑ k (-1)) 128) (by decide) live.live
      have y := live.bound (s := splitAt 68 (k (-1) +ₑ c 115 +ₑ c 120 *ₑ k (-1)) 130) (by decide) live.live
      obtain ⟨lower, upper⟩ := param_range lo x y (i := cell r.cur 120) (hi := cell r.cur 115)
        (by simp only [splitAt, total]; grind) (by simp only [splitAt, total]; grind)
      rw [shape.isParam (kind_of_live live (start := 118) (by decide))]
      exact param_mem lower upper

private theorem level_array (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) {m : LevelNorm.Member} {r : Frame}
    (live : Active params events m r) {start : Nat} (mem : LevelNorm.array m.selector start ∈ m.reads) :
    Arrays.View .level traces (cell r.cur start) (cell r.cur (start+1))
      (cell r.cur (start+2)) (cell r.cur (start+3)) (cell r.cur (start+4)) :=
  Arrays.view (b := .level) batch arrays (live.record (bus := 6) (start := start) (width := 6) mem)

/-- A unit NpLvInA request establishes the parameter range for the
production level-array reading. The cons rule uses the checked LConcat. -/
theorem npLvInA_of_request (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (concat : Nested.Levels.checkLConcat key = true)
    (lv : checkLvIn key = true) (checked : checkLvInA key = true)
    (names : Names) {us lo hi : F} (sent : ((192, [us, lo, hi]), (1 : F)) ∈ events) :
    ((Arrays.readLevels traces us).map (level names)).all
      (ConLeche.Level.allParamsDefined (paramNames names lo.val hi.val)) = true := by
  induction rank : (Arrays.readLevels traces us).length using Nat.strong_induction_on generalizing us with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request batch checked (by decide : 192 ≠ 2) sent
    simp only [lvArrayMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [lvArrayNil, lvArrayCons, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · rw [Nested.Levels.readLevels_nil (level_array batch arrays live (start := 121) (by decide))
        (live.poly (e := c 122) (by decide))]
      rfl
    · have nil := Nested.Levels.readLevels_nil (level_array batch arrays live (start := 128) (by decide))
        (live.poly (e := c 129) (by decide))
      have single := (Nested.Levels.readLevels_snoc (level_array batch arrays live (start := 140) (by decide))
        (live.column (col := 141) (rhs := k 1) (by decide))).2
      have prior := live.column (col := 142) (rhs := c 128) (by decide)
      have entry := live.column (col := 143) (rhs := c 115) (by decide)
      simp only [total] at prior entry
      rw [prior, entry, nil, List.nil_append] at single
      have cat := Nested.Levels.lConcat_of_request batch arrays concat
        (live.request (bus := 221) (message := [c 140, c 134, c 146]) (by decide))
      simp only [total] at cat
      rw [single, List.singleton_append] at cat
      have short : (Arrays.readLevels traces (cell r.cur 134)).length <
          (Arrays.readLevels traces (cell r.cur 146)).length := by simp [cat]
      have tail := ih _ (rank ▸ short)
        (live.request (bus := 192) (message := [c 134, c 125, c 122]) (by decide)) rfl
      have head := npLvIn_of_request batch levels lv names
        (live.request (bus := 191) (message := [c 115, c 125, c 122]) (by decide))
      simp only [total] at head tail
      rw [cat, List.map_cons, List.all_cons, head, tail, Bool.and_self]


/-- The expression decoder's level fields agree with the production store
readers at the unit requests where the level range checks are used. -/
structure LevelRangeReads (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop where
  level : ∀ {l lo hi : F}, ((191, [l, lo, hi]), (1 : F)) ∈ events →
    d.readLevel l = Levels.read traces l
  array : ∀ {us lo hi : F}, ((192, [us, lo, hi]), (1 : F)) ∈ events →
    d.readLevels us = Arrays.readLevels traces us

theorem LevelRangeReads.production (d : Decoders) (traces : List (Option Trace)) (events : List Event) :
    LevelRangeReads { d with readLevel := Levels.read traces, readLevels := Arrays.readLevels traces } traces events :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- A unit NpLpIn request establishes the parameter range throughout the
decoded expression, including the annotations on free variables. -/
theorem npLpIn_of_request (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (concat : Nested.Levels.checkLConcat key = true)
    (lv : checkLvIn key = true) (lva : checkLvInA key = true) (checked : checkLpIn key = true)
    (readings : LevelRangeReads d traces events)
    (names : Names) {e lo hi : F} (sent : ((190, [e, lo, hi]), (1 : F)) ∈ events) :
    (readTerm names d traces e).allLevelParamsDefined (paramNames names lo.val hi.val) = true := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 190 ≠ 2) sent
    simp only [lpMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lpNode, lpTag, lpBound, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · read_node 0 at 115 with store, live as src
      simp [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined]
    · read_node 1 at 115 with store, live as src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 190) (message := [c 118, c 127, c 124]) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.allLevelParamsDefined] using child
    · read_node 2 at 115 with store, live as src
      have request : ((191, [cell r.cur 117, cell r.cur 127, cell r.cur 124]), (1 : F)) ∈ events :=
        live.request (bus := 191) (message := [c 117, c 127, c 124]) (by decide)
      simpa only [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined, readings.level request] using
        npLvIn_of_request store.batch levels lv names request
    · read_node 3 at 115 with store, live as src
      have request : ((192, [cell r.cur 118, cell r.cur 127, cell r.cur 124]), (1 : F)) ∈ events :=
        live.request (bus := 192) (message := [c 118, c 127, c 124]) (by decide)
      simpa only [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined, readings.array request] using
        npLvInA_of_request store.batch levels store.arrays concat lv lva names request
    · read_node 4 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 190) (message := [c 117, c 127, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 190) (message := [c 118, c 127, c 124]) (by decide)) rfl
      simp only [total, readTerm] at x y
      simp [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined, x, y]
    · read_node 5 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 190) (message := [c 117, c 127, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 190) (message := [c 118, c 127, c 124]) (by decide)) rfl
      simp only [total, readTerm] at x y
      simp [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined, x, y]
    · read_node 6 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 190) (message := [c 117, c 127, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 190) (message := [c 118, c 127, c 124]) (by decide)) rfl
      simp only [total, readTerm] at x y
      simp [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined, x, y]
    · read_node 7 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 190) (message := [c 117, c 127, c 124]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 190) (message := [c 118, c 127, c 124]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 190) (message := [c 119, c 127, c 124]) (by decide)) rfl
      simp only [total, readTerm] at x y z
      simp [readTerm, src, term, ConLeche.Expr.allLevelParamsDefined, x, y, z]
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      rcases literal_of_live live (start := 115) (natBit := 130) (fun _ h => h) with tag | tag <;>
        simp [readTerm, src, construct, ht, tag, Core.Primitive.Literal.expr, term, ConLeche.Expr.allLevelParamsDefined]
    · read_node 8 at 115 with store, live as src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 190) (message := [c 119, c 127, c 124]) (by decide)) rfl
      simpa only [readTerm, total, src, term, ConLeche.Expr.allLevelParamsDefined] using child
    · have request := (live.expr (start := 7) (by decide)).fields
      have attr := store.batch.unit_attributes store.expressions store.agrees request
      have zero := live.poly (e := c 19) (by decide)
      simp only [total] at zero
      have diff := live.bound (s := splitAt 4 (c 14 *ₑ k (-1) +ₑ c 16) 22) (by decide) live.live
      have le := le28 attr.2.2.2 diff (right := cell r.cur 16) (by simp only [splitAt, total]; grind)
      rw [zero]
      exact term_level_bound names _ _ (attr.2.2.1.trans_le le)

end VLean.K.Nested.Occur
