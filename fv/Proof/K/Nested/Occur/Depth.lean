import Proof.K.Nested.Occur.Occurrence

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

private theorem fieldMax {left right : F} :
    (left + bit (decide (left.val < right.val)) * (right - left)).val = max left.val right.val := by
  by_cases lt : left.val < right.val
  · simp [lt, bit, Nat.max_eq_right (Nat.le_of_lt lt)]
  · simp [lt, bit, Nat.max_eq_left (Nat.le_of_not_gt lt)]

private theorem maxBinary {r : Frame} {sel : Nat} {tag : F}
    (live : Active params events (depthBinary sel tag) r) :
    (cell r.cur 124).val = max (cell r.cur 127).val (cell r.cur 130).val + 1 := by
  have x := live.natBound (col := 127) (by simp [depthBinary, member])
  have y := live.natBound (col := 130) (by simp [depthBinary, member])
  have cmp := compare_of_live live (flag := 133) (left := 127) (right := 130)
    (by intro z hz; simp only [depthBinary, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    (by intro z hz; simp only [depthBinary, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    x y
  have p := live.poly (e := c 133 *ₑ (c 127 *ₑ k (-1) +ₑ c 130) -ₑ c 139)
    (by simp [depthBinary, member])
  have out := live.column (col := 124) (rhs := k 1 +ₑ c 127 +ₑ c 139) (by simp [depthBinary, member])
  simp only [total] at p out
  have eq : cell r.cur 127 + cell r.cur 139 =
      cell r.cur 127 + bit (decide ((cell r.cur 127).val < (cell r.cur 130).val)) *
        (cell r.cur 130 - cell r.cur 127) := by grind
  have mx := congrArg Fin.val eq |>.trans fieldMax
  have small : (cell r.cur 127 + cell r.cur 139).val < 2 ^ 28 := by rw [mx]; omega
  rw [out, add_assoc, valAddOne small, mx]

private theorem maxLet {r : Frame} (live : Active params events depthLet r) :
    (cell r.cur 124).val = max (max (cell r.cur 127).val (cell r.cur 130).val) (cell r.cur 133).val + 1 := by
  have x := live.natBound (col := 127) (by decide)
  have y := live.natBound (col := 130) (by decide)
  have z := live.natBound (col := 133) (by decide)
  have cmp := compare_of_live live (flag := 136) (left := 127) (right := 130)
    (by intro z hz; simp only [depthLet, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    (by intro z hz; simp only [depthLet, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    x y
  have p := live.poly (e := c 136 *ₑ (c 127 *ₑ k (-1) +ₑ c 130) -ₑ c 142) (by decide)
  simp only [total] at p
  let a := cell r.cur 127 + cell r.cur 142
  have eq : a = cell r.cur 127 + bit (decide ((cell r.cur 127).val < (cell r.cur 130).val)) *
        (cell r.cur 130 - cell r.cur 127) := by dsimp [a]; grind
  have mx := congrArg Fin.val eq |>.trans fieldMax
  have small : a.val < 2 ^ 28 := by rw [mx]; omega
  have cmp' := compare_splits_of_live live (flag := 143) (left := a) (right := cell r.cur 133)
    (by intro z hz; simp only [depthLet, member, List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto)
    (ltDiff := depthLetLt) (geDiff := depthLetGe) (by decide) (by decide)
    (by simp only [a, depthLetLt, total]; grind) (by simp only [a, depthLetGe, total]; grind) small z
  have q := live.poly (e := c 143 *ₑ (c 127 *ₑ k (-1) +ₑ c 133 +ₑ c 142 *ₑ k (-1)) -ₑ c 149) (by decide)
  simp only [total] at q
  have eq' : a + cell r.cur 149 = a + bit (decide (a.val < (cell r.cur 133).val)) * (cell r.cur 133 - a) := by
    dsimp [a] at cmp' ⊢
    grind
  have mx' := congrArg Fin.val eq' |>.trans fieldMax
  have small' : (a + cell r.cur 149).val < 2 ^ 28 := by rw [mx']; omega
  have out := live.column (col := 124) (rhs := k 1 +ₑ c 127 +ₑ c 142 +ₑ c 149) (by decide)
  have out' : cell r.cur 124 = 1 + (a + cell r.cur 149) := by
    simp only [a, total] at out ⊢
    grind
  rw [out', valAddOne small', mx', mx]

/-- A unit NpDepth request reports the checked expression's con-leche depth. -/
theorem npDepth_of_request (store : Store key params pvs heights traces events d)
    (checked : checkDepth key = true) (names : Names) {e n : F}
    (sent : ((187, [e, n]), (1 : F)) ∈ events) :
    n.val = (readTerm names d traces e).depth := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on generalizing e n with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 187 ≠ 2) sent
    simp only [depthMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [depthBinary, depthLet, depthProj, depthLeaf, member, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
    · read_node 4 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 187) (message := [c 117, c 127]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 187) (message := [c 118, c 130]) (by decide)) rfl
      simp only [total] at x y
      simp only [readTerm, src, term, ConLeche.Expr.depth, maxBinary live, x, y]
    · read_node 5 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 187) (message := [c 117, c 127]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 187) (message := [c 118, c 130]) (by decide)) rfl
      simp only [total] at x y
      simp only [readTerm, src, term, ConLeche.Expr.depth, maxBinary live, x, y]
    · read_node 6 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 187) (message := [c 117, c 127]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 187) (message := [c 118, c 130]) (by decide)) rfl
      simp only [total] at x y
      simp only [readTerm, src, term, ConLeche.Expr.depth, maxBinary live, x, y]
    · read_node 7 at 115 with store, live as src
      have x := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 187) (message := [c 117, c 127]) (by decide)) rfl
      have y := ih _ (rank ▸ (by simp [readTerm, total, src, term]; omega))
        (live.request (bus := 187) (message := [c 118, c 130]) (by decide)) rfl
      have z := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 187) (message := [c 119, c 133]) (by decide)) rfl
      simp only [total] at x y z
      simp only [readTerm, src, term, ConLeche.Expr.depth, maxLet live, x, y, z]
    · read_node 8 at 115 with store, live as src
      have child := ih _ (rank ▸ (by simp [readTerm, total, src, term]))
        (live.request (bus := 187) (message := [c 119, c 127]) (by decide)) rfl
      have out := live.column (col := 124) (rhs := k 1 +ₑ c 127) (by decide)
      simp only [total] at out child
      rw [out, valAddOne (live.natBound (col := 127) (by decide)), child]
      simp only [readTerm, src, term, ConLeche.Expr.depth]
    · obtain ⟨row, src, ht, _, _, _⟩ := Apps.expr_at store live (start := 115) (by decide)
      have no4 := excluded_of_live live (start := 115) (flag := 124) (tag := 4)
        (by intro z hz; simp only [depthLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no5 := excluded_of_live live (start := 115) (flag := 126) (tag := 5)
        (by intro z hz; simp only [depthLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no6 := excluded_of_live live (start := 115) (flag := 128) (tag := 6)
        (by intro z hz; simp only [depthLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no7 := excluded_of_live live (start := 115) (flag := 130) (tag := 7)
        (by intro z hz; simp only [depthLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      have no8 := excluded_of_live live (start := 115) (flag := 132) (tag := 8)
        (by intro z hz; simp only [depthLeaf, member, List.flatMap_cons, List.flatMap_nil, List.mem_append]; tauto)
      simp only [construct, ht] at src
      split at src
      all_goals
        first
        | (simp [readTerm, src, term, Core.Primitive.Literal.expr, ConLeche.Expr.depth]; done)
        | exact (no4 (Fin.ext (by assumption))).elim
        | exact (no5 (Fin.ext (by assumption))).elim
        | exact (no6 (Fin.ext (by assumption))).elim
        | exact (no7 (Fin.ext (by assumption))).elim
        | exact (no8 (Fin.ext (by assumption))).elim

end VLean.K.Nested.Occur
