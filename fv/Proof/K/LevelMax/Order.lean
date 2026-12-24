import Proof.K.LevelMax.Offset

/-! LLt from the first seven members of AIR 229 (`group-level-normal`),
emitted by `Rule::level_order` in `crates/vlean-circuit/src/rule/order.rs`.
Columns 20 and 27 hold the two compared levels. Each member requests the
offset decomposition of both and tests the two bases. The recursive members
compare children of the first base, which is stored at an index no larger
than that of the first level, so the requests descend in that index. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- One member of AIR 229 providing `[a, b]` from columns 20 and 27. -/
def orderMember (selector : Nat) (zeros : List Swirl.Expr) (requests : List Interaction)
    (splits : List Split) : Member :=
  ⟨229, true, selector, 112 + selector, [c 20, c 27], zeros, requests, splits⟩

/-- `llt-offset`: one base at column 34 with offsets `ka < kb` at columns 41 and 44. -/
def orderOffset : Member :=
  orderMember 0 []
    [⟨112, [c 20, c 34, c 41], c 0, 1⟩, ⟨112, [c 27, c 34, c 44], c 0, 1⟩]
    [⟨c 0, c 41, 42, 43⟩, ⟨c 0, c 44, 45, 46⟩,
      ⟨c 0, k (-1) +ₑ c 41 *ₑ k (-1) +ₑ c 44, 47, 48⟩]

/-- `llt-zero`: the base at column 40 is ZERO and the base at column 47 is not. -/
def orderZero : Member :=
  orderMember 1
    [c 1 *ₑ c 41, c 1 *ₑ (c 48 *ₑ c 55 -ₑ (k 1 +ₑ c 54 *ₑ k (-1))), c 1 *ₑ c 54]
    [levelRecord (c 1) 40, levelRecord (c 1) 47,
      ⟨112, [c 20, c 40, c 34], c 1, 1⟩, ⟨112, [c 27, c 47, c 37], c 1, 1⟩] []

/-- `llt-max`: the first base is MAX and the second is IMAX or PARAM. -/
def orderMax : Member :=
  orderMember 2
    [c 2 *ₑ (c 41 -ₑ k 3), c 2 *ₑ ((k (-4) +ₑ c 48) *ₑ (k (-1) +ₑ c 48))]
    [levelRecord (c 2) 40, levelRecord (c 2) 47,
      ⟨112, [c 20, c 40, c 34], c 2, 1⟩, ⟨112, [c 27, c 47, c 37], c 2, 1⟩] []

/-- `llt-imax`: the first base is IMAX and the second is PARAM. -/
def orderIMax : Member :=
  orderMember 3
    [c 3 *ₑ (c 41 -ₑ k 4), c 3 *ₑ (c 48 -ₑ k 1)]
    [levelRecord (c 3) 40, levelRecord (c 3) 47,
      ⟨112, [c 20, c 40, c 34], c 3, 1⟩, ⟨112, [c 27, c 47, c 37], c 3, 1⟩] []

/-- `llt-param`: both bases are PARAM, with indices `i < j` at columns 34 and 37. -/
def orderParam : Member :=
  orderMember 4
    [c 4 *ₑ (c 47 -ₑ k 1), c 4 *ₑ (c 48 -ₑ c 34), c 4 *ₑ (c 54 -ₑ k 1), c 4 *ₑ (c 55 -ₑ c 37)]
    [levelRecord (c 4) 46, levelRecord (c 4) 53,
      ⟨112, [c 20, c 46, c 40], c 4, 1⟩, ⟨112, [c 27, c 53, c 43], c 4, 1⟩]
    [⟨c 4, c 34, 35, 36⟩, ⟨c 4, c 37, 38, 39⟩,
      ⟨c 4, k (-1) +ₑ c 34 *ₑ k (-1) +ₑ c 37, 60, 61⟩]

/-- `llt-lhs`: both bases are MAX or both IMAX, and their left children at
columns 40 and 47 are ordered. -/
def orderLhs : Member :=
  orderMember 5
    [c 5 *ₑ ((k (-3) +ₑ c 69) *ₑ (k (-4) +ₑ c 69)), c 5 *ₑ (c 70 -ₑ c 40),
      c 5 *ₑ (c 71 -ₑ c 54), c 5 *ₑ (c 76 -ₑ c 69), c 5 *ₑ (c 77 -ₑ c 47),
      c 5 *ₑ (c 78 -ₑ c 61)]
    [levelRecord (c 5) 68, levelRecord (c 5) 75,
      ⟨112, [c 20, c 68, c 34], c 5, 1⟩, ⟨112, [c 27, c 75, c 37], c 5, 1⟩,
      ⟨140, [c 40, c 47], c 5, 1⟩] []

/-- `llt-rhs`: both bases are MAX or both IMAX with the same left child at
column 40, and their right children at columns 47 and 54 are ordered. -/
def orderRhs : Member :=
  orderMember 6
    [c 6 *ₑ ((k (-3) +ₑ c 62) *ₑ (k (-4) +ₑ c 62)), c 6 *ₑ (c 63 -ₑ c 40),
      c 6 *ₑ (c 64 -ₑ c 47), c 6 *ₑ (c 69 -ₑ c 62), c 6 *ₑ (c 70 -ₑ c 40),
      c 6 *ₑ (c 71 -ₑ c 54)]
    [levelRecord (c 6) 61, levelRecord (c 6) 68,
      ⟨112, [c 20, c 61, c 34], c 6, 1⟩, ⟨112, [c 27, c 68, c 37], c 6, 1⟩,
      ⟨140, [c 47, c 54], c 6, 1⟩] []

def orderMembers : List Member :=
  [orderOffset, orderZero, orderMax, orderIMax, orderParam, orderLhs, orderRhs]

def checkOrder (key : OracleCircuit) : Bool := checkBus key 140 orderMembers

#guard Generated.candidateCircuit.any checkOrder

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A unit request `[a, b]` on bus 140 is an LLt derivation of the levels
read at `a` and `b`. -/
theorem order_of_request (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (offset : checkOffset key = true)
    (check : checkOrder key = true) {a b : F} (sent : ((140, [a, b]), (1 : F)) ∈ events) :
    Core.LLt (Levels.read traces a) (Levels.read traces b) := by
  induction rank : a.val using Nat.strong_induction_on generalizing a b with
  | ind _ ih =>
    obtain ⟨m, listed, r, h, fields⟩ := receive batch (by decide : 140 ≠ 2) check sent
    simp only [orderMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
    have decompose {l base n : F} (request : ((112, [l, base, n]), (1 : F)) ∈ events) :=
      offset_of_request batch level offset request
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have left : ((112, [cell r.cur 20, cell r.cur 34, cell r.cur 41]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 34, c 41]) (count := c 0) (by simp [orderOffset, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 34, cell r.cur 44]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 34, c 44]) (count := c 0) (by simp [orderOffset, orderMember])
          h.selected
      have ka : (cell r.cur 41).val < 2 ^ 28 :=
        h.bound (value := c 41) (lo := 42) (hi := 43) (by simp [orderOffset, orderMember])
      have kb : (cell r.cur 44).val < 2 ^ 28 :=
        h.bound (value := c 44) (lo := 45) (hi := 46) (by simp [orderOffset, orderMember])
      have gap := h.bound (value := k (-1) +ₑ c 41 *ₑ k (-1) +ₑ c 44) (lo := 47) (hi := 48)
        (by simp [orderOffset, orderMember])
      have strict := (Range.lt28 ka kb gap (by simp only [total]; grind)).1
      exact .llt_offset _ _ _ _ _ (decompose left).1 (decompose right).1 strict
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have x := h.record batch level (gate := c 1) (start := 40)
        (by simp [orderZero, orderMember]) h.selected
      have y := h.record batch level (gate := c 1) (start := 47)
        (by simp [orderZero, orderMember]) h.selected
      have left : ((112, [cell r.cur 20, cell r.cur 40, cell r.cur 34]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 40, c 34]) (count := c 1) (by simp [orderZero, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 47, cell r.cur 37]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 47, c 37]) (count := c 1) (by simp [orderZero, orderMember])
          h.selected
      have tag : cell r.cur 41 = 0 := h.gated (poly := c 41) (by simp [orderZero, orderMember])
      have cleared : cell r.cur 54 = 0 :=
        h.gated (poly := c 54) (by simp [orderZero, orderMember])
      have witness := h.gated (poly := c 48 *ₑ c 55 -ₑ (k 1 +ₑ c 54 *ₑ k (-1)))
        (by simp [orderZero, orderMember])
      simp only [total] at witness
      have other : cell r.cur 48 ≠ 0 := nonzero_of_indicator witness cleared
      have first := (decompose left).1
      rw [x.shape.isZero tag] at first
      exact .llt_zero _ _ _ _ _ first (decompose right).1 (y.shape.ne_zero other)
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have x := h.record batch level (gate := c 2) (start := 40)
        (by simp [orderMax, orderMember]) h.selected
      have y := h.record batch level (gate := c 2) (start := 47)
        (by simp [orderMax, orderMember]) h.selected
      have left : ((112, [cell r.cur 20, cell r.cur 40, cell r.cur 34]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 40, c 34]) (count := c 2) (by simp [orderMax, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 47, cell r.cur 37]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 47, c 37]) (count := c 2) (by simp [orderMax, orderMember])
          h.selected
      have tag : cell r.cur 41 = 3 :=
        eq_of_sub (h.gated (poly := c 41 -ₑ k 3) (by simp [orderMax, orderMember]))
      have either := h.gated (poly := (k (-4) +ₑ c 48) *ₑ (k (-1) +ₑ c 48))
        (by simp [orderMax, orderMember])
      simp only [total] at either
      have first := (decompose left).1
      rw [(x.shape.isMax tag).2.2] at first
      refine .llt_max _ _ _ _ _ _ _ first (decompose right).1 ?_
      rcases one_of_two either with four | one
      · exact .inr ⟨_, _, (y.shape.isIMax (eq_of_shift four)).2.2⟩
      · exact .inl ⟨_, y.shape.isParam (eq_of_shift one)⟩
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have x := h.record batch level (gate := c 3) (start := 40)
        (by simp [orderIMax, orderMember]) h.selected
      have y := h.record batch level (gate := c 3) (start := 47)
        (by simp [orderIMax, orderMember]) h.selected
      have left : ((112, [cell r.cur 20, cell r.cur 40, cell r.cur 34]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 40, c 34]) (count := c 3) (by simp [orderIMax, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 47, cell r.cur 37]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 47, c 37]) (count := c 3) (by simp [orderIMax, orderMember])
          h.selected
      have tag : cell r.cur 41 = 4 :=
        eq_of_sub (h.gated (poly := c 41 -ₑ k 4) (by simp [orderIMax, orderMember]))
      have other : cell r.cur 48 = 1 :=
        eq_of_sub (h.gated (poly := c 48 -ₑ k 1) (by simp [orderIMax, orderMember]))
      have first := (decompose left).1
      have second := (decompose right).1
      rw [(x.shape.isIMax tag).2.2] at first
      rw [y.shape.isParam other] at second
      exact .llt_imax _ _ _ _ _ _ _ first second
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have x := h.record batch level (gate := c 4) (start := 46)
        (by simp [orderParam, orderMember]) h.selected
      have y := h.record batch level (gate := c 4) (start := 53)
        (by simp [orderParam, orderMember]) h.selected
      have left : ((112, [cell r.cur 20, cell r.cur 46, cell r.cur 40]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 46, c 40]) (count := c 4) (by simp [orderParam, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 53, cell r.cur 43]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 53, c 43]) (count := c 4) (by simp [orderParam, orderMember])
          h.selected
      have tag : cell r.cur 47 = 1 :=
        eq_of_sub (h.gated (poly := c 47 -ₑ k 1) (by simp [orderParam, orderMember]))
      have index : cell r.cur 48 = cell r.cur 34 :=
        eq_of_sub (h.gated (poly := c 48 -ₑ c 34) (by simp [orderParam, orderMember]))
      have other : cell r.cur 54 = 1 :=
        eq_of_sub (h.gated (poly := c 54 -ₑ k 1) (by simp [orderParam, orderMember]))
      have otherIndex : cell r.cur 55 = cell r.cur 37 :=
        eq_of_sub (h.gated (poly := c 55 -ₑ c 37) (by simp [orderParam, orderMember]))
      have i : (cell r.cur 34).val < 2 ^ 28 :=
        h.bound (value := c 34) (lo := 35) (hi := 36) (by simp [orderParam, orderMember])
      have j : (cell r.cur 37).val < 2 ^ 28 :=
        h.bound (value := c 37) (lo := 38) (hi := 39) (by simp [orderParam, orderMember])
      have gap := h.bound (value := k (-1) +ₑ c 34 *ₑ k (-1) +ₑ c 37) (lo := 60) (hi := 61)
        (by simp [orderParam, orderMember])
      have strict := (Range.lt28 i j gap (by simp only [total]; grind)).1
      have first := (decompose left).1
      have second := (decompose right).1
      rw [x.shape.isParam tag, index] at first
      rw [y.shape.isParam other, otherIndex] at second
      exact .llt_param _ _ _ _ _ _ first second strict
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have x := h.record batch level (gate := c 5) (start := 68)
        (by simp [orderLhs, orderMember]) h.selected
      have y := h.record batch level (gate := c 5) (start := 75)
        (by simp [orderLhs, orderMember]) h.selected
      have left : ((112, [cell r.cur 20, cell r.cur 68, cell r.cur 34]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 68, c 34]) (count := c 5) (by simp [orderLhs, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 75, cell r.cur 37]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 75, c 37]) (count := c 5) (by simp [orderLhs, orderMember])
          h.selected
      have children : ((140, [cell r.cur 40, cell r.cur 47]), (1 : F)) ∈ events :=
        h.request (message := [c 40, c 47]) (count := c 5) (by simp [orderLhs, orderMember])
          h.selected
      have either := h.gated (poly := (k (-3) +ₑ c 69) *ₑ (k (-4) +ₑ c 69))
        (by simp [orderLhs, orderMember])
      simp only [total] at either
      have p : cell r.cur 70 = cell r.cur 40 :=
        eq_of_sub (h.gated (poly := c 70 -ₑ c 40) (by simp [orderLhs, orderMember]))
      have q : cell r.cur 71 = cell r.cur 54 :=
        eq_of_sub (h.gated (poly := c 71 -ₑ c 54) (by simp [orderLhs, orderMember]))
      have same : cell r.cur 76 = cell r.cur 69 :=
        eq_of_sub (h.gated (poly := c 76 -ₑ c 69) (by simp [orderLhs, orderMember]))
      have p' : cell r.cur 77 = cell r.cur 47 :=
        eq_of_sub (h.gated (poly := c 77 -ₑ c 47) (by simp [orderLhs, orderMember]))
      have q' : cell r.cur 78 = cell r.cur 61 :=
        eq_of_sub (h.gated (poly := c 78 -ₑ c 61) (by simp [orderLhs, orderMember]))
      obtain ⟨first, below⟩ := decompose left
      have second := (decompose right).1
      rcases one_of_two either with three | four
      · have tag : cell r.cur 69 = 3 := eq_of_shift three
        obtain ⟨before, _, value⟩ := x.shape.isMax tag
        rw [value, p, q] at first
        rw [(y.shape.isMax (same.trans tag)).2.2, p', q'] at second
        rw [p] at before
        exact .llt_lhs _ _ _ _ false _ _ _ _ first second
          (ih _ (by omega) children rfl)
      · have tag : cell r.cur 69 = 4 := eq_of_shift four
        obtain ⟨before, _, value⟩ := x.shape.isIMax tag
        rw [value, p, q] at first
        rw [(y.shape.isIMax (same.trans tag)).2.2, p', q'] at second
        rw [p] at before
        exact .llt_lhs _ _ _ _ true _ _ _ _ first second
          (ih _ (by omega) children rfl)
    · have message : [a, b] = [cell r.cur 20, cell r.cur 27] := fields
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl⟩ := message
      have x := h.record batch level (gate := c 6) (start := 61)
        (by simp [orderRhs, orderMember]) h.selected
      have y := h.record batch level (gate := c 6) (start := 68)
        (by simp [orderRhs, orderMember]) h.selected
      have left : ((112, [cell r.cur 20, cell r.cur 61, cell r.cur 34]), (1 : F)) ∈ events :=
        h.request (message := [c 20, c 61, c 34]) (count := c 6) (by simp [orderRhs, orderMember])
          h.selected
      have right : ((112, [cell r.cur 27, cell r.cur 68, cell r.cur 37]), (1 : F)) ∈ events :=
        h.request (message := [c 27, c 68, c 37]) (count := c 6) (by simp [orderRhs, orderMember])
          h.selected
      have children : ((140, [cell r.cur 47, cell r.cur 54]), (1 : F)) ∈ events :=
        h.request (message := [c 47, c 54]) (count := c 6) (by simp [orderRhs, orderMember])
          h.selected
      have either := h.gated (poly := (k (-3) +ₑ c 62) *ₑ (k (-4) +ₑ c 62))
        (by simp [orderRhs, orderMember])
      simp only [total] at either
      have p : cell r.cur 63 = cell r.cur 40 :=
        eq_of_sub (h.gated (poly := c 63 -ₑ c 40) (by simp [orderRhs, orderMember]))
      have q : cell r.cur 64 = cell r.cur 47 :=
        eq_of_sub (h.gated (poly := c 64 -ₑ c 47) (by simp [orderRhs, orderMember]))
      have same : cell r.cur 69 = cell r.cur 62 :=
        eq_of_sub (h.gated (poly := c 69 -ₑ c 62) (by simp [orderRhs, orderMember]))
      have p' : cell r.cur 70 = cell r.cur 40 :=
        eq_of_sub (h.gated (poly := c 70 -ₑ c 40) (by simp [orderRhs, orderMember]))
      have q' : cell r.cur 71 = cell r.cur 54 :=
        eq_of_sub (h.gated (poly := c 71 -ₑ c 54) (by simp [orderRhs, orderMember]))
      obtain ⟨first, below⟩ := decompose left
      have second := (decompose right).1
      rcases one_of_two either with three | four
      · have tag : cell r.cur 62 = 3 := eq_of_shift three
        obtain ⟨_, before, value⟩ := x.shape.isMax tag
        rw [value, p, q] at first
        rw [(y.shape.isMax (same.trans tag)).2.2, p', q'] at second
        rw [q] at before
        exact .llt_rhs _ _ _ _ false _ _ _ first second
          (ih _ (by omega) children rfl)
      · have tag : cell r.cur 62 = 4 := eq_of_shift four
        obtain ⟨_, before, value⟩ := x.shape.isIMax tag
        rw [value, p, q] at first
        rw [(y.shape.isIMax (same.trans tag)).2.2, p', q'] at second
        rw [q] at before
        exact .llt_rhs _ _ _ _ true _ _ _ first second
          (ih _ (by omega) children rfl)

end VLean.K.LevelMax
