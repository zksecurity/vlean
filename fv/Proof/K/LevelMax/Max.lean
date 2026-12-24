import Proof.K.LevelMax.Order

/-! LMaxS from the first eight members of AIR 228 (`group-level-combine`),
emitted by `Rule::simplifying_max` in `crates/vlean-circuit/src/rule/simplify.rs`.
Columns 14 and 21 hold the two operands, with their records at columns 14 to
20 and 21 to 27. No member requests LMaxS, so each request is read from one row. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- One member of AIR 228 with the given provider message. -/
def combineMember (selector : Nat) (message : List Swirl.Expr) (zeros : List Swirl.Expr)
    (requests : List Interaction) (splits : List Split) : Member :=
  ⟨228, true, selector, 85 + selector, message, zeros, requests, splits⟩

/-- `lmax-explicit`: both bases, at columns 28 and 35, are ZERO. The offsets
are at columns 42 and 45, and `max_by` picks the result at column 48. -/
def maxExplicit : Member :=
  combineMember 0 [c 14, c 21, c 48]
    [c 0 *ₑ c 29, c 0 *ₑ c 36, c 0 *ₑ (c 55 *ₑ (k (-1) +ₑ c 55)),
      c 0 *ₑ (c 55 *ₑ (c 42 +ₑ c 45 *ₑ k (-1)) -ₑ c 56),
      c 0 *ₑ (c 55 *ₑ (c 14 +ₑ c 21 *ₑ k (-1)) -ₑ (c 21 *ₑ k (-1) +ₑ c 48))]
    [levelRecord (c 0) 28, levelRecord (c 0) 35,
      ⟨112, [c 14, c 28, c 42], c 0, 1⟩, ⟨112, [c 21, c 35, c 45], c 0, 1⟩]
    [⟨c 0, c 42, 43, 44⟩, ⟨c 0, c 45, 46, 47⟩,
      ⟨c 0, k (-1) +ₑ c 42 *ₑ k (-1) +ₑ c 45 +ₑ c 55 +ₑ c 56 *ₑ k 2, 57, 58⟩]

/-- `lmax-same`. -/
def maxSame : Member := combineMember 1 [c 14, c 14, c 14] [] [] []

/-- `lmax-zero-l`: the left operand is ZERO. -/
def maxZeroL : Member :=
  combineMember 2 [c 14, c 21, c 21] [c 2 *ₑ c 15] [levelRecord (c 2) 14] []

/-- `lmax-zero-r`: the right operand is ZERO. -/
def maxZeroR : Member :=
  combineMember 3 [c 14, c 21, c 14] [c 3 *ₑ c 22] [levelRecord (c 3) 21] []

/-- `lmax-absorb-r`: the right operand is the MAX of the levels at columns 28
and 35, one of which is the left operand. -/
def maxAbsorbR : Member :=
  combineMember 4 [c 14, c 21, c 21]
    [c 4 *ₑ (c 22 -ₑ k 3), c 4 *ₑ (c 23 -ₑ c 28), c 4 *ₑ (c 24 -ₑ c 35),
      c 4 *ₑ ((c 14 +ₑ c 28 *ₑ k (-1)) *ₑ (c 14 +ₑ c 35 *ₑ k (-1)))]
    [levelRecord (c 4) 21] []

/-- `lmax-absorb-l`: the left operand is the MAX of the levels at columns 28
and 35, one of which is the right operand. -/
def maxAbsorbL : Member :=
  combineMember 5 [c 14, c 21, c 14]
    [c 5 *ₑ (c 15 -ₑ k 3), c 5 *ₑ (c 16 -ₑ c 28), c 5 *ₑ (c 17 -ₑ c 35),
      c 5 *ₑ ((c 21 +ₑ c 28 *ₑ k (-1)) *ₑ (c 21 +ₑ c 35 *ₑ k (-1)))]
    [levelRecord (c 5) 14] []

/-- `lmax-offset`: one base at column 28, offsets at columns 35 and 38, and
the result picked by `max_by` at column 41. -/
def maxOffset : Member :=
  combineMember 6 [c 14, c 21, c 41]
    [c 6 *ₑ (c 48 *ₑ (k (-1) +ₑ c 48)),
      c 6 *ₑ (c 48 *ₑ (c 35 +ₑ c 38 *ₑ k (-1)) -ₑ c 49),
      c 6 *ₑ (c 48 *ₑ (c 14 +ₑ c 21 *ₑ k (-1)) -ₑ (c 21 *ₑ k (-1) +ₑ c 41))]
    [⟨112, [c 14, c 28, c 35], c 6, 1⟩, ⟨112, [c 21, c 28, c 38], c 6, 1⟩]
    [⟨c 6, c 35, 36, 37⟩, ⟨c 6, c 38, 39, 40⟩,
      ⟨c 6, k (-1) +ₑ c 35 *ₑ k (-1) +ₑ c 38 +ₑ c 48 +ₑ c 49 *ₑ k 2, 50, 51⟩]

/-- `lmax-plain`: the result at column 63 is the MAX of both operands, neither
operand is ZERO, the bases at columns 28 and 35 differ, and each operand
differs from both children of the other when that one is a MAX. Columns 77 and
82 are the MAX indicators of the right and the left operand. -/
def maxPlain : Member :=
  combineMember 7 [c 14, c 21, c 63]
    [c 7 *ₑ (c 64 -ₑ k 3), c 7 *ₑ (c 65 -ₑ c 14), c 7 *ₑ (c 66 -ₑ c 21),
      c 7 *ₑ (c 15 *ₑ c 71 -ₑ (k 1 +ₑ c 70 *ₑ k (-1))), c 7 *ₑ c 70,
      c 7 *ₑ (c 22 *ₑ c 73 -ₑ (k 1 +ₑ c 72 *ₑ k (-1))), c 7 *ₑ c 72,
      c 7 *ₑ (c 48 *ₑ (k (-1) +ₑ c 48)), c 7 *ₑ (c 48 *ₑ (c 28 *ₑ k (-1) +ₑ c 35) -ₑ c 74),
      c 7 *ₑ ((k (-3) +ₑ c 22) *ₑ c 76 -ₑ (k 1 +ₑ c 75 *ₑ k (-1))), c 7 *ₑ (c 75 -ₑ c 77),
      c 7 *ₑ (c 51 *ₑ (k (-1) +ₑ c 51)), c 7 *ₑ (c 51 *ₑ (c 14 *ₑ k (-1) +ₑ c 23) -ₑ c 78),
      c 7 *ₑ (c 54 *ₑ (k (-1) +ₑ c 54)), c 7 *ₑ (c 54 *ₑ (c 14 *ₑ k (-1) +ₑ c 24) -ₑ c 79),
      c 7 *ₑ ((k (-3) +ₑ c 15) *ₑ c 81 -ₑ (k 1 +ₑ c 80 *ₑ k (-1))), c 7 *ₑ (c 80 -ₑ c 82),
      c 7 *ₑ (c 42 *ₑ (k (-1) +ₑ c 42)), c 7 *ₑ (c 42 *ₑ (c 16 +ₑ c 21 *ₑ k (-1)) -ₑ c 83),
      c 7 *ₑ (c 45 *ₑ (k (-1) +ₑ c 45)), c 7 *ₑ (c 45 *ₑ (c 17 +ₑ c 21 *ₑ k (-1)) -ₑ c 84)]
    [levelRecord (c 7) 14, levelRecord (c 7) 21, levelRecord (c 7) 63,
      ⟨112, [c 14, c 28, c 57], c 7, 1⟩, ⟨112, [c 21, c 35, c 60], c 7, 1⟩,
      distinctRequest (c 7) 28 35 74,
      distinctRequest (c 7 *ₑ c 77) 14 23 78, distinctRequest (c 7 *ₑ c 77) 14 24 79,
      distinctRequest (c 7 *ₑ c 82) 21 16 83, distinctRequest (c 7 *ₑ c 82) 21 17 84] []

def maxMembers : List Member :=
  [maxExplicit, maxSame, maxZeroL, maxZeroR, maxAbsorbR, maxAbsorbL, maxOffset, maxPlain]

def checkMax (key : OracleCircuit) : Bool := checkBus key 113 maxMembers

#guard Generated.candidateCircuit.any checkMax

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- The result of `max_by` on the offsets of two LOffset decompositions is
the conditional of the `explicit` and `offset` rules. -/
private theorem picked {read : F → Level} {a b out ka kb : F}
    (rule : Core.LMaxS (read a) (read b) (if kb.val ≤ ka.val then read a else read b))
    (pick : (kb.val ≤ ka.val ∧ out = a) ∨ (ka.val < kb.val ∧ out = b)) :
    Core.LMaxS (read a) (read b) (read out) := by
  rcases pick with ⟨le, eq⟩ | ⟨lt, eq⟩
  · rw [ite_eq_left le] at rule
    rw [eq]
    exact rule
  · rw [ite_eq_right (by omega)] at rule
    rw [eq]
    exact rule

/-- A unit request `[a, b, out]` on bus 113 is an LMaxS derivation of the
levels read at its three indices. -/
theorem max_of_request (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (offset : checkOffset key = true)
    (order : checkOrder key = true) (check : checkMax key = true)
    {a b out : F} (sent : ((113, [a, b, out]), (1 : F)) ∈ events) :
    Core.LMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out) := by
  obtain ⟨m, listed, r, h, fields⟩ := receive batch (by decide : 113 ≠ 2) check sent
  simp only [maxMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
  have decompose {l base n : F} (request : ((112, [l, base, n]), (1 : F)) ∈ events) :=
    offset_of_request batch level offset request
  have less {p q : F} (request : ((140, [p, q]), (1 : F)) ∈ events) :
      Core.LLt (Levels.read traces p) (Levels.read traces q) :=
    order_of_request batch level offset order request
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 48] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 0) (start := 28)
      (by simp [maxExplicit, combineMember]) h.selected
    have y := h.record batch level (gate := c 0) (start := 35)
      (by simp [maxExplicit, combineMember]) h.selected
    have left : ((112, [cell r.cur 14, cell r.cur 28, cell r.cur 42]), (1 : F)) ∈ events :=
      h.request (message := [c 14, c 28, c 42]) (count := c 0)
        (by simp [maxExplicit, combineMember]) h.selected
    have right : ((112, [cell r.cur 21, cell r.cur 35, cell r.cur 45]), (1 : F)) ∈ events :=
      h.request (message := [c 21, c 35, c 45]) (count := c 0)
        (by simp [maxExplicit, combineMember]) h.selected
    have tag : cell r.cur 29 = 0 := h.gated (poly := c 29) (by simp [maxExplicit, combineMember])
    have other : cell r.cur 36 = 0 := h.gated (poly := c 36) (by simp [maxExplicit, combineMember])
    have ka : (cell r.cur 42).val < 2 ^ 28 :=
      h.bound (value := c 42) (lo := 43) (hi := 44) (by simp [maxExplicit, combineMember])
    have kb : (cell r.cur 45).val < 2 ^ 28 :=
      h.bound (value := c 45) (lo := 46) (hi := 47) (by simp [maxExplicit, combineMember])
    have range := h.bound (value := k (-1) +ₑ c 42 *ₑ k (-1) +ₑ c 45 +ₑ c 55 +ₑ c 56 *ₑ k 2)
      (lo := 57) (hi := 58) (by simp [maxExplicit, combineMember])
    have bit := h.gated (poly := c 55 *ₑ (k (-1) +ₑ c 55)) (by simp [maxExplicit, combineMember])
    have scaled := h.gated (poly := c 55 *ₑ (c 42 +ₑ c 45 *ₑ k (-1)) -ₑ c 56)
      (by simp [maxExplicit, combineMember])
    have chosen := h.gated
      (poly := c 55 *ₑ (c 14 +ₑ c 21 *ₑ k (-1)) -ₑ (c 21 *ₑ k (-1) +ₑ c 48))
      (by simp [maxExplicit, combineMember])
    simp only [total] at range bit scaled chosen
    have first := (decompose left).1
    have second := (decompose right).1
    rw [x.shape.isZero tag] at first
    rw [y.shape.isZero other] at second
    exact picked (.lmax_explicit _ _ _ _ first second) (selection ka kb bit scaled range chosen)
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 14, cell r.cur 14] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    exact .lmax_same _
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 21] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 2) (start := 14)
      (by simp [maxZeroL, combineMember]) h.selected
    have tag : cell r.cur 15 = 0 := h.gated (poly := c 15) (by simp [maxZeroL, combineMember])
    rw [x.shape.isZero tag]
    exact .lmax_zero_l _
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 14] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have y := h.record batch level (gate := c 3) (start := 21)
      (by simp [maxZeroR, combineMember]) h.selected
    have tag : cell r.cur 22 = 0 := h.gated (poly := c 22) (by simp [maxZeroR, combineMember])
    rw [y.shape.isZero tag]
    exact .lmax_zero_r _
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 21] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have y := h.record batch level (gate := c 4) (start := 21)
      (by simp [maxAbsorbR, combineMember]) h.selected
    have tag : cell r.cur 22 = 3 :=
      eq_of_sub (h.gated (poly := c 22 -ₑ k 3) (by simp [maxAbsorbR, combineMember]))
    have p : cell r.cur 23 = cell r.cur 28 :=
      eq_of_sub (h.gated (poly := c 23 -ₑ c 28) (by simp [maxAbsorbR, combineMember]))
    have q : cell r.cur 24 = cell r.cur 35 :=
      eq_of_sub (h.gated (poly := c 24 -ₑ c 35) (by simp [maxAbsorbR, combineMember]))
    have either := h.gated (poly := (c 14 +ₑ c 28 *ₑ k (-1)) *ₑ (c 14 +ₑ c 35 *ₑ k (-1)))
      (by simp [maxAbsorbR, combineMember])
    simp only [total] at either
    rw [(y.shape.isMax tag).2.2, p, q]
    refine .lmax_absorb_r _ _ _ ?_
    rcases one_of_two either with first | second
    · exact .inl (congrArg (Levels.read traces) (by grind))
    · exact .inr (congrArg (Levels.read traces) (by grind))
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 14] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 5) (start := 14)
      (by simp [maxAbsorbL, combineMember]) h.selected
    have tag : cell r.cur 15 = 3 :=
      eq_of_sub (h.gated (poly := c 15 -ₑ k 3) (by simp [maxAbsorbL, combineMember]))
    have p : cell r.cur 16 = cell r.cur 28 :=
      eq_of_sub (h.gated (poly := c 16 -ₑ c 28) (by simp [maxAbsorbL, combineMember]))
    have q : cell r.cur 17 = cell r.cur 35 :=
      eq_of_sub (h.gated (poly := c 17 -ₑ c 35) (by simp [maxAbsorbL, combineMember]))
    have either := h.gated (poly := (c 21 +ₑ c 28 *ₑ k (-1)) *ₑ (c 21 +ₑ c 35 *ₑ k (-1)))
      (by simp [maxAbsorbL, combineMember])
    simp only [total] at either
    rw [(x.shape.isMax tag).2.2, p, q]
    refine .lmax_absorb_l _ _ _ ?_
    rcases one_of_two either with first | second
    · exact .inl (congrArg (Levels.read traces) (by grind))
    · exact .inr (congrArg (Levels.read traces) (by grind))
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 41] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have left : ((112, [cell r.cur 14, cell r.cur 28, cell r.cur 35]), (1 : F)) ∈ events :=
      h.request (message := [c 14, c 28, c 35]) (count := c 6)
        (by simp [maxOffset, combineMember]) h.selected
    have right : ((112, [cell r.cur 21, cell r.cur 28, cell r.cur 38]), (1 : F)) ∈ events :=
      h.request (message := [c 21, c 28, c 38]) (count := c 6)
        (by simp [maxOffset, combineMember]) h.selected
    have ka : (cell r.cur 35).val < 2 ^ 28 :=
      h.bound (value := c 35) (lo := 36) (hi := 37) (by simp [maxOffset, combineMember])
    have kb : (cell r.cur 38).val < 2 ^ 28 :=
      h.bound (value := c 38) (lo := 39) (hi := 40) (by simp [maxOffset, combineMember])
    have range := h.bound (value := k (-1) +ₑ c 35 *ₑ k (-1) +ₑ c 38 +ₑ c 48 +ₑ c 49 *ₑ k 2)
      (lo := 50) (hi := 51) (by simp [maxOffset, combineMember])
    have bit := h.gated (poly := c 48 *ₑ (k (-1) +ₑ c 48)) (by simp [maxOffset, combineMember])
    have scaled := h.gated (poly := c 48 *ₑ (c 35 +ₑ c 38 *ₑ k (-1)) -ₑ c 49)
      (by simp [maxOffset, combineMember])
    have chosen := h.gated
      (poly := c 48 *ₑ (c 14 +ₑ c 21 *ₑ k (-1)) -ₑ (c 21 *ₑ k (-1) +ₑ c 41))
      (by simp [maxOffset, combineMember])
    simp only [total] at range bit scaled chosen
    exact picked (.lmax_offset _ _ _ _ _ (decompose left).1 (decompose right).1)
      (selection ka kb bit scaled range chosen)
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 63] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 7) (start := 14)
      (by simp [maxPlain, combineMember]) h.selected
    have y := h.record batch level (gate := c 7) (start := 21)
      (by simp [maxPlain, combineMember]) h.selected
    have z := h.record batch level (gate := c 7) (start := 63)
      (by simp [maxPlain, combineMember]) h.selected
    have tag : cell r.cur 64 = 3 :=
      eq_of_sub (h.gated (poly := c 64 -ₑ k 3) (by simp [maxPlain, combineMember]))
    have p : cell r.cur 65 = cell r.cur 14 :=
      eq_of_sub (h.gated (poly := c 65 -ₑ c 14) (by simp [maxPlain, combineMember]))
    have q : cell r.cur 66 = cell r.cur 21 :=
      eq_of_sub (h.gated (poly := c 66 -ₑ c 21) (by simp [maxPlain, combineMember]))
    have leftCleared : cell r.cur 70 = 0 :=
      h.gated (poly := c 70) (by simp [maxPlain, combineMember])
    have leftWitness := h.gated (poly := c 15 *ₑ c 71 -ₑ (k 1 +ₑ c 70 *ₑ k (-1)))
      (by simp [maxPlain, combineMember])
    have rightCleared : cell r.cur 72 = 0 :=
      h.gated (poly := c 72) (by simp [maxPlain, combineMember])
    have rightWitness := h.gated (poly := c 22 *ₑ c 73 -ₑ (k 1 +ₑ c 72 *ₑ k (-1)))
      (by simp [maxPlain, combineMember])
    have rightMax := h.gated (poly := (k (-3) +ₑ c 22) *ₑ c 76 -ₑ (k 1 +ₑ c 75 *ₑ k (-1)))
      (by simp [maxPlain, combineMember])
    have rightGate : cell r.cur 75 = cell r.cur 77 :=
      eq_of_sub (h.gated (poly := c 75 -ₑ c 77) (by simp [maxPlain, combineMember]))
    have leftMax := h.gated (poly := (k (-3) +ₑ c 15) *ₑ c 81 -ₑ (k 1 +ₑ c 80 *ₑ k (-1)))
      (by simp [maxPlain, combineMember])
    have leftGate : cell r.cur 80 = cell r.cur 82 :=
      eq_of_sub (h.gated (poly := c 80 -ₑ c 82) (by simp [maxPlain, combineMember]))
    simp only [total] at leftWitness rightWitness rightMax leftMax
    have left : ((112, [cell r.cur 14, cell r.cur 28, cell r.cur 57]), (1 : F)) ∈ events :=
      h.request (message := [c 14, c 28, c 57]) (count := c 7)
        (by simp [maxPlain, combineMember]) h.selected
    have right : ((112, [cell r.cur 21, cell r.cur 35, cell r.cur 60]), (1 : F)) ∈ events :=
      h.request (message := [c 21, c 35, c 60]) (count := c 7)
        (by simp [maxPlain, combineMember]) h.selected
    have bases : Core.distinctLevels (Levels.read traces (cell r.cur 28))
        (Levels.read traces (cell r.cur 35)) :=
      h.distinct (read := Levels.read traces) less (gate := c 7) (bit := 48) (p := 28) (q := 35)
        (swap := 74) (by simp [maxPlain, combineMember])
        (swap_of_left (h.gated (poly := c 48 *ₑ (c 28 *ₑ k (-1) +ₑ c 35) -ₑ c 74)
          (by simp [maxPlain, combineMember])))
        (by simp [maxPlain, combineMember]) h.selected
    have rightChildren : Core.distinctChildren (Levels.read traces (cell r.cur 21))
        (Levels.read traces (cell r.cur 14)) := by
      by_cases isMax : cell r.cur 22 = 3
      · have on : cell r.cur 77 = 1 :=
          rightGate.symm.trans (indicator_of_zero rightMax (shift_of_eq isMax))
        have active : total params r (c 7 *ₑ c 77) = 1 := active_of_gate h.selected on
        rw [(y.shape.isMax isMax).2.2]
        exact ⟨h.distinct (read := Levels.read traces) less (gate := c 7 *ₑ c 77) (bit := 51)
            (p := 14) (q := 23) (swap := 78) (by simp [maxPlain, combineMember])
            (swap_of_left (h.gated (poly := c 51 *ₑ (c 14 *ₑ k (-1) +ₑ c 23) -ₑ c 78)
              (by simp [maxPlain, combineMember])))
            (by simp [maxPlain, combineMember]) active,
          h.distinct (read := Levels.read traces) less (gate := c 7 *ₑ c 77) (bit := 54)
            (p := 14) (q := 24) (swap := 79) (by simp [maxPlain, combineMember])
            (swap_of_left (h.gated (poly := c 54 *ₑ (c 14 *ₑ k (-1) +ₑ c 24) -ₑ c 79)
              (by simp [maxPlain, combineMember])))
            (by simp [maxPlain, combineMember]) active⟩
      · exact distinctChildren_of_not_max (y.shape.not_max isMax)
    have leftChildren : Core.distinctChildren (Levels.read traces (cell r.cur 14))
        (Levels.read traces (cell r.cur 21)) := by
      by_cases isMax : cell r.cur 15 = 3
      · have on : cell r.cur 82 = 1 :=
          leftGate.symm.trans (indicator_of_zero leftMax (shift_of_eq isMax))
        have active : total params r (c 7 *ₑ c 82) = 1 := active_of_gate h.selected on
        rw [(x.shape.isMax isMax).2.2]
        exact ⟨h.distinct (read := Levels.read traces) less (gate := c 7 *ₑ c 82) (bit := 42)
            (p := 21) (q := 16) (swap := 83) (by simp [maxPlain, combineMember])
            (swap_of_right (h.gated (poly := c 42 *ₑ (c 16 +ₑ c 21 *ₑ k (-1)) -ₑ c 83)
              (by simp [maxPlain, combineMember])))
            (by simp [maxPlain, combineMember]) active,
          h.distinct (read := Levels.read traces) less (gate := c 7 *ₑ c 82) (bit := 45)
            (p := 21) (q := 17) (swap := 84) (by simp [maxPlain, combineMember])
            (swap_of_right (h.gated (poly := c 45 *ₑ (c 17 +ₑ c 21 *ₑ k (-1)) -ₑ c 84)
              (by simp [maxPlain, combineMember])))
            (by simp [maxPlain, combineMember]) active⟩
      · exact distinctChildren_of_not_max (x.shape.not_max isMax)
    rw [(z.shape.isMax tag).2.2, p, q]
    exact .lmax_plain _ _ _ _ _ _
      (x.shape.ne_zero (nonzero_of_indicator leftWitness leftCleared))
      (y.shape.ne_zero (nonzero_of_indicator rightWitness rightCleared))
      (decompose left).1 (decompose right).1 bases rightChildren leftChildren

end VLean.K.LevelMax
