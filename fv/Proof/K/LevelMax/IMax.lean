import Proof.K.LevelMax.Max

/-! LIMaxS from the last six members of AIR 228 (`group-level-combine`),
emitted by `Rule::simplifying_imax` in `crates/vlean-circuit/src/rule/simplify.rs`.
Columns 14 and 21 hold the two operands, with their records at columns 14 to
20 and 21 to 27. The `pos` member requests LMaxS and no member requests LIMaxS. -/

set_option autoImplicit false
namespace VLean.K.LevelMax
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `limax-pos`: the right operand is positive and the result at column 28 is
the LMaxS of both operands. -/
def imaxPos : Member :=
  combineMember 8 [c 14, c 21, c 28] [c 8 *ₑ (c 27 -ₑ k 1)]
    [levelRecord (c 8) 21, ⟨113, [c 14, c 21, c 28], c 8, 1⟩] []

/-- `limax-zero-r`: the right operand is ZERO. -/
def imaxZeroR : Member :=
  combineMember 9 [c 14, c 21, c 21] [c 9 *ₑ c 22] [levelRecord (c 9) 21] []

/-- `limax-zero-l`: the left operand is ZERO. -/
def imaxZeroL : Member :=
  combineMember 10 [c 14, c 21, c 21] [c 10 *ₑ c 15] [levelRecord (c 10) 14] []

/-- `limax-one-l`: the left operand is the SUCC of the ZERO level at column
28, and the right operand is not positive. -/
def imaxOneL : Member :=
  combineMember 11 [c 14, c 21, c 21]
    [c 11 *ₑ (c 15 -ₑ k 2), c 11 *ₑ (c 16 -ₑ c 28), c 11 *ₑ c 29, c 11 *ₑ c 27]
    [levelRecord (c 11) 14, levelRecord (c 11) 21, levelRecord (c 11) 28] []

/-- `limax-same`. -/
def imaxSame : Member := combineMember 12 [c 14, c 14, c 14] [] [] []

/-- `limax-plain`: the result at column 31 is the IMAX of both operands, the
right operand is neither positive nor ZERO, the left operand is not ZERO, and
both differ. Column 44 is the SUCC indicator of the left operand. Under it the
child at column 16 has the kind at column 45, which is not ZERO: column 100
is the product of that kind and its inverse witness at column 52. -/
def imaxPlain : Member :=
  combineMember 13 [c 14, c 21, c 31]
    [c 13 *ₑ (c 32 -ₑ k 4), c 13 *ₑ (c 33 -ₑ c 14), c 13 *ₑ (c 34 -ₑ c 21), c 13 *ₑ c 27,
      c 13 *ₑ (c 22 *ₑ c 39 -ₑ (k 1 +ₑ c 38 *ₑ k (-1))), c 13 *ₑ c 38,
      c 13 *ₑ (c 15 *ₑ c 41 -ₑ (k 1 +ₑ c 40 *ₑ k (-1))), c 13 *ₑ c 40,
      c 13 *ₑ ((k (-2) +ₑ c 15) *ₑ c 43 -ₑ (k 1 +ₑ c 42 *ₑ k (-1))), c 13 *ₑ (c 42 -ₑ c 44),
      c 13 *ₑ c 44 *ₑ (c 100 -ₑ (k 1 +ₑ c 51 *ₑ k (-1))), c 13 *ₑ c 44 *ₑ c 51,
      c 13 *ₑ (c 45 *ₑ c 52 -ₑ c 100),
      c 13 *ₑ (c 28 *ₑ (k (-1) +ₑ c 28)), c 13 *ₑ (c 28 *ₑ (c 14 *ₑ k (-1) +ₑ c 21) -ₑ c 53)]
    [levelRecord (c 13) 14, levelRecord (c 13) 21, levelRecord (c 13) 31,
      ⟨4, [c 16, c 45, c 46, c 47, c 48, c 49, c 50], c 13 *ₑ c 44, 1⟩,
      distinctRequest (c 13) 14 21 53] []

def imaxMembers : List Member :=
  [imaxPos, imaxZeroR, imaxZeroL, imaxOneL, imaxSame, imaxPlain]

def checkIMax (key : OracleCircuit) : Bool := checkBus key 114 imaxMembers

#guard Generated.candidateCircuit.any checkIMax

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A unit request `[a, b, out]` on bus 114 is an LIMaxS derivation of the
levels read at its three indices. -/
theorem imax_of_request (batch : Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (offset : checkOffset key = true)
    (order : checkOrder key = true) (max : checkMax key = true) (check : checkIMax key = true)
    {a b out : F} (sent : ((114, [a, b, out]), (1 : F)) ∈ events) :
    Core.LIMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out) := by
  obtain ⟨m, listed, r, h, fields⟩ := receive batch (by decide : 114 ≠ 2) check sent
  simp only [imaxMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
  have less {p q : F} (request : ((140, [p, q]), (1 : F)) ∈ events) :
      Core.LLt (Levels.read traces p) (Levels.read traces q) :=
    order_of_request batch level offset order request
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 28] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have y := h.record batch level (gate := c 8) (start := 21)
      (by simp [imaxPos, combineMember]) h.selected
    have flag : cell r.cur 27 = 1 :=
      eq_of_sub (h.gated (poly := c 27 -ₑ k 1) (by simp [imaxPos, combineMember]))
    have combine : ((113, [cell r.cur 14, cell r.cur 21, cell r.cur 28]), (1 : F)) ∈ events :=
      h.request (message := [c 14, c 21, c 28]) (count := c 8)
        (by simp [imaxPos, combineMember]) h.selected
    exact .limax_pos _ _ _ (y.positive_of_flag flag)
      (max_of_request batch level offset order max combine)
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 21] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have y := h.record batch level (gate := c 9) (start := 21)
      (by simp [imaxZeroR, combineMember]) h.selected
    have tag : cell r.cur 22 = 0 := h.gated (poly := c 22) (by simp [imaxZeroR, combineMember])
    rw [y.shape.isZero tag]
    exact .limax_zero_r _
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 21] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 10) (start := 14)
      (by simp [imaxZeroL, combineMember]) h.selected
    have tag : cell r.cur 15 = 0 := h.gated (poly := c 15) (by simp [imaxZeroL, combineMember])
    rw [x.shape.isZero tag]
    exact .limax_zero_l _
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 21] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 11) (start := 14)
      (by simp [imaxOneL, combineMember]) h.selected
    have y := h.record batch level (gate := c 11) (start := 21)
      (by simp [imaxOneL, combineMember]) h.selected
    have z := h.record batch level (gate := c 11) (start := 28)
      (by simp [imaxOneL, combineMember]) h.selected
    have tag : cell r.cur 15 = 2 :=
      eq_of_sub (h.gated (poly := c 15 -ₑ k 2) (by simp [imaxOneL, combineMember]))
    have child : cell r.cur 16 = cell r.cur 28 :=
      eq_of_sub (h.gated (poly := c 16 -ₑ c 28) (by simp [imaxOneL, combineMember]))
    have base : cell r.cur 29 = 0 := h.gated (poly := c 29) (by simp [imaxOneL, combineMember])
    have flag : cell r.cur 27 = 0 := h.gated (poly := c 27) (by simp [imaxOneL, combineMember])
    rw [(x.shape.isSucc tag).2, child, z.shape.isZero base]
    exact .limax_one_l _ (y.not_positive_of_flag flag)
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 14, cell r.cur 14] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    exact .limax_same _
  · have message : [a, b, out] = [cell r.cur 14, cell r.cur 21, cell r.cur 31] := fields
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
    have x := h.record batch level (gate := c 13) (start := 14)
      (by simp [imaxPlain, combineMember]) h.selected
    have y := h.record batch level (gate := c 13) (start := 21)
      (by simp [imaxPlain, combineMember]) h.selected
    have z := h.record batch level (gate := c 13) (start := 31)
      (by simp [imaxPlain, combineMember]) h.selected
    have tag : cell r.cur 32 = 4 :=
      eq_of_sub (h.gated (poly := c 32 -ₑ k 4) (by simp [imaxPlain, combineMember]))
    have p : cell r.cur 33 = cell r.cur 14 :=
      eq_of_sub (h.gated (poly := c 33 -ₑ c 14) (by simp [imaxPlain, combineMember]))
    have q : cell r.cur 34 = cell r.cur 21 :=
      eq_of_sub (h.gated (poly := c 34 -ₑ c 21) (by simp [imaxPlain, combineMember]))
    have flag : cell r.cur 27 = 0 := h.gated (poly := c 27) (by simp [imaxPlain, combineMember])
    have rightCleared : cell r.cur 38 = 0 :=
      h.gated (poly := c 38) (by simp [imaxPlain, combineMember])
    have rightWitness := h.gated (poly := c 22 *ₑ c 39 -ₑ (k 1 +ₑ c 38 *ₑ k (-1)))
      (by simp [imaxPlain, combineMember])
    have leftCleared : cell r.cur 40 = 0 :=
      h.gated (poly := c 40) (by simp [imaxPlain, combineMember])
    have leftWitness := h.gated (poly := c 15 *ₑ c 41 -ₑ (k 1 +ₑ c 40 *ₑ k (-1)))
      (by simp [imaxPlain, combineMember])
    have leftSucc := h.gated (poly := (k (-2) +ₑ c 15) *ₑ c 43 -ₑ (k 1 +ₑ c 42 *ₑ k (-1)))
      (by simp [imaxPlain, combineMember])
    have succGate : cell r.cur 42 = cell r.cur 44 :=
      eq_of_sub (h.gated (poly := c 42 -ₑ c 44) (by simp [imaxPlain, combineMember]))
    have product := h.gated (poly := c 45 *ₑ c 52 -ₑ c 100) (by simp [imaxPlain, combineMember])
    simp only [total] at rightWitness leftWitness leftSucc product
    have diff : Core.distinctLevels (Levels.read traces (cell r.cur 14))
        (Levels.read traces (cell r.cur 21)) :=
      h.distinct (read := Levels.read traces) less (gate := c 13) (bit := 28) (p := 14) (q := 21)
        (swap := 53) (by simp [imaxPlain, combineMember])
        (swap_of_left (h.gated (poly := c 28 *ₑ (c 14 *ₑ k (-1) +ₑ c 21) -ₑ c 53)
          (by simp [imaxPlain, combineMember])))
        (by simp [imaxPlain, combineMember]) h.selected
    have one : Levels.read traces (cell r.cur 14) ≠ .succ .zero := by
      by_cases isSucc : cell r.cur 15 = 2
      · have on : cell r.cur 44 = 1 :=
          succGate.symm.trans (indicator_of_zero leftSucc (shift_of_eq isSucc))
        have child : Record traces (cell r.cur 16) (cell r.cur 45) (cell r.cur 46)
            (cell r.cur 47) (cell r.cur 50) :=
          LevelMax.record batch level
            (h.request (message := [c 16, c 45, c 46, c 47, c 48, c 49, c 50])
              (count := c 13 *ₑ c 44) (by simp [imaxPlain, combineMember])
              (active_of_gate h.selected on))
        have cleared : cell r.cur 51 = 0 :=
          h.gatedBy (gate := 44) (poly := c 51) (by simp [imaxPlain, combineMember]) on
        have witness := h.gatedBy (gate := 44) (poly := c 100 -ₑ (k 1 +ₑ c 51 *ₑ k (-1)))
          (by simp [imaxPlain, combineMember]) on
        simp only [total] at witness
        have kind : cell r.cur 45 ≠ 0 :=
          nonzero_of_indicator (inverse := cell r.cur 52)
            (by rw [eq_of_sub product]; exact witness) cleared
        rw [(x.shape.isSucc isSucc).2]
        intro eq
        exact child.shape.ne_zero kind (Level.succ.inj eq)
      · exact x.shape.not_succ isSucc _
    rw [(z.shape.isIMax tag).2.2, p, q]
    exact .limax_plain _ _ (y.not_positive_of_flag flag)
      (y.shape.ne_zero (nonzero_of_indicator rightWitness rightCleared))
      (x.shape.ne_zero (nonzero_of_indicator leftWitness leftCleared)) one diff

end VLean.K.LevelMax
