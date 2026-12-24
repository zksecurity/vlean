import Proof.K.Judgment.Projection.Group
import Proof.K.Judgment.Projection.Stores

/-! The two providers of `Bus::Concat` (60), `Rule::construction("concat",
_)`, in the grouped AIR 226. The bus carries no rank. A step requests the
concatenation with the prefix of the second array, so unit requests are
interpreted by induction on the length of the second array. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Expressions
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit

/-- `concat-nil`: the second array, at column 12, is empty and the result
is the first array, at column 5. -/
def concatNil : Variant where
  air := 226
  selector := 0
  mult := 100
  message := [c 5, c 12, c 5]
  reqs := [.request 5 (List.range' 12 7) (c 0), equalWhen 0 13 (litE 0)]

/-- `concat-snoc`: the second array, at column 12, and the result, at
column 19, end in the same entry, at column 40. Their prefixes are at
columns 26 and 33. -/
def concatSnoc : Variant where
  air := 226
  selector := 1
  mult := 101
  message := [c 5, c 12, c 19]
  reqs := [.request 5 (List.range' 12 7) (c 1), .request 5 (List.range' 19 7) (c 1),
    equalWhen 1 13 (litE 1), equalWhen 1 14 (c 26), equalWhen 1 15 (c 40),
    equalWhen 1 20 (litE 1), equalWhen 1 21 (c 33), equalWhen 1 22 (c 40),
    .request 60 [5, 26, 33] (c 1)]

def concats : List Variant := [concatNil, concatSnoc]

/-- The two concatenation variants are the only providers of the bus. -/
def checkConcat (key : OracleCircuit) : Bool := checkVariants key 60 concats

#guard Generated.candidateCircuit.any checkConcat

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem readsConcat (store : Store key params pvs heights traces events d)
    (inventory : checkConcat key = true) : ReadsConcat d traces events := by
  intro a b out sent
  induction size : (Arrays.readArray d traces b).length using Nat.strong_induction_on
    generalizing a b out with
  | ind _ ih =>
    subst size
    obtain ⟨v, mem, r, selected⟩ := select store.batch (by decide) inventory sent
    have message := selected.message
    simp only [concats, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [concatNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have on : cell r.cur 0 = 1 := selected.on
      have second : ((5, [cell r.cur 12, cell r.cur 13, cell r.cur 14, cell r.cur 15,
          cell r.cur 16, cell r.cur 17, cell r.cur 18]), (1 : F)) ∈ events :=
        selected.request 5 (List.range' 12 7) (c 0) (by decide) on
      have off : cell r.cur 13 = 0 := selected.equalAt (rhs := litE 0) (by decide) on
      rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
        second).2.2.2 with ⟨_, empty⟩ | ⟨snoc, _⟩
      · rw [empty, List.append_nil]
      · exact False.elim ((by decide : (0 : F) ≠ 1) (off.symm.trans snoc))
    · simp only [concatSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have on : cell r.cur 1 = 1 := selected.on
      have second : ((5, [cell r.cur 12, cell r.cur 13, cell r.cur 14, cell r.cur 15,
          cell r.cur 16, cell r.cur 17, cell r.cur 18]), (1 : F)) ∈ events :=
        selected.request 5 (List.range' 12 7) (c 1) (by decide) on
      have result : ((5, [cell r.cur 19, cell r.cur 20, cell r.cur 21, cell r.cur 22,
          cell r.cur 23, cell r.cur 24, cell r.cur 25]), (1 : F)) ∈ events :=
        selected.request 5 (List.range' 19 7) (c 1) (by decide) on
      have secondTag : cell r.cur 13 = 1 := selected.equalAt (rhs := litE 1) (by decide) on
      have secondPrior : cell r.cur 14 = cell r.cur 26 :=
        selected.equalAt (rhs := c 26) (by decide) on
      have secondEntry : cell r.cur 15 = cell r.cur 40 :=
        selected.equalAt (rhs := c 40) (by decide) on
      have resultTag : cell r.cur 20 = 1 := selected.equalAt (rhs := litE 1) (by decide) on
      have resultPrior : cell r.cur 21 = cell r.cur 33 :=
        selected.equalAt (rhs := c 33) (by decide) on
      have resultEntry : cell r.cur 22 = cell r.cur 40 :=
        selected.equalAt (rhs := c 40) (by decide) on
      have child : ((60, [cell r.cur 5, cell r.cur 26, cell r.cur 33]), (1 : F)) ∈ events :=
        selected.request 60 [5, 26, 33] (c 1) (by decide) on
      rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
        second).2.2.2 with ⟨nil, _⟩ | ⟨_, _, secondStep⟩
      · exact False.elim ((by decide : (1 : F) ≠ 0) (secondTag.symm.trans nil))
      rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
        result).2.2.2 with ⟨nil, _⟩ | ⟨_, _, resultStep⟩
      · exact False.elim ((by decide : (1 : F) ≠ 0) (resultTag.symm.trans nil))
      rw [secondPrior, secondEntry] at secondStep
      rw [resultPrior, resultEntry] at resultStep
      have previous := ih _
        (by rw [secondStep, List.length_append, List.length_singleton]; omega) child rfl
      rw [resultStep, previous, secondStep, List.append_assoc]

end VLean.K.Judgment.Projection
