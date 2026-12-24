import Proof.K.Judgment.Projection.Group
import Proof.K.Judgment.Projection.Checked

/-! The two providers of `Bus::PiTail` (105), `Rule::binder_tail`, in the
grouped AIR 218. The bus carries no rank. A step requests the tail of the
body after one binder less, so unit requests are interpreted by induction
on the binder count. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Projection
open Swirl Core Expressions
open Application (Store ExprRequest)
local notation "c" => Swirl.Expr.cur
local notation "litE" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- `pi-tail-nil`: the type at column 16 is its own tail after no binder. -/
def tailNil : Variant where
  air := 218
  selector := 12
  mult := 115
  message := [c 16, litE 0, c 16]
  reqs := []

/-- `pi-tail-step`: the type at column 28 is a Pi whose body is at column
16. The count is at column 25 and the tail at column 37. -/
def tailStep : Variant where
  air := 218
  selector := 13
  mult := 116
  message := [c 28, c 25, c 37]
  reqs := [.request 3 (List.range' 28 9) (c 13), equalWhen 13 29 (litE 6),
    equalWhen 13 31 (c 16), .split (c 13) (litE (-1) +ₑ c 25) 46 47]
  sends := [⟨105, [c 16, litE (-1) +ₑ c 25, c 37], c 13, 1⟩]

def tails : List Variant := [tailNil, tailStep]

/-- The two tail variants are the only providers of the bus. -/
def checkTail (key : OracleCircuit) : Bool := checkVariants key 105 tails

#guard Generated.candidateCircuit.any checkTail

/-- Interpretation of the unit requests on bus 105: the type, the number
of leading Pi binders and what remains below them. -/
def ReadsPiTail (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {t count tail : F}, ((105, [t, count, tail]), (1 : F)) ∈ events →
    PiTail (readExpr d traces t) count.val (readExpr d traces tail)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem readsPiTail (store : Store key params pvs heights traces events d)
    (inventory : checkTail key = true) : ReadsPiTail d traces events := by
  intro t count tail sent
  induction size : count.val using Nat.strong_induction_on generalizing t count tail with
  | ind _ ih =>
    subst size
    obtain ⟨v, mem, r, selected⟩ := select store.batch (by decide) inventory sent
    have message := selected.message
    simp only [tails, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [tailNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      exact .pi_tail_nil _
    · simp only [tailStep, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      have on : cell r.cur 13 = 1 := selected.on
      have record : ExprRequest events r 28 :=
        selected.request 3 (List.range' 28 9) (c 13) (by decide) on
      have tag : cell r.cur 29 = 6 := selected.equalAt (rhs := litE 6) (by decide) on
      have inner : cell r.cur 31 = cell r.cur 16 :=
        selected.equalAt (rhs := c 16) (by decide) on
      have shape := store.pi record.fields tag
      have positive : (-1 + cell r.cur 25).val < 2 ^ 28 :=
        selected.split (c 13) (litE (-1) +ₑ c 25) 46 47 (by decide) on
      have child : ((105, [cell r.cur 16, -1 + cell r.cur 25, cell r.cur 37]), (1 : F)) ∈
          events := by
        simpa only [emit, total, List.map_cons, List.map_nil, on] using
          selected.sends ⟨105, [c 16, litE (-1) +ₑ c 25, c 37], c 13, 1⟩ (by decide)
      have pred : (cell r.cur 25).val = (-1 + cell r.cur 25).val + 1 := by
        have eq : cell r.cur 25 = 1 + (-1 + cell r.cur 25) := by grind
        have next := succ28 positive
        rw [← eq] at next
        exact next
      have previous := ih _ (by omega) child rfl
      rw [shape, inner, pred]
      exact .pi_tail_step _ _ _ _ previous

end VLean.K.Judgment.Projection
