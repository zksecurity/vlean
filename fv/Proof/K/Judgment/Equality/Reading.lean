import Proof.K.Judgment.Equality.Premises
import Proof.K.Expressions.Reading

/-! The shared read function of a checked batch satisfies the store facts
that the equality rules use. -/

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- Every unit Expr record carries the loose-bound range of its term. A
record with the application tag reads as the application of its two
children, and one with the sort tag as the sort of its level. -/
theorem Batch.readsTerms (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (agrees : d.Agrees traces events) :
    Judgment.Equality.ReadsTerms (d.reading traces) events := by
  refine ⟨fun h => (batch.unit_attributes checked agrees h).1, ?_, ?_⟩
  · intro i x y z l f p a sent
    obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
    have eq := fields_eq found
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨tag, hx, hy, _⟩ := eq
    change readExpr d traces i = .app (readExpr d traces x) (readExpr d traces y)
    rw [(batch.interpret_row checked agrees found).1]
    simp [construct, ← tag, ← hx, ← hy]
  · intro i x y z l f p a sent
    obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
    have eq := fields_eq found
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨tag, hx, _⟩ := eq
    rw [hx]
    exact batch.read_sort d found tag.symm

#print axioms Batch.readsTerms

end VLean.K.Expressions
