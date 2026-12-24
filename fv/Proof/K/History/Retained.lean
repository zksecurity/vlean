import Proof.K.AxiomSets.Expression.Rows
import Proof.K.Expressions
import Proof.CoreLocality.Slices

/-! All decoded expressions of a completed batch can be replayed at a
later observation of the same slots. The only constructor that introduces
a constant is the constant node, whose selector forces a slot request. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Stores Expressions CoreSoundness.Locality
open AxiomSets.Expression (row_of_read)
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {keep : Nat → Prop}

private theorem kept_const (batch : Expressions.Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (slots : AxiomSets.Expression.checkInventory key = true)
    (known : ∀ {i code tail}, ((7, i :: code :: tail), (1 : F)) ∈ events → keep (d.slot i))
    {id : F} {a : Array F} (atId : rowAt traces id = some a)
    (tag : (cell a 9).val = 3) : keep (d.slot (cell a 10)) := by
  have allocated : HasRow traces id a := by
    unfold rowAt at atId
    split at atId
    · rename_i h
      cases Option.some.inj atId
      exact Classical.choose_spec h
    · contradiction
  obtain ⟨arity, trace, j, fields, row, rfl⟩ := allocated
  have checked := batch.checkedRow exprs row
  have kind : cell (frameAt trace #[] j).cur 9 = 3 := Fin.ext tag
  fin_cases arity
  · have := checked.kind0
    rw [kind] at this
    contradiction
  · have := checked.kind1
    rw [kind] at this
    exact absurd this (by decide)
  · have active := checked.gate3.1 kind
    obtain ⟨_, _, _, _, _, _, sent⟩ := (row_of_read batch slots row).slot
      (gate := Swirl.Expr.cur 62) (base := 63) (by decide) active
    exact known sent
  · have := checked.kind3
    rw [kind] at this
    exact absurd this (by decide)

theorem kept_expr (batch : Expressions.Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (slots : AxiomSets.Expression.checkInventory key = true)
    (known : ∀ {i code tail}, ((7, i :: code :: tail), (1 : F)) ∈ events → keep (d.slot i))
    (id : F) : Kept keep (readExpr d traces id) := by
  induction n : id.val using Nat.strong_induction_on generalizing id with
  | ind n ih =>
    have child (i : F) : Kept keep (if i.val < id.val then readExpr d traces i else .bvar 0) := by
      split
      · rename_i lt
        exact ih i.val (n ▸ lt) i rfl
      · trivial
    rw [readExpr]
    cases atId : rowAt traces id with
    | none => trivial
    | some a =>
      simp only [construct]
      split
      all_goals first
        | trivial
        | exact child _
        | exact kept_const batch exprs slots known atId (by assumption)
        | exact ⟨child _, child _⟩
        | exact ⟨child _, child _, child _⟩

end VLean.K.History
