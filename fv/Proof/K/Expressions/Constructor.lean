import Proof.K.Expressions

/-! Read an expression constructor straight from the bus payload. Only
the literal constructors require cells outside that payload. -/

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl

theorem Batch.unit_constructor {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events)
    {id tag x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, tag, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events) :
    ∃ a : Array F, readExpr d traces id = construct d (readExpr d traces) id a ∧
      cell a 9 = tag ∧ cell a 10 = x ∧ cell a 11 = y ∧ cell a 12 = z := by
  obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨ht, hx, hy, hz, _⟩ := eq
  exact ⟨_, (batch.interpret_row checked agrees found).1, ht.symm, hx.symm, hy.symm, hz.symm⟩

end VLean.K.Expressions
