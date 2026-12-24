import Proof.K.Judgment.Arithmetic.Operands
import Proof.K.Judgment.NatAdd.Chain

/-! Interpretation of the NatDigit and zero-carry NatAdd requests using the
same canonical literal decoder as the expression store. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatWords
open Swirl Expressions Core.Arithmetic Core.Primitive
open NatAdd (literalAt)

/-- A read of a natural expression determines the canonical digits of its
store row. Rows of any other kind and missing rows cannot read as a numeral. -/
theorem literalAt_eq {d : Decoders} {traces : List (Option Trace)} {id : F} {x : Literal}
    (read : readExpr d traces id = x.expr) : literalAt d traces id = x := by
  apply Arithmetic.literal_eq
  rw [readExpr] at read
  cases eq : rowAt traces id with
  | none => simp [eq, Literal.expr] at read
  | some a =>
    simp only [eq] at read
    unfold construct at read
    split at read <;> simp [Literal.expr] at read
    rw [literalAt, eq]
    simpa [Literal.expr] using read

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {base : Decoders}

/-- The Arithmetic.Reads.digit property on bus 95. -/
theorem unit_digit
    (batch : Batch key params pvs heights traces events)
    (literals : Literals.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {id pos value : F} {x : Literal}
    (sent : ((95, [id, pos, value]), (1 : F)) ∈ events)
    (read : readExpr (Literals.decoders key params events base) traces id = x.expr) :
    digit x.digits pos.val = value.val := by
  obtain ⟨trace, j, fields, _, _, _, _, found, _⟩ :=
    Literals.terminal_of_digit_request (natural := true) batch literals expressions commit sent
  rw [← literalAt_eq read, literalAt, batch.rowAt_eq found]
  exact Literals.natDigit_agrees batch literals expressions commit compress good base found sent

/-- The Arithmetic.Reads.add property on bus 96. -/
theorem unit_add
    (store : Application.Store key params pvs heights traces events
      (Literals.decoders key params events base))
    (chain : NatAdd.checkChain key = true) (literals : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {a b s n : F} {x y v : Literal}
    (sent : ((96, [a, b, s, n, 0]), (1 : F)) ∈ events)
    (readA : readExpr (Literals.decoders key params events base) traces a = x.expr)
    (readB : readExpr (Literals.decoders key params events base) traces b = y.expr)
    (readS : readExpr (Literals.decoders key params events base) traces s = v.expr) :
    NatAdd x.digits y.digits v.digits n.val false := by
  have add := (NatAdd.addition_of_request store chain literals commit compress good sent).2
  rw [literalAt_eq readA, literalAt_eq readB, literalAt_eq readS] at add
  exact add

end VLean.K.Judgment.NatWords
