import Proof.K.Judgment.NatWords.DigitAdd
import Proof.K.Judgment.NatWords.Layout
import Proof.K.Judgment.NatWords.Counts

/-! The three unit read properties for natural limbs, addition, and word
counts used in Arithmetic.Reads. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatWords
open Swirl Expressions Core.Arithmetic Core.Primitive
open NatAdd (literalAt)

/-- The Arithmetic.Reads.words property on bus 101. -/
theorem unit_words {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {log : J0.Log} {base : Decoders}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (literals : Literals.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {id w : F} {x : Literal}
    (sent : ((101, [id, w]), (1 : F)) ∈ events)
    (read : readExpr (Literals.decoders key params events base) traces id = x.expr) :
    x.words = w.val := by
  obtain ⟨a, r, out, header, rfl, rfl, _, natural⟩ :=
    header_of_request batch checked literals sent
  obtain ⟨trace, j, found⟩ := header.store batch literals expressions
  rw [← literalAt_eq read, literalAt, batch.rowAt_eq found]
  let storeRow := (frameAt trace #[] j).cur
  let digest : EndToEnd.Digest := Vector.ofFn fun i => cell storeRow (102 + i.val)
  let decoded := (Literals.decoders key params events base).readNat
    (cell r.cur 1) (cell storeRow 10) digest
  change decoded.val.words = (cell r.cur 31).val
  have bounded := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have countSmall := header.countBound batch literals expressions
  have lengthEq : decoded.val.digits.length = (cell r.cur 3).val :=
    decoded.property.trans (congrArg Fin.val (Literals.store_kind_count found).2.symm)
  have last : digit decoded.val.digits (decoded.val.digits.length - 1) = (cell r.cur 18).val := by
    rcases Literals.Bounded.top_cases header bounded natural countSmall with
      ⟨empty, top⟩ | ⟨pos, posEq, top⟩
    · have nil := List.length_eq_zero_iff.mp (lengthEq.trans empty)
      rw [nil, top]
      rfl
    · rw [lengthEq, ← posEq]
      exact Literals.natDigit_agrees batch literals expressions commit compress good base found top
  have topSmall : (cell r.cur 18).val < Core.Arithmetic.base := by
    rw [← last]
    exact (decoded.val.digits[decoded.val.digits.length - 1]?.getD 0).isLt
  have bytes := Literals.Bounded.decode_byteCount decoded.val
  rw [last, lengthEq] at bytes
  unfold Literal.words literalWordCount
  rw [bytes, header_words header bounded batch.bounds natural countSmall topSmall]

end VLean.K.Judgment.NatWords
