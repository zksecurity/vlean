import Proof.K.Literals.Bounded.Counts
import Proof.K.Expressions.Read

/-! Interpretation of unit NatBounded requests in checked K batches. -/

set_option autoImplicit false
namespace VLean.K.Literals.Bounded
open Swirl Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log}

open Core.Arithmetic in
/-- The authenticated decoder has the same byte and rounded word counts as
the actual natural header, whose enabled fits branch proves the Core bound. -/
theorem readNat_size {a : Air} {r : Frame} {out : List Event} {trace : Trace} {j : Nat}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (literals : Literals.checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (base : Decoders) (header : Active key params events .header a r out)
    (found : Stores.ReadAt traces (.expr 1) trace j (cell r.cur 1) (L.cols r.cur 2 8))
    (tag : cell r.cur 2 = 9) (natural : cell r.cur 14 = 1) (fits : cell r.cur 42 = 1) :
    let store := frameAt trace #[] j
    let commit : EndToEnd.Digest := Vector.ofFn fun i => cell store.cur (102 + i.val)
    let literal := ((decoders key params events base).readNat
      (cell r.cur 1) (cell store.cur 10) commit).val
    (decode literal.digits).log2 / 8 + 1 = byteCount (cell r.cur 3).val (cell r.cur 18).val ∧
      literal.words = (cell r.cur 31).val ∧ Core.natBounded (decode literal.digits) := by
  let store := frameAt trace #[] j
  let commit : EndToEnd.Digest := Vector.ofFn fun i => cell store.cur (102 + i.val)
  let read := (decoders key params events base).readNat (cell r.cur 1) (cell store.cur 10) commit
  obtain ⟨storeTag, storeCount⟩ := store_kind_count found
  have countSmall : (cell r.cur 3).val < 2 ^ 28 := by
    rw [storeCount]
    exact count_bound batch literals exprChecked found (.inl (storeTag.symm.trans tag))
  have lengthEq : read.val.digits.length = (cell r.cur 3).val := read.property.trans
    (congrArg Fin.val storeCount.symm)
  have last : digit read.val.digits (read.val.digits.length - 1) = (cell r.cur 18).val := by
    rw [lengthEq]
    rcases top_cases header checked natural countSmall with ⟨empty, top⟩ | ⟨pos, posEq, sent⟩
    · have nil : read.val.digits = [] := List.length_eq_zero_iff.mp (lengthEq.trans empty)
      rw [nil, top]
      rfl
    · rw [← posEq]
      exact natDigit_agrees batch literals exprChecked commitChecked compress good base found sent
  have topSmall : (cell r.cur 18).val < Core.Arithmetic.base := by
    rw [← last]
    exact (read.val.digits[read.val.digits.length - 1]?.getD 0).isLt
  have bytes := decode_byteCount read.val
  rw [last, lengthEq] at bytes
  obtain ⟨words, capped⟩ := header_word_count header checked batch.bounds
    natural fits countSmall topSmall
  have wordsEq : read.val.words = (cell r.cur 31).val := by
    unfold Core.Primitive.Literal.words Core.Primitive.literalWordCount
    rw [bytes, words]
  refine ⟨bytes, wordsEq, ?_⟩
  change read.val.words ≤ Core.Arithmetic.base
  rwa [wordsEq]

/-- Each unit NatBounded request reads as a bounded numeral in the
production expression interpretation. Balance recovers its Expr store row. -/
theorem unit_natBounded {id : F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (literals : Literals.checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (base : Decoders) (sent : ((102, [id]), (1 : F)) ∈ events) :
    ∃ n, readExpr (decoders key params events base) traces id = .natLit n ∧ Core.natBounded n := by
  obtain ⟨a, r, out, header, idEq, tag, natural, fits⟩ := header_of_request batch checked literals sent
  obtain ⟨trace, j, found⟩ := header.store batch literals exprChecked
  have bound := (readNat_size batch checked literals exprChecked commitChecked
    compress good base header found tag natural fits).2.2
  have storeTag := (store_kind_count found).1.symm.trans tag
  have natTag : (cell (frameAt trace #[] j).cur 9).val = 9 := congrArg Fin.val storeTag
  rw [← idEq, batch.read_at _ found]
  exact ⟨_, by simp only [construct, natTag, Core.Primitive.Literal.expr], bound⟩

end VLean.K.Literals.Bounded
