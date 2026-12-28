import Proof.K.Literals.Bounded
import Proof.K.Judgment.Application.Stores

/-! The natural literal and its digits are read from the same Expr record
in the consumer and addition chain. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatAdd
open Swirl Expressions Core Core.Primitive Core.Arithmetic

noncomputable def literalAt (d : Decoders) (traces : List (Option Trace)) (id : F) : Literal :=
  let a := (rowAt traces id).getD #[]
  (d.readNat id (cell a 10) (Vector.ofFn fun i => cell a (102 + i.val))).val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {id count y z l f p ax : F}

theorem nat_record (store : Application.Store key params pvs heights traces events d)
    (sent : ((3, [id, 9, count, y, z, l, f, p, ax]), (1 : F)) ∈ events) :
    ∃ trace j, Stores.ReadAt traces (.expr 1) trace j id [9, count, y, z, l, f, p, ax] := by
  obtain ⟨arity, trace, j, found⟩ := store.batch.lookupExpr sent
  have tag := congrArg List.head? (fields_eq found)
  change some 9 = some (cell (frameAt trace #[] j).cur 9) at tag
  have nat := (Option.some.inj tag).symm
  have shape := store.batch.checkedRow store.expressions found
  fin_cases arity
  · have eq := shape.kind0
    rw [nat] at eq
    exact (by decide : (9 : F) ≠ 0).elim eq
  · exact ⟨trace, j, found⟩
  · have eq := shape.kind2
    rw [nat] at eq
    exact (by decide : ¬ ((9 : F) = 1 ∨ (9 : F) = 3 ∨ (9 : F) = 4 ∨
      (9 : F) = 5 ∨ (9 : F) = 6)).elim eq
  · have eq := shape.kind3
    rw [nat] at eq
    exact (by decide : ¬ ((9 : F) = 7 ∨ (9 : F) = 8)).elim eq

theorem literal_of_record (store : Application.Store key params pvs heights traces events d)
    (inventory : Literals.checkInventory key = true)
    (sent : ((3, [id, 9, count, y, z, l, f, p, ax]), (1 : F)) ∈ events) :
    readExpr d traces id = (literalAt d traces id).expr ∧
      (literalAt d traces id).digits.length = count.val ∧ count.val < 2 ^ 28 := by
  obtain ⟨trace, j, found⟩ := nat_record store sent
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨tag, size, _⟩ := eq
  rw [literalAt, store.batch.rowAt_eq found]
  exact ⟨by rw [store.batch.read_at d found]; simp [construct, ← tag],
    (d.readNat _ _ _).property.trans (congrArg Fin.val size.symm),
    size ▸ Literals.count_bound store.batch inventory store.expressions found (.inl tag.symm)⟩

theorem digit_of_record {log : J0.Log} {base : Decoders} {pos value : F}
    (store : Application.Store key params pvs heights traces events
      (Literals.decoders key params events base))
    (inventory : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (record : ((3, [id, 9, count, y, z, l, f, p, ax]), (1 : F)) ∈ events)
    (sent : ((95, [id, pos, value]), (1 : F)) ∈ events) :
    digit (literalAt (Literals.decoders key params events base) traces id).digits pos.val =
      value.val := by
  obtain ⟨trace, j, found⟩ := nat_record store record
  rw [literalAt, store.batch.rowAt_eq found]
  exact Literals.natDigit_agrees store.batch inventory store.expressions commit compress good
    base found sent

end VLean.K.Judgment.NatAdd
