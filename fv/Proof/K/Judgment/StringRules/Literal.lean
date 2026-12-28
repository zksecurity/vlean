import Proof.K.Judgment.StringRules.Routing
import Proof.K.Judgment.NatAdd.Literal

/-! The string literal of an Expr record, and the agreement of the scalar
and limb requests of `string-list-cons` with the literals that the batch
decodes. The production decoders read both literals from the local literal
store, whose digit providers supply the requested values. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions

/-- The string that the batch reads at a literal record. -/
noncomputable def stringAt (d : Decoders) (traces : List (Option Trace)) (id : F) : String :=
  let a := (rowAt traces id).getD #[]
  (d.readString id (cell a 10) (Vector.ofFn fun i => cell a (102 + i.val))).val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {id count y z l f p ax : F}

/-- A valid Unicode scalar is the code of its character. -/
theorem char_toNat {n : Nat} (lt : n < 0x110000) (valid : n < 0xd800 ∨ 0xe000 ≤ n) :
    (Char.ofNat n).toNat = n := by
  have ok : n.isValidChar := by
    unfold Nat.isValidChar
    omega
  unfold Char.ofNat
  rw [dite_eq_left ok]
  simp [Char.ofNatAux, Char.toNat]

theorem string_record (store : Application.Store key params pvs heights traces events d)
    (sent : ((3, [id, 10, count, y, z, l, f, p, ax]), (1 : F)) ∈ events) :
    ∃ trace j, Stores.ReadAt traces (.expr 1) trace j id [10, count, y, z, l, f, p, ax] := by
  obtain ⟨arity, trace, j, found⟩ := store.batch.lookupExpr sent
  have tag := congrArg List.head? (fields_eq found)
  change some 10 = some (cell (frameAt trace #[] j).cur 9) at tag
  have str := (Option.some.inj tag).symm
  have shape := store.batch.checkedRow store.expressions found
  fin_cases arity
  · have eq := shape.kind0
    rw [str] at eq
    exact (by decide : (10 : F) ≠ 0).elim eq
  · exact ⟨trace, j, found⟩
  · have eq := shape.kind2
    rw [str] at eq
    exact (by decide : ¬ ((10 : F) = 1 ∨ (10 : F) = 3 ∨ (10 : F) = 4 ∨
      (10 : F) = 5 ∨ (10 : F) = 6)).elim eq
  · have eq := shape.kind3
    rw [str] at eq
    exact (by decide : ¬ ((10 : F) = 7 ∨ (10 : F) = 8)).elim eq

/-- A record with the string tag reads as its literal, whose scalar count
is the first stored field. -/
theorem string_of_record (store : Application.Store key params pvs heights traces events d)
    (sent : ((3, [id, 10, count, y, z, l, f, p, ax]), (1 : F)) ∈ events) :
    readExpr d traces id = .strLit (stringAt d traces id) ∧
      (stringAt d traces id).toList.length = count.val := by
  obtain ⟨trace, j, found⟩ := string_record store sent
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨tag, size, _⟩ := eq
  rw [stringAt, store.batch.rowAt_eq found]
  exact ⟨by rw [store.batch.read_at d found]; simp [construct, ← tag],
    (d.readString _ _ _).property.trans (congrArg Fin.val size.symm)⟩

/-- A record with the natural tag reads as its literal, whose limb count is
the first stored field. -/
theorem nat_of_record (store : Application.Store key params pvs heights traces events d)
    (sent : ((3, [id, 9, count, y, z, l, f, p, ax]), (1 : F)) ∈ events) :
    readExpr d traces id = (NatAdd.literalAt d traces id).expr ∧
      (NatAdd.literalAt d traces id).digits.length = count.val := by
  obtain ⟨trace, j, found⟩ := NatAdd.nat_record store sent
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨tag, size, _⟩ := eq
  rw [NatAdd.literalAt, store.batch.rowAt_eq found]
  exact ⟨by rw [store.batch.read_at d found]; simp [construct, ← tag],
    (d.readNat _ _ _).property.trans (congrArg Fin.val size.symm)⟩

/-- A literal without limbs is zero, and a literal with one limb is that limb. -/
theorem literal_value {x : Primitive.Literal} {n : Nat}
    (h : (x.digits.length = 0 ∧ n = 0) ∨
      (x.digits.length = 1 ∧ Arithmetic.digit x.digits 0 = n)) : x.expr = .natLit n := by
  unfold Primitive.Literal.expr
  rcases h with ⟨empty, rfl⟩ | ⟨one, limb⟩
  · rw [List.length_eq_zero_iff.mp empty]
    rfl
  · obtain ⟨a, eq⟩ := List.length_eq_one_iff.mp one
    rw [eq] at limb ⊢
    simp only [Arithmetic.digit, List.getElem?_cons_zero, Option.getD_some] at limb
    simp [Arithmetic.decode, limb]

/-- The scalar and limb requests agree with the literals that the batch
decodes. A requested scalar is a valid Unicode scalar. -/
structure ReadsLiterals (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop where
  scalar : ∀ {id count y z l f p ax pos value : F},
    ((3, [id, 10, count, y, z, l, f, p, ax]), (1 : F)) ∈ events →
    ((115, [id, pos, value]), (1 : F)) ∈ events →
    (stringAt d traces id).toList[pos.val]? = some (Char.ofNat value.val) ∧
      (Char.ofNat value.val).toNat = value.val
  limb : ∀ {id count y z l f p ax pos value : F},
    ((3, [id, 9, count, y, z, l, f, p, ax]), (1 : F)) ∈ events →
    ((95, [id, pos, value]), (1 : F)) ∈ events →
    Arithmetic.digit (NatAdd.literalAt d traces id).digits pos.val = value.val

/-- The decoders of the local literal store satisfy the literal reads. -/
theorem readsLiterals {log : J0.Log} {base : Decoders}
    (store : Application.Store key params pvs heights traces events
      (Literals.decoders key params events base))
    (inventory : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log) :
    ReadsLiterals (Literals.decoders key params events base) traces events := by
  constructor
  · intro id count y z l f p ax pos value record sent
    obtain ⟨trace, j, found⟩ := string_record store record
    constructor
    · rw [stringAt, store.batch.rowAt_eq found]
      exact Literals.stringScalar_agrees store.batch inventory store.expressions commit compress
        good base found sent
    · obtain ⟨_, _, _, _, _, _, xs, _, _, _, _, _, _, terminal, digit⟩ :=
        Literals.terminal_of_digit_request (natural := false) store.batch inventory
          store.expressions commit sent
      obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp digit
      have valid := (terminal.digit _ within).2 rfl
      rw [eq] at valid
      exact char_toNat valid.1 valid.2
  · intro id count y z l f p ax pos value record sent
    exact NatAdd.digit_of_record store inventory commit compress good record sent

end VLean.K.Judgment.StringRules
