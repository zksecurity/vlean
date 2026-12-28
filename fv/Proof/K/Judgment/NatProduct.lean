import Proof.K.Judgment.NatProduct.Power
import Proof.K.Judgment.NatProduct.Mutations
import Proof.K.Judgment.NatAdd.Literal

/-! The NatProduct and NatPower unit properties of `Arithmetic.Reads`, on
buses 97 and 100 of the exported K circuit.

`product` and `power` have the statements of the fields `product` and
`power` of `Arithmetic.Reads`. They hold for every set of decoders with the
facts of `Application.Store`: a satisfied batch, the expression and array
store inventories of the key, and decoders that agree with the traces.
They have three further assumptions.

* `checkInventory key = true`: the layout of the nine providers of the
  buses 97, 100, 103 and 104 on AIR 223. `Proof.K.Check` checks it on the
  production key, with `checkMutations` as controls.
* `Literals.checkInventory key = true`: the literal inventory, which bounds
  the limb count of a NAT record below `2 ^ 28`.
* `RecordedDigit d traces events`: the NatDigit unit property at the
  identifiers that have a unit NAT record. It follows from the field
  `digit` of `Arithmetic.Reads` (`ReadsDigit.recorded`). For the production
  decoders it follows from the digit provider (`recordedDigit`), under the
  commit inventory, a transcript entry for each unit compression request,
  and a transcript without a zero output or a collision.

The NatAdd and NatWords unit properties are not used. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl Core Expressions
open Core.Arithmetic Core.Primitive
open Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- The field `product` of `Arithmetic.Reads`: the two factors and the
result of a unit NatProduct request are literals in the product
relation. -/
theorem product (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (literals : Literals.checkInventory key = true)
    (digits : RecordedDigit d traces events) :
    ∀ {a b s : F}, ((97, [a, b, s]), (1 : F)) ∈ events →
      ∃ x y v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces b = y.expr ∧
        readExpr d traces s = v.expr ∧ NatProduct x.digits y.digits v.digits := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨inner, prefixes⟩, products⟩, _⟩ := inventory
  exact fun sent => product_of_request store products prefixes inner literals digits sent

/-- The field `power` of `Arithmetic.Reads`: the base and the result of a
unit NatPower request are literals in the power relation. -/
theorem power (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (literals : Literals.checkInventory key = true)
    (digits : RecordedDigit d traces events) :
    ∀ {a lo hi s : F}, ((100, [a, lo, hi, s]), (1 : F)) ∈ events →
      ∃ x v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces s = v.expr ∧
        NatPower x.digits lo.val hi.val v.digits := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨inner, prefixes⟩, products⟩, powers⟩ := inventory
  exact fun sent => power_of_request store powers products prefixes inner literals digits sent

/- The two statements are the fields of `Arithmetic.Reads`, and its field
`digit` is the NatDigit property that they assume. -/
example {env : Environment} (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (literals : Literals.checkInventory key = true)
    (rest : Arithmetic.Reads params d env traces events) :
    Arithmetic.Reads params d env traces events :=
  have digits : ReadsDigit d traces events := @Arithmetic.Helpers.digit _ _ _ rest.toHelpers
  { rest with
    product := product store inventory literals digits.recorded
    power := power store inventory literals digits.recorded }

/-- The NatDigit property at recorded identifiers for the production
decoders: the digit provider names the limb of the literal that
`Literals.decoders` reads from the NAT record. -/
theorem recordedDigit {log : J0.Log} {base : Decoders}
    (store : Store key params pvs heights traces events (Literals.decoders key params events base))
    (literals : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log) :
    RecordedDigit (Literals.decoders key params events base) traces events := by
  intro id count y z l f p ax pos value x record sent read
  have recorded := NatAdd.literal_of_record store literals record
  obtain rfl := Arithmetic.literal_eq (read.symm.trans recorded.1)
  exact NatAdd.digit_of_record store literals commit compress good record sent

/-- `product` for the production decoders, with the NatDigit property from
the digit provider. -/
theorem product_of_decoders {log : J0.Log} {base : Decoders}
    (store : Store key params pvs heights traces events (Literals.decoders key params events base))
    (inventory : checkInventory key = true) (literals : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log) :
    ∀ {a b s : F}, ((97, [a, b, s]), (1 : F)) ∈ events →
      ∃ x y v : Literal, readExpr (Literals.decoders key params events base) traces a = x.expr ∧
        readExpr (Literals.decoders key params events base) traces b = y.expr ∧
        readExpr (Literals.decoders key params events base) traces s = v.expr ∧
        NatProduct x.digits y.digits v.digits :=
  product store inventory literals (recordedDigit store literals commit compress good)

/-- `power` for the production decoders, with the NatDigit property from
the digit provider. -/
theorem power_of_decoders {log : J0.Log} {base : Decoders}
    (store : Store key params pvs heights traces events (Literals.decoders key params events base))
    (inventory : checkInventory key = true) (literals : Literals.checkInventory key = true)
    (commit : ClosedExpr.checkCommitInventory key = true)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log) :
    ∀ {a lo hi s : F}, ((100, [a, lo, hi, s]), (1 : F)) ∈ events →
      ∃ x v : Literal, readExpr (Literals.decoders key params events base) traces a = x.expr ∧
        readExpr (Literals.decoders key params events base) traces s = v.expr ∧
        NatPower x.digits lo.val hi.val v.digits :=
  power store inventory literals (recordedDigit store literals commit compress good)

end VLean.K.Judgment.NatProduct
