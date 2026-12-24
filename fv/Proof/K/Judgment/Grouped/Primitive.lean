import Proof.K.NatOp
import Proof.K.Judgment.Grouped.Premises

/-! The premise `ReadsPrimitive` from the live rows of the slot store.

`NatOp.record_of_request` shows that the class of a unit NatOp record is
the position of the address of its slot row among the fifteen pinned
addresses of the setup parameters. A nonzero class therefore names the pin
that the address equals. What remains is the agreement `Pinned` of the
environment with the slot store. `NatOp.Agrees.primitive` is its converse. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Expressions
open Stores (ReadAt)

/-- A live row of the slot store at the pinned address of a class is the
primitive of that class in the environment. -/
def Pinned (params : Array F) (d : Decoders) (env : Environment)
    (traces : List (Option Trace)) : Prop :=
  ∀ {trace : Trace} {j n : Nat} {id : F} {fields : List F},
    ReadAt traces .slot trace j id fields → n < 15 →
      NatOp.pinDigest params n = fields.drop 15 → env.natOpClass (d.slot id) = n + 1

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {env : Environment}

theorem readsPrimitive (batch : Batch key params pvs heights traces events)
    (inventory : NatOp.checkInventory key = true) (pins : NatOp.Pins params)
    (pinned : Pinned params d env traces) : ReadsPrimitive d env events := by
  intro slot cls elim sent nonzero
  obtain ⟨trace, j, kind, tail, read, classEq, _⟩ :=
    NatOp.record_of_request batch inventory pins sent
  have value : cls.val = NatOp.classOf params ((kind :: tail).drop 15) := by
    rw [classEq, NatOp.val_ofNat_classOf]
  have positive : NatOp.classOf params ((kind :: tail).drop 15) ≠ 0 := by
    intro zero
    apply nonzero
    apply Fin.ext
    rw [value, zero]
    rfl
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero positive
  obtain ⟨lt, pin⟩ := NatOp.pin_of_classOf eq
  rw [value, eq]
  exact pinned read lt pin

end VLean.K.Judgment.Grouped
