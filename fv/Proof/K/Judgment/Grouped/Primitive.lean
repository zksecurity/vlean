import Proof.K.NatOp
import Proof.K.Judgment.Arithmetic.Operands
import Proof.K.Judgment.Grouped.Premises

/-! The premise `ReadsPrimitive` from the live rows of the slot store.

`NatOp.record_of_request` shows that the class of a unit NatOp record is
the position of the address of its slot row among the fifteen pinned
addresses of the setup parameters. A nonzero class therefore names the pin
that the address equals. At a published type, the pin observations give
the corresponding class in the environment. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Expressions
open Stores (ReadAt)

/-- Only slots with nonzero class on a requested NatOp record need a
published type. Shape handles the implication in the other direction. -/
def Published (d : Decoders) (env : Environment) (events : List Event) : Prop :=
  ∀ {i cls elim : F}, ((147, [i, cls, elim]), (1 : F)) ∈ events → cls ≠ 0 →
    ∃ arity t q, env.constType (d.slot i) arity t q

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {env : Environment}

theorem primitive_of_typed (batch : Batch key params pvs heights traces events)
    (inventory : NatOp.checkInventory key = true) (pins : NatOp.Pins params)
    {refs : References} (slots : d.slot = refs.slot ∘ Address.read traces)
    (arithmetic : Arithmetic.Pins params refs env)
    {slot cls elim : F} (sent : ((147, [slot, cls, elim]), (1 : F)) ∈ events) (nonzero : cls ≠ 0)
    (published : ∃ arity t q, env.constType (d.slot slot) arity t q) :
    env.natOpClass (d.slot slot) = cls.val := by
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
  have start : NatOp.pinSlots[n]? = some (NatOp.pin n) := by
    have length : n < NatOp.pinSlots.length := lt
    simp [NatOp.pin, List.getD, List.getElem?_eq_getElem length]
  have addr : d.slot slot = refs.slot (ExportCore.paramDigest params (NatOp.pin n)) := by
    rw [slots, Function.comp_apply, NatOp.read_row batch read, ← pin]
    rfl
  obtain ⟨arity, t, q, typed⟩ := published
  rw [addr] at typed ⊢
  exact arithmetic.operator start typed

theorem readsPrimitive (batch : Batch key params pvs heights traces events)
    (inventory : NatOp.checkInventory key = true) (pins : NatOp.Pins params)
    {refs : References} (slots : d.slot = refs.slot ∘ Address.read traces)
    (arithmetic : Arithmetic.Pins params refs env) (published : Published d env events) :
    ReadsPrimitive d env events := by
  intro slot cls elim sent nonzero
  exact primitive_of_typed batch inventory pins slots arithmetic sent nonzero (published sent nonzero)

end VLean.K.Judgment.Grouped
