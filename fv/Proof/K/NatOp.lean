import Proof.K.NatOp.Routing
import Proof.K.NatOp.Setup
import Proof.K.Shape
import Proof.K.Address

/-!
# The NatOp records of the production K circuit

The Shape rule reads the class and the eliminator flag of a constant head
on bus 147. This file derives the premise `Shape.ReadsNatOp` of that rule
for the unit requests that a checked batch actually issues.

| step | theorem | source |
| --- | --- | --- |
| the provider is register 33 of a live row of AIR 11 | `served_of_request` | bus balance and `checkInventory` |
| the class column is the class of the address | `Valid.cls` | 15 first-limb tests, 8 limb comparisons |
| the flag column is the flag of the kind | `Valid.flag` | 3 kind tests |
| the request carries the record of a live slot row | `record_of_request` | the three steps above |
| the premise of the Shape rule | `readsNatOp` | `record_of_request` and `Agrees` |
| the same for the parameters of a setup run | `readsNatOp_of_setup` | `pins_of_mem_support` and `AddressAgrees` |

The class of an address is its position among the fifteen pinned
addresses of the setup parameters, and the flag of a kind is 1 for the
kinds 6, 9 and 10. Nothing is assumed about bus 147, about the class
column or about the flag column. Two premises remain.

| premise | content | status |
| --- | --- | --- |
| `Pins` | the slot after a limb of a pin holds its negation, and the first limbs of the pins are distinct | derived from the setup in `Proof.K.NatOp.Setup` |
| `Agrees` | a primitive of the environment is stored at the pin of its class, and an eliminator of the environment is stored with kind 6, 9 or 10 | open |

`Agrees` refers to the live rows of the slot store, to the address of a
row and to its kind. `AddressAgrees` states the same agreement through the
declaration numbering of the addresses, for decoders that number a slot by
its address. With a logged replay of the setup, `AddressAgrees.of_replay`
replaces the pinned address of a class by the digest of its setup node. -/

set_option autoImplicit false
namespace VLean.K.NatOp

open Swirl Core
open Stores (Store ReadAt)
open Expressions (Batch Decoders)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {env : Environment}

/-- The record of a unit request on the NatOp bus. The identifier is the
index of a live row of the slot store. The class is the class of the
address of that row, which is its last eight fields, and the flag is the
eliminator flag of its kind, which is its first field. -/
theorem record_of_request (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (pins : Pins params) {slot cls elim : F}
    (sent : ((147, [slot, cls, elim]), (1 : F)) ∈ events) :
    ∃ (trace : Trace) (j : Nat) (kind : F) (tail : List F),
      ReadAt traces .slot trace j slot (kind :: tail) ∧
      cls = ofNat (classOf params ((kind :: tail).drop 15)) ∧ elim = flagOf kind := by
  obtain ⟨a, trace, pv, j, served⟩ := served_of_request batch inventory sent
  have valid := served.valid inventory
  have message := served.payload
  simp only [List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  exact ⟨trace, j, cell (frameAt trace pv j).cur 7, L.cols (frameAt trace pv j).cur 8 22,
    served.read, valid.cls pins, valid.flag⟩

/-- Agreement of the environment with the live rows of the slot store, at
the slot that the decoders assign to the index of a row. -/
structure Agrees (params : Array F) (d : Decoders) (env : Environment)
    (traces : List (Option Trace)) : Prop where
  /-- A primitive of the environment is stored at the pinned address of
  its class. -/
  primitive : ∀ {trace : Trace} {j n : Nat} {id : F} {fields : List F},
    ReadAt traces .slot trace j id fields → env.natOpClass (d.slot id) = n + 1 →
      n < 15 ∧ pinDigest params n = fields.drop 15
  /-- An eliminator of the environment is stored with the kind of a
  recursor (6), of `Quot.lift` (9) or of `Quot.ind` (10). -/
  eliminator : ∀ {trace : Trace} {j : Nat} {id kind : F} {tail : List F},
    ReadAt traces .slot trace j id (kind :: tail) → env.eliminator (d.slot id) = true →
      kind = 6 ∨ kind = 9 ∨ kind = 10

/-- The NatOp premise of the Shape rule: on every unit request of a
checked batch, a primitive of the environment has its class in the record,
and an eliminator of the environment has a nonzero flag. -/
theorem readsNatOp (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (pins : Pins params)
    (agrees : Agrees params d env traces) : Shape.ReadsNatOp d env events where
  natOpClass := by
    intro slot cls elim sent primitive
    obtain ⟨trace, j, kind, tail, read, classEq, _⟩ :=
      record_of_request batch inventory pins sent
    obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero primitive
    obtain ⟨lt, pinned⟩ := agrees.primitive read eq
    rw [classEq, val_ofNat_classOf, classOf_pin pins lt pinned, eq]
  eliminator := by
    intro slot cls elim sent on
    obtain ⟨trace, j, kind, tail, read, _, flagEq⟩ :=
      record_of_request batch inventory pins sent
    rw [flagEq]
    exact flagOf_ne_zero.mpr (agrees.eliminator read on)

/-- The address that `Address.read` returns at the index of a live row of
the slot store is the address of that row. -/
theorem read_row (batch : Batch key params pvs heights traces events) {trace : Trace}
    {j : Nat} {id : F} {fields : List F} (row : ReadAt traces .slot trace j id fields) :
    Address.read traces id = fields.drop 15 := by
  have existsRow : ∃ payload, ∃ t i, ReadAt traces .slot t i id payload :=
    ⟨fields, trace, j, row⟩
  rw [Address.read, dite_eq_left existsRow]
  obtain ⟨_, _, choice⟩ := Classical.choose_spec existsRow
  exact congrArg (List.drop 15)
    (choice.unique batch.stores batch.evaluation batch.bounds rfl row).2.2.2

/-- Agreement of the environment with the live rows of the slot store in
a numbering of the declarations by their addresses. -/
structure AddressAgrees (params : Array F) (slot : J0.Digest → Nat) (env : Environment)
    (traces : List (Option Trace)) : Prop where
  /-- A primitive of the environment is the declaration at the pinned
  address of its class. -/
  primitive : ∀ {trace : Trace} {j n : Nat} {id : F} {fields : List F},
    ReadAt traces .slot trace j id fields → env.natOpClass (slot (fields.drop 15)) = n + 1 →
      n < 15 ∧ pinDigest params n = fields.drop 15
  /-- An eliminator of the environment is stored with the kind of a
  recursor (6), of `Quot.lift` (9) or of `Quot.ind` (10). -/
  eliminator : ∀ {trace : Trace} {j : Nat} {id kind : F} {tail : List F},
    ReadAt traces .slot trace j id (kind :: tail) →
      env.eliminator (slot ((kind :: tail).drop 15)) = true → kind = 6 ∨ kind = 9 ∨ kind = 10

/-- Decoders that number a slot by the address of its record transfer the
agreement on addresses to the indices of the rows. -/
theorem AddressAgrees.agrees {slot : J0.Digest → Nat}
    (batch : Batch key params pvs heights traces events)
    (slots : ∀ id, d.slot id = slot (Address.read traces id))
    (agrees : AddressAgrees params slot env traces) : Agrees params d env traces where
  primitive row primitive := agrees.primitive row (by rw [← read_row batch row, ← slots]; exact primitive)
  eliminator row on := agrees.eliminator row (by rw [← read_row batch row, ← slots]; exact on)

/-- The NatOp premise of the Shape rule for decoders that number a slot by
the address of its record. -/
theorem readsNatOp_of_addresses {slot : J0.Digest → Nat}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (pins : Pins params)
    (slots : ∀ id, d.slot id = slot (Address.read traces id))
    (agrees : AddressAgrees params slot env traces) : Shape.ReadsNatOp d env events :=
  readsNatOp batch inventory pins (agrees.agrees batch slots)

/-- With a logged replay of the setup, the pinned address of a class is
the digest of its setup node. The agreement on primitives can then refer
to the arena of the replay instead of the parameters. -/
theorem AddressAgrees.of_replay {arena : Nat → Vector F 8} {log : J0.Log}
    {slot : J0.Digest → Nat} (replay : ExportCore.SetupReplay arena params log)
    (primitive : ∀ {trace : Trace} {j n : Nat} {id : F} {fields : List F},
      ReadAt traces .slot trace j id fields → env.natOpClass (slot (fields.drop 15)) = n + 1 →
        n < 15 ∧ (arena (node n)).toList = fields.drop 15)
    (eliminator : ∀ {trace : Trace} {j : Nat} {id kind : F} {tail : List F},
      ReadAt traces .slot trace j id (kind :: tail) →
        env.eliminator (slot ((kind :: tail).drop 15)) = true → kind = 6 ∨ kind = 9 ∨ kind = 10) :
    AddressAgrees params slot env traces where
  primitive row eq := by
    obtain ⟨lt, same⟩ := primitive row eq
    exact ⟨lt, (pinDigest_of_replay replay lt).trans same⟩
  eliminator := eliminator

-- Keep the generated data folded in the statement about the setup run.
attribute [local irreducible] SetupData.steps SetupData.literals SetupData.roots replaySetup
  setupParams

/-- The NatOp premise of the Shape rule for the parameters of a successful
setup run. The run supplies the facts about the pins, and the agreement of
the environment with the slot store remains. -/
theorem readsNatOp_of_setup {p : Equiv.Perm EndToEnd.Block}
    {start finish : Finset EndToEnd.Block} {slot : J0.Digest → Nat}
    (setup : (some params, finish) ∈
      support ((simulateQ (EndToEnd.forward p) setupParams).run start))
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true)
    (slots : ∀ id, d.slot id = slot (Address.read traces id))
    (agrees : AddressAgrees params slot env traces) : Shape.ReadsNatOp d env events :=
  readsNatOp_of_addresses batch inventory (pins_of_mem_support setup) slots agrees

end VLean.K.NatOp
