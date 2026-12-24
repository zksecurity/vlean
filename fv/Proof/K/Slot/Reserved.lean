import Proof.K.Slot.Reserved.Rows
import Proof.K.Expressions.Rows

/-! A live slot with the full name digest of a reserved pin carries its
eight-limb address and is public. Unit slot lookups carry that same record
by the checked store inventory and bus balance. The setup invocation
supplies the selector's sign pairs and first-limb distinctness. -/

set_option autoImplicit false
namespace VLean.K.Slot.Reserved

open Swirl
open EndToEnd (Block forward)
open Stores (Store ReadAt)
open Expressions (Batch)

/-- The routed theorem uses the store inventory too. Check that the decoded
key loses its certified route if register 43 is removed or an unchecked
unit-weight interaction is added on bus 7. -/
private def checkBusMutations (key : OracleCircuit) : Bool :=
  let edit (index : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with airs := key.circuit.airs.modify index f } }
  let store := Store.slot
  let missing := edit store.air fun a =>
    { a with interactions := a.interactions.take store.register ++ a.interactions.drop (store.register + 1) }
  let unchecked := edit store.air fun a =>
    { a with interactions := a.interactions ++
        [{ store.provider with weight := 1, count := .cur (gate 8) }] }
  !Stores.checkInventory missing && !Stores.checkInventory unchecked

#guard (Generated.decodeCheckedKernel Generated.candidateSlots).any (fun key =>
  Stores.checkInventory key && checkInventory key && checkMutations key && checkBusMutations key)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

private theorem valid_of_read {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (read : ReadAt traces .slot trace j id fields) :
    ∃ pv, Valid params (frameAt trace pv j) := by
  cases airAt : key.circuit.airs[11]? with
  | none => simp [checkInventory, airAt] at checked
  | some a =>
    have traceAt : traces[11]? = some (some trace) := read.traceAt
    have entry : (key.circuit.airs.zip traces)[11]? = some (a, some trace) := by
      exact List.getElem?_zip_eq_some.mpr ⟨airAt, traceAt⟩
    obtain ⟨_, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ batch.evaluation
    obtain ⟨_, _, pv, _, _, _, _, _, facts⟩ := tables 11 a _ entry
    obtain ⟨rowOut, _, rows⟩ := facts.rows
    exact ⟨pv, read.live, fun e he =>
      (row_total (rows j read.inBounds)).1 e (zeros_of_inventory checked airAt e he)⟩

attribute [local irreducible] setupParams SetupData.literals SetupData.steps SetupData.roots

/-- In a checked K batch with parameters from a successful setup run, each
live slot whose eight-limb name equals a reserved name pin has the
corresponding eight-limb address and its private flag is clear. -/
theorem address_and_public_of_read_of_setup {p : Equiv.Perm Block} {start finish : Finset Block}
    (setup : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {trace : Trace} {j i : Nat} {id : F} {fields : List F}
    (read : ReadAt traces .slot trace j id fields) (hi : i < pinCount)
    (named : (fields.drop 7).take 8 = namePin params i) :
    fields.drop 15 = addressPin params i ∧ cell (frameAt trace #[] j).cur 38 = 0 := by
  obtain ⟨pv, valid⟩ := valid_of_read batch checked read
  have nameEq : L.cols (frameAt trace pv j).cur 14 8 = namePin params i := by
    rw [read.fieldsEq] at named
    exact named
  have bound := valid.address_and_public (pins_of_mem_support setup) hi nameEq
  rw [read.fieldsEq]
  exact bound

/-- The address part of every unit bus 7 request with a reserved name equals
the address pinned by setup. The first message word is the slot id. -/
theorem address_of_request_of_setup {p : Equiv.Perm Block} {start finish : Finset Block}
    (setup : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {message : List F} {i : Nat} (hi : i < pinCount)
    (sent : ((7, message), (1 : F)) ∈ events)
    (named : (message.drop 8).take 8 = namePin params i) :
    message.drop 16 = addressPin params i := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨store, trace, j, id, fields, onBus, rfl, read⟩ :=
    Stores.lookupMessage_of_evaluate batch.decoded batch.stores batch.evaluation
      balanced boundaryBus (by decide : 7 ∈ Stores.storeBuses) sent
  cases store with
  | level | expr _ | exprArray | levelArray => simp [Store.bus] at onBus
  | slot => exact (address_and_public_of_read_of_setup setup batch checked read hi named).1

end VLean.K.Slot.Reserved
