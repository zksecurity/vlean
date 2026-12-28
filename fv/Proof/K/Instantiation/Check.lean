import Proof.K.Instantiation.Execution

namespace VLean.K.Instantiation
open Swirl

/-- Replace one AIR of the key. -/
def withAir (key : OracleCircuit) (air : Nat) (change : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.mapIdx fun i a => if i = air then change a else a } }

/-- Changes to one Inst table that the bus 10 inventory must reject. -/
def mutations : List (String × Nat × (Air → Air)) := [
  ("inst-skip without the closed array check", 107, fun a =>
    { a with zeros := a.zeros.erase (.mul (.cur 0) (.cur 18)) }),
  ("inst-var without its Get request", 108, fun a =>
    { a with interactions := a.interactions.filter (·.bus != 8) }),
  ("inst-var without the bound of the index by the array length", 108, fun a =>
    { a with interactions := a.interactions.filter fun i =>
        !(i.bus == 0 && i.message == [.cur 34]) }),
  ("inst-lam with its body at the same cutoff", 113, fun a =>
    { a with interactions := a.interactions.map fun i =>
        if i.message == [.cur 3, .cur 10, .add (.lit 1) (.cur 7), .cur 4] then
          { i with message := [.cur 3, .cur 10, .cur 7, .cur 4] }
        else i }),
  ("inst-app-skip-fn without the loose bound of the kept function", 115, fun a =>
    { a with interactions := a.interactions.filter fun i =>
        !(i.bus == 0 && i.message == [.cur 18]) }),
  ("inst-proj provider live off its gate", 209, fun a =>
    { a with zeros := a.zeros.erase (.mul (.sub (.lit 1) (.cur 0)) (.cur 79)) }),
  ("inst-let with a second provider", 210, fun a =>
    { a with interactions := ⟨10, [.cur 3, .cur 12, .cur 9, .cur 4], .neg (.cur 88), 0⟩ ::
        a.interactions }),
  ("inst-app request with a count that is not a bit", 112, fun a =>
    { a with interactions := a.interactions.map fun i =>
        if i.bus == 10 && i.weight == 1 then { i with count := .lit 2 } else i })]

end VLean.K.Instantiation

open VLean.K in
/-- Run with `lake env lean --run Proof/K/Instantiation/Check.lean`. -/
def main : IO Unit := do
  let some key := Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (Generated.decodeCheckedKernel Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit did not pass checked decoding")
  unless Stores.checkInventory key && Expressions.checkInventory key do
    throw (IO.userError "K Expr store inventory mismatch")
  for rule in Instantiation.rules do
    let some air := key.circuit.airs[rule.air]?
      | throw (IO.userError s!"Missing Inst AIR {rule.air}")
    unless rule.checkRow air do
      throw (IO.userError s!"Inst row inventory mismatch for AIR {rule.air}")
  unless Instantiation.checkInventory key do
    throw (IO.userError "K bus 10 inventory mismatch")
  unless Instantiation.checkInventory (Instantiation.withAir key 107 id) do
    throw (IO.userError "Bus 10 inventory rejected an unchanged key")
  for (name, index, change) in Instantiation.mutations do
    let some air := key.circuit.airs[index]?
      | throw (IO.userError s!"Missing Inst AIR {index}")
    let changed := change air
    if changed.zeros == air.zeros && changed.interactions == air.interactions then
      throw (IO.userError s!"Mutation left AIR {index} unchanged: {name}")
    if Instantiation.checkInventory (Instantiation.withAir key index change) then
      throw (IO.userError s!"Bus 10 inventory accepted a mutated AIR {index}: {name}")
  IO.println "Matched bus 10 routing and all eleven Inst layouts in candidateCircuit"
  IO.println s!"Rejected {Instantiation.mutations.length} mutated Inst tables"
