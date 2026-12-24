import Proof.K.Nested.Apps

open VLean.K VLean.K.Nested.Apps VLean.Swirl

private def dropZero (key : OracleCircuit) (air : Nat) (zero : Expr) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == air then { a with zeros := a.zeros.erase zero } else a } }

private def dropRead (key : OracleCircuit) (air : Nat) (read : Interaction) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == air then { a with interactions := a.interactions.erase read } else a } }

/-- Run with Lean's `--run` on the compiled proof library. -/
def main : IO Unit := do
  let some key := Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (Generated.decodeCheckedKernel Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit did not pass checked decoding")
  unless Stores.checkInventory key && Expressions.checkInventory key &&
      Levels.checkAir key && Arrays.checkInventory key && Arrays.checkGet key do
    throw (IO.userError "K store or Get inventory mismatch")
  unless checkRep key do
    throw (IO.userError "K NpRepF layout mismatch")
  unless checkErase key do
    throw (IO.userError "K NpErase layout mismatch")
  if checkRep (dropZero key 239 (LevelNorm.on 1 (.cur 115))) then
    throw (IO.userError "K NpRepF check accepted a missing sentinel constraint")
  if checkRep (dropRead key 253 (LevelNorm.need 11 176 [.cur 65, .cur 49, .cur 74])) then
    throw (IO.userError "K NpRepF check accepted a missing pi child request")
  if checkErase (dropZero key 239 (LevelNorm.on 12 (.cur 96))) then
    throw (IO.userError "K NpErase check accepted a missing zero level constraint")
  IO.println "Matched 12 NpRepF and 10 NpErase providers in candidateCircuit"
  IO.println "Checked the store and Get inventories and rejected three missing sites"

#print axioms npRepF_of_request
#print axioms npErase_of_request
#print axioms npRepF_conLeche_of_request
#print axioms npErase_conLeche_of_request
