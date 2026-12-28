import Proof.K.Nested.Apps

set_option autoImplicit false
namespace VLean.K.Nested.Apps
open Swirl

private def dropZero (key : OracleCircuit) (air : Nat) (zero : Swirl.Expr) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == air then { a with zeros := a.zeros.erase zero } else a } }

private def dropRead (key : OracleCircuit) (air : Nat) (read : Interaction) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == air then { a with interactions := a.interactions.erase read } else a } }

def checkConcrete (key : OracleCircuit) : IO Unit := do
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
  IO.println "Rejected three missing nested replacement and erasure sites"

end VLean.K.Nested.Apps
