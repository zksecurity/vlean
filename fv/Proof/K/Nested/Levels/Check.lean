import Proof.K.Nested.Levels

set_option autoImplicit false
namespace VLean.K.Nested.Levels
open Swirl

/-- Drop a single essential constraint from each nested level operation. -/
private def dropZero (key : OracleCircuit) (polynomial : Swirl.Expr) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
      if a.id == 241 then { a with zeros := a.zeros.erase polynomial } else a } }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key do
    throw <| IO.userError "K ClNeq, LConcat or NpLvNeqA inventory mismatch"
  if checkClNeq (dropZero key (LevelNorm.on 0 (.cur 132))) ||
      checkLConcat (dropZero key (nilConstraint 11 124)) ||
      checkNpLvNeqA (dropZero key (nilConstraint 7 118)) then
    throw <| IO.userError "K nested level checks accepted an incomplete layout"
  IO.println "Matched 13 nested level providers on AIR 241 and rejected three missing constraints"

end VLean.K.Nested.Levels
