import Proof.K.Nested.Substitution
import Proof.K.CandidateSlots

/-! Run from `fv` with `lake env lean --run Proof/K/Nested/Substitution/Check.lean`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl

private def modifyAir (key : OracleCircuit) (target : Nat) (update : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map (fun a =>
      if a.id == target then update a else a) } }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key && Levels.checkLConcat key && Arrays.checkInventory key &&
      Arrays.checkGet key && K.Levels.checkAir key && Expressions.checkInventory key do
    throw <| IO.userError "K nested substitution inventory mismatch"
  let dropZero (id : Nat) (zero : Swirl.Expr) :=
    modifyAir key id fun air => { air with zeros := air.zeros.erase zero }
  let dropRead (id : Nat) (read : Interaction) :=
    modifyAir key id fun air => { air with interactions := air.interactions.erase read }
  if checkSubst (dropRead 241 (LevelNorm.need 18 124 [.cur 139])) ||
      checkSubstArray (dropRead 241 (LevelNorm.need 20 221 [.cur 156, .cur 144, .cur 174])) ||
      checkSubst1 (dropZero 241 (LevelNorm.eq 25 120 (.cur 125))) ||
      checkExpr (dropRead 253 (LevelNorm.need 4 174 [.cur 58, .cur 76, .cur 67])) ||
      checkByCases (dropZero 241 (LevelNorm.eq 66 215 (.cur 159))) then
    throw <| IO.userError "K nested substitution inventory accepted a missing proof dependency"
  IO.println "Matched 27 substitution and by-cases providers and rejected five missing dependencies"

end VLean.K.Nested.Substitution

def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw <| IO.userError "K candidate slot decoding failed"
  VLean.K.Nested.Substitution.checkConcrete key
