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
  unless checkInventory key && Levels.checkInventory key && Arrays.checkInventory key &&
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
      checkByCases (dropZero 241 (LevelNorm.eq 66 215 (.cur 159))) ||
      checkComb (dropRead 241 (LevelNorm.need 29 210 [.cur 120, .cur 127, .cur 134])) ||
      checkSimp (dropRead 241 (simpIMaxChild 39)) ||
      checkLeqTop (dropRead 241 (LevelNorm.need 67 212 [.lit 10000, .cur 125, .cur 142, .lit 1048576, .cur 139])) ||
      checkEquiv (dropRead 241 (LevelNorm.need 70 217 [.cur 125, .cur 142])) ||
      checkEquivList (dropRead 241 (LevelNorm.need 74 9 [.cur 138, .cur 132, .cur 118])) ||
      checkNever (dropZero 241 (LevelNorm.eq 76 118 (.cur 127))) ||
      checkLvlEq (dropRead 241 (LevelNorm.need 83 219 [.cur 122, .cur 131])) then
    throw <| IO.userError "K nested substitution inventory accepted a missing proof dependency"
  IO.println "Matched 58 nested substitution and level providers and rejected 12 missing dependencies"

end VLean.K.Nested.Substitution

def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw <| IO.userError "K candidate slot decoding failed"
  VLean.K.Nested.Substitution.checkConcrete key
