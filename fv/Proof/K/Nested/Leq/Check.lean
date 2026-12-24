import Proof.K.Nested.Leq
import Proof.K.CandidateSlots

/-! Run from `fv` with `lake env lean --run Proof/K/Nested/Leq/Check.lean`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Leq
open Swirl LevelMax Substitution

private def modifyGroup (key : OracleCircuit) (edit : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map (fun a =>
      if a.id == 241 then edit a else a) } }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkClLeq key && K.Levels.checkAir key && Nested.Levels.checkClNeq key &&
      checkSubst1 key && checkByCases key && checkComb key && checkSimp key &&
      checkLeqTop key && checkEquiv key do
    throw <| IO.userError "K ClLeq or dependency inventory mismatch"
  let dropRead (read : Interaction) := modifyGroup key (fun a =>
    { a with interactions := a.interactions.erase read })
  let dropZero (zero : Swirl.Expr) := modifyGroup key (fun a =>
    { a with zeros := a.zeros.erase zero })
  if checkClLeq (dropRead (fuelZero.provider 212)) ||
      checkClLeq (dropRead (leqRead 46 126 131 (.cur 138) diffPred)) ||
      checkClLeq (dropRead (LevelNorm.need 58 220 [prev, .cur 222, .cur 124, .cur 131, .cur 118, .cur 138])) ||
      checkClLeq (dropRead ⟨217, [.cur 126, .cur 133], selectGate 64 209, 1⟩) ||
      checkClLeq (dropRead ⟨124, [.cur 217], selectGate 64 215, 1⟩) ||
      checkClLeq (dropRead (LevelNorm.need 63 211 [.cur 131, .cur 138])) ||
      checkClLeq (dropZero (LevelNorm.eq 63 249 (.cur 237))) then
    throw <| IO.userError "K ClLeq inventory accepted a missing proof dependency"
  IO.println "Matched 25 production ClLeq providers and rejected seven missing dependencies"

end VLean.K.Nested.Leq

def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw <| IO.userError "K candidate slot decoding failed"
  VLean.K.Nested.Leq.checkConcrete key
