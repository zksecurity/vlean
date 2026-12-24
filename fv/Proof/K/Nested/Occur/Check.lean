import Proof.K.Nested.Occur.IndMember
import Proof.K.Nested.Occur.NeqInventory
import Proof.K.Nested.Levels
import Proof.K.Expressions.Closure

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl
open LevelNorm (Member need)

private def changeAir (key : OracleCircuit) (air : Nat) (edit : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a =>
      if i = air then (edit a) else a } }

private def rejectMutation (key : OracleCircuit) (check : OracleCircuit → Bool)
    (label : String) (edit : Air → Air) (air : Nat := 240) : IO Unit := do
  let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := edit a
  if altered.zeros == a.zeros && altered.interactions == a.interactions then
    throw (IO.userError s!"Mutation left occur AIR unchanged ({label})")
  if check (changeAir key air edit) then
    throw (IO.userError s!"Occur inventory accepted mutation ({label})")

private def checkLayouts (key : OracleCircuit) (members : List Member) : IO Unit := do
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Occur layout mismatch at AIR {m.air}, selector {m.selector}")

def checkConcrete (key : OracleCircuit) : IO Unit := do
  checkLayouts key indMemberMembers
  unless checkIndMember key do throw (IO.userError "IndMember routing mismatch")
  checkLayouts key (boccMembers ++ occMembers ++ occAnyMembers ++ mentMembers ++
    piDomMentMembers ++ piDomsOccMembers ++ depthMembers ++ wscMembers ++ wscArrayMembers ++
    lbbMembers ++ noFvMembers ++ scopeArrayMembers ++ lpMembers ++ lvMembers ++ lvArrayMembers ++ neqMembers)
  unless checkBOcc key do throw (IO.userError "NpBOcc routing mismatch")
  unless checkOcc key && checkOccAny key && checkMent key && checkPiDomMent key && checkPiDomsOcc key do
    throw (IO.userError "Occurrence and mention routing mismatch")
  unless checkDepth key && checkWsc key && checkWscA key &&
      checkLBB key && checkNoFv key && checkScopeA key do
    throw (IO.userError "Depth or scope routing mismatch")
  rejectMutation key checkDepth "missing let-body depth request" fun a =>
    { a with interactions := a.interactions.erase (depthChild 39 119 133) }
  rejectMutation key checkWsc "missing free-variable annotation check" fun a =>
    { a with interactions := a.interactions.erase (need 42 188 [.cur 121, .cur 120]) }
  rejectMutation key checkWscA "missing array entry check" fun a =>
    { a with interactions := a.interactions.erase (need 53 188 [.cur 118, .cur 115]) }
  rejectMutation key checkLBB "missing bound shortcut range" fun a =>
    { a with interactions := a.interactions.erase (need 114 0 [.cur 127]) }
  rejectMutation key checkScopeA "missing free-variable bound on array entry" fun a =>
    { a with interactions := a.interactions.erase (need 91 0 [.cur 137]) }
  unless checkLpIn key && checkLvIn key && checkLvInA key do
    throw (IO.userError "Level range routing mismatch")
  rejectMutation key checkLpIn "missing free-variable annotation level check" fun a =>
    { a with interactions := a.interactions.erase (need 55 190 [.cur 118, .cur 127, .cur 124]) }
  rejectMutation key checkLvIn "missing strict parameter upper bound" fun a =>
    { a with interactions := a.interactions.erase (need 68 0 [.cur 130]) }
  rejectMutation key checkLvInA "missing level concatenation" fun a =>
    { a with interactions := a.interactions.erase (need 70 221 [.cur 140, .cur 134, .cur 146]) }
  unless checkNeq key do throw (IO.userError "Structural inequality routing mismatch")
  rejectMutation key checkNeq "missing literal hash equality gate" fun a =>
    let gate := Swirl.Expr.mul (.cur 107) (.cur 151)
    let inv := Swirl.Expr.sub (.cur 289) (.add (.lit 1) (.mul (.cur 152) (.lit (-1))))
    { a with zeros := a.zeros.erase (.mul gate inv) }
  rejectMutation key checkNeq "missing free-variable annotation inequality" fun a =>
    { a with interactions := a.interactions.erase (need 94 193 [.cur 118, .cur 127]) }
  rejectMutation key checkOcc "missing range on the true branch of the lower comparison" fun a =>
    { a with interactions := a.interactions.erase ⟨0, [.cur 142], .mul (.cur 3) (.cur 141), 1⟩ }
  rejectMutation key checkOccAny "array step reads the same index" fun a =>
    let step := need 11 182 [.cur 149, .cur 142, .cur 139, .cur 133, .add (.lit 1) (.cur 136), .cur 118]
    { a with interactions := a.interactions.map fun i =>
        if i == step then need 11 182 [.cur 149, .cur 142, .cur 139, .cur 133, .cur 136, .cur 118] else i }
  rejectMutation key checkMent "missing projection owner membership" fun a =>
    { a with interactions := a.interactions.erase (need 18 46 [.cur 126, .cur 133, .cur 115]) }
  rejectMutation key checkPiDomMent "missing body mention request" fun a =>
    { a with interactions := a.interactions.erase (need 20 184 [.cur 127, .cur 133, .cur 118]) }
  rejectMutation key checkPiDomsOcc "missing predecessor range on Pi row" fun a =>
    { a with interactions := a.interactions.erase (need 23 0 [.cur 149]) }
  rejectMutation key checkBOcc "missing bvar tag" fun a =>
    { a with zeros := a.zeros.erase (kind 26 118 0) }
  rejectMutation key checkBOcc "lambda body at unchanged depth" fun a =>
    let body := boccChild 32 127 (.add (.lit 1) (.cur 133)) 118
    { a with interactions := a.interactions.map fun i =>
        if i == body then boccChild 32 127 (.cur 133) 118 else i }
  rejectMutation key checkIndMember (air := 220) "missing prefix membership request" fun a =>
    { a with interactions := a.interactions.erase (need 1 46 [.cur 22, .cur 58, .cur 55]) }
  rejectMutation key checkNoFv (air := 253) "missing no-free-variable shortcut guard" fun a =>
    { a with zeros := a.zeros.erase (LevelNorm.on 12 (.cur 28)) }
  IO.println "Matched 117 occur providers and two IndMember providers"
  IO.println "Rejected nineteen provider mutations"

end VLean.K.Nested.Occur

open VLean.K

/-- Run with Lean's --run mode in the fv environment. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K checked decoding failed")
  unless Stores.checkInventory key && Expressions.checkInventory key &&
      Arrays.checkInventory key && Arrays.checkGet key && Levels.checkAir key do
    throw (IO.userError "K store inventory mismatch")
  unless Nested.Levels.checkClNeq key && Nested.Levels.checkLConcat key &&
      Nested.Levels.checkNpLvNeqA key do
    throw (IO.userError "K level inequality or append inventory mismatch")
  Nested.Occur.checkConcrete key
