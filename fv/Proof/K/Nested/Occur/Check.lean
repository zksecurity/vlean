import Proof.K.Nested.Occur.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl
open LevelNorm (Member need)

private def changeAir (key : OracleCircuit) (air : Nat) (edit : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a =>
      if i = air then (edit a) else a } }

private def rejectMutation (key : OracleCircuit) (check : OracleCircuit → Bool)
    (label : String) (edit : Air → Air) : IO Unit := do
  let some a := key.circuit.airs[240]? | throw (IO.userError "Missing occur AIR")
  let altered := edit a
  if altered.zeros == a.zeros && altered.interactions == a.interactions then
    throw (IO.userError s!"Mutation left occur AIR unchanged ({label})")
  if check (changeAir key 240 edit) then
    throw (IO.userError s!"Occur inventory accepted mutation ({label})")

private def checkLayouts (key : OracleCircuit) (members : List Member) : IO Unit := do
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Occur layout mismatch at AIR {m.air}, selector {m.selector}")

def checkConcrete (key : OracleCircuit) : IO Unit := do
  checkLayouts key (boccMembers ++ occMembers ++ occAnyMembers ++ mentMembers ++
    piDomMentMembers ++ piDomsOccMembers ++ depthMembers ++ wscMembers ++ wscArrayMembers ++
    lbbMembers ++ noFvMembers ++ scopeArrayMembers ++ lpMembers ++ lvMembers ++ lvArrayMembers)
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
  IO.println "Matched 95 occur providers and rejected fifteen mutations"

end VLean.K.Nested.Occur
