import Proof.K.Nested.Infer.Inventory
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl

private def rejectMutation (key : OracleCircuit) (member : LevelNorm.Member) (label : String)
    (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[member.air]? | throw (IO.userError s!"Missing AIR {member.air}")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {member.air} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == member.air then altered else a
  if checkInventory { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Inference inventory accepted mutation ({label})")

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for m in inferMembers ++ lamsMembers ++ spineMembers do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Inference layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Inference bus routing mismatch")
  rejectMutation key app "missing comparison request" fun a =>
    { a with interactions := a.interactions.erase (LevelNorm.need 10 267 [.cur 29, .cur 75, .cur 26, .cur 45, .cur 102, .cur 48]) }
  rejectMutation key lam "missing height range request" fun a =>
    { a with interactions := a.interactions.erase (LevelNorm.need 1 124 [.cur 190]) }
  rejectMutation key lamsCons "missing list index request" fun a =>
    { a with interactions := a.interactions.erase (LevelNorm.need 12 8 [.cur 48, .cur 79, .cur 39]) }
  rejectMutation key spineNil "unlisted spine provider" fun a =>
    { a with interactions := a.interactions ++ [{ spineNil.provider with count := .neg (.cur 340) }] }
  rejectMutation key nat "missing literal tag" fun a =>
    { a with zeros := a.zeros.erase (LevelNorm.eq 3 70 (.lit 9)) }
  IO.println "Matched 14 inference providers and rejected five layout and routing mutations"

end VLean.K.Nested.Infer

def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit | throw (IO.userError "Candidate key decode failed")
  VLean.K.Nested.Infer.checkConcrete key
