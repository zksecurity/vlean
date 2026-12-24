import Proof.K.Family.Location.Names
import Proof.K.CandidateSlots

/-! The recursor name of an ordinary member on the candidate circuit, with
mutation controls. The match needs the hash register and each limb of the
equation with the name in the recursor's slot record. -/

set_option autoImplicit false
namespace VLean.K.Family.Location
open Swirl Expressions ExportCore

private def edit (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = 212 then f a else a } }

private def replaceStep (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun x => if x == appendStep then it else x }

/-- The changes of the hash, and each limb of the name without its equation. -/
private def mutations : List (String × (Air → Air)) :=
  [("the hash is silent", replaceStep { appendStep with count := .lit 0 }),
   ("the hash has another selector", replaceStep (Direct.setupStep (.cur 1) 12 (Direct.cols 37) 480)),
   ("the hash has another header", replaceStep (Direct.setupStep (.cur 0) 13 (Direct.cols 37) 480)),
   ("the hash has another parent", replaceStep (Direct.setupStep (.cur 0) 12 (Direct.cols 241) 480)),
   ("the hash has another result", replaceStep (Direct.setupStep (.cur 0) 12 (Direct.cols 37) 488))] ++
  (List.range 8).map fun n => (s!"limb {n} is free", fun a : Air =>
    { a with zeros := a.zeros.filter fun z =>
        !Address.tied { a with zeros := [z] } (.cur 0) [.cur (241 + n)] [.cur (480 + n)] })

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (label, f) in mutations do
    let some original := key.circuit.airs[212]? | throw "missing table 212"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkNames (edit key f) then throw s!"accepted: {label}"
  return mutations.length

end VLean.K.Family.Location

/-- Run with `lake env lean --run Proof/K/Family/Location/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless VLean.K.Family.Location.checkNames key do
    throw (IO.userError "K recursor name inventory mismatch")
  match VLean.K.Family.Location.tryMutations key with
  | .error label => throw (IO.userError s!"K recursor name mutation control failed: {label}")
  | .ok tried => IO.println s!"Matched the recursor name in candidateCircuit and rejected {tried} mutations"
