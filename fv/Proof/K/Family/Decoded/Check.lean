import Proof.K.Family.Decoded.Target
import Proof.K.CandidateSlots

/-! The three inventories that a member row satisfies at once, on the
candidate circuit, with controls for the part that this development adds. -/

set_option autoImplicit false
namespace VLean.K.Family.Decoded
open Swirl

private def edit (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
    airs := key.circuit.airs.mapIdx fun i a => if i = 212 then f a else a } }

private def mutations : List (String × (Air → Air)) :=
  (applied.zeros.zipIdx.map fun (z, n) =>
    (s!"constraint {n}", fun a : Air => { a with zeros := a.zeros.filter (· != z) })) ++
  (applied.reads.zipIdx.map fun (it, n) =>
    (s!"request {n}", fun a : Air => { a with interactions := a.interactions.filter (· != it) }))

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  let some original := key.circuit.airs[212]? | throw "missing table 212"
  for (label, f) in mutations do
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkApplied (edit key f) then throw s!"accepted: {label}"
  return mutations.length

end VLean.K.Family.Decoded

/-- Run with `lake env lean --run Proof/K/Family/Decoded/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  for (name, matched) in [
      ("staged block", VLean.K.Family.Seal.checkInventory key),
      ("member rule", VLean.K.Family.Member.checkInventory key),
      ("telescopes and type formation", VLean.K.Family.Tele.checkInventory key),
      ("recursor at the prefix", VLean.K.Family.Decoded.checkApplied key)] do
    unless matched do
      throw (IO.userError s!"K decoded block inventory mismatch: {name}")
  match VLean.K.Family.Decoded.tryMutations key with
  | .error label => throw (IO.userError s!"K decoded block mutation control failed: {label}")
  | .ok tried => IO.println s!"Matched the inventories of the decoded block and rejected {tried} mutations"
