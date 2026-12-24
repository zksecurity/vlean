import Proof.K.Family.Seal
import Proof.K.CandidateSlots

/-! The inventory of the staged block on the candidate circuit, with mutation
controls. The match needs every constraint, request and range check that the
inventory lists, and every register of the member chain, and it allows no
other provider on the buses of the block. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl
open LevelNorm (Member)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

/-- The checks of this family alone. The header inventory has its own controls. -/
private def own (key : OracleCircuit) : Bool :=
  (buses.all fun (bus, members) => Judgment.Normal.checkBus key bus members) &&
  (rows.all fun m => (key.circuit.airs[m.air]?).any (contains m)) &&
  checkChain key && checkPrivate key && checkAdmission key

private def atRegister (n : Nat) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.mapIdx fun i it => if i = n then f it else it }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def silence (p : Interaction → Bool) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if p it then { it with count := .lit 0 } else it }

/-- Every single listed part of a row, deleted from its table. -/
private def deletions (m : Member) : List (String × (Air → Air)) :=
  (m.zeros.zipIdx.map fun (z, n) =>
    (s!"constraint {n}", fun a : Air => { a with zeros := a.zeros.filter (· != z) })) ++
  (m.reads.zipIdx.map fun (it, n) =>
    (s!"request {n}", silence (· == it))) ++
  (m.splits.zipIdx.map fun (s, n) =>
    (s!"range check {n}", silence fun x =>
      x.message.contains (.cur s.low) || x.message.contains (.cur s.high))) ++
  [("selector bit", fun a : Air =>
    { a with zeros := a.zeros.filter fun z => !Range.requestCountBit [z] (.cur m.selector) })]

private def mutations : List (Nat × String × (Air → Air)) :=
  (rows.flatMap fun m => (deletions m).map fun (label, f) => (m.air, s!"bus {m.bus}: {label}", f)) ++
  (ports.map fun p => (p.air, s!"chain register {p.register} is silent",
    atRegister p.register fun it => { it with count := .lit 0 })) ++
  (ports.map fun p => (0, s!"chain register {p.register} is copied", register p.interaction)) ++
  (buses.map fun (bus, _) => (0, s!"another provider on bus {bus}", register ⟨bus, [], .cur 0, 0⟩)) ++
  [(0, "another private seal", register privateGive),
   (213, "the seal provides no admission", atRegister 302 fun it => { it with count := .lit 0 }),
   (213, "the admission has another rank", atRegister 302 fun it => { it with message := [.cur 74] })]

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if own (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

end VLean.K.Family.Seal

/-- Run with `lake env lean --run Proof/K/Family/Seal/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  for (name, matched) in [
      ("staged block", VLean.K.Family.Seal.checkInventory key),
      ("array reads", VLean.K.Arrays.checkGet key),
      ("arrays", VLean.K.Arrays.checkInventory key),
      ("levels", VLean.K.Levels.checkAir key)] do
    unless matched do
      throw (IO.userError s!"K staged block inventory mismatch: {name}")
  match VLean.K.Family.Seal.tryMutations key with
  | .error label => throw (IO.userError s!"K staged block mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched {VLean.K.Family.Seal.rows.length} staged block rows in candidateCircuit and \
      rejected {tried} mutations"
