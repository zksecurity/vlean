import Proof.K.Family.RecFields.Inventory
import Proof.K.CandidateSlots

/-! The two rows that give a rule to the interface root on the candidate
circuit, with mutation controls. -/

set_option autoImplicit false
namespace VLean.K.Family.RecFields
open Swirl
open Slot.FamilyIds (give)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (it : Interaction) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun x => if x == it then f x else x }

private def mutations : List (String × (OracleCircuit → OracleCircuit)) :=
  gives.flatMap fun (m, message) =>
    let it := give 135 message
    [(s!"AIR {m.air} gives no rule", fun key => edit key m.air (change it fun x => { x with count := .lit 0 })),
      (s!"AIR {m.air} gives a rule twice",
        fun key => edit key m.air (change it fun x => { x with count := .add x.count x.count })),
      (s!"AIR {m.air} gives a rule on another bus", fun key => edit key m.air (change it fun x => { x with bus := 137 }))] ++
    (List.range message.length).map fun n => (s!"AIR {m.air} gives another field {n}",
      fun key => edit key m.air (change it fun x => { x with message := x.message.set n (.lit 7) }))

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (label, f) in mutations do
    if checkGives (f key) then throw label
  return mutations.length

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkGives key do
    throw (IO.userError "A row of the interface root gives no rule to its chain")
  let count ← IO.ofExcept ((tryMutations key).mapError fun label =>
    IO.userError s!"K recursor field mutation control failed: {label}")
  IO.println s!"Matched the two rows that give a rule in candidateCircuit and rejected {count} changed keys"

end VLean.K.Family.RecFields
