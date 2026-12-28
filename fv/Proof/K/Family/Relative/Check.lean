import Proof.K.Family.Relative.Reads
import Proof.K.Family.Relative.Inventory
import Proof.K.CandidateSlots

/-! The inventory of the relative term rows on the candidate circuit, with
mutation controls, and two controls of the relation. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl J0 Expressions
open LevelNorm (Member)

/-! ## The relation -/

namespace Witness

private def reference : Digest := List.replicate 8 1
private def target : Digest := List.replicate 8 2
private def first : Digest := List.replicate 8 3
private def second : Digest := List.replicate 8 4
private def digest : Digest := List.replicate 8 5

/-- The projection of field 0 from the variable 0, with one reference. -/
private def log : Log :=
  [⟨zero, 16 :: 0 :: List.replicate 6 0, target⟩, ⟨zero, 23 :: 0 :: List.replicate 6 0, first⟩,
    ⟨first, reference, second⟩, ⟨second, target, digest⟩]

private theorem good : ¬Bad log := by
  have distinct : (∀ c ∈ log, c.out ≠ zero) ∧
      ∀ c ∈ log, ∀ d ∈ log, c.out = d.out → c.left = d.left ∧ c.right = d.right := by decide
  rintro (⟨c, mem, eq⟩ | ⟨c, mem, d, mem', eq, ne⟩)
  · exact distinct.1 c mem eq
  · obtain ⟨left, right⟩ := distinct.2 c mem d mem' eq
    exact ne.elim (· left) (· right)

private theorem reads (n : Nat) : Reads log (fun _ m => m = n) digest (.proj n 0 (.bvar 0)) :=
  .proj (i := 0) (ref := reference) (x := target)
    (.step (next := first) (by decide) (.step (next := second) (by decide) (.step (next := digest) (by decide) .done)))
    rfl (.bvar (i := 0) (.step (next := target) (by decide) .done))

/-- One digest reads as two terms if its reference has two meanings. So
`Reads.unique` needs its hypothesis on the references, also for the owner of a
projection. -/
theorem meaning_needed : ∃ (log : Log) (d : Digest), ¬Bad log ∧
    Reads log (fun _ m => m = 0) d (.proj 0 0 (.bvar 0)) ∧
    Reads log (fun _ m => m = 1) d (.proj 1 0 (.bvar 0)) :=
  ⟨log, digest, good, reads 0, reads 1⟩

end Witness

/-! ## The circuit -/

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if p it then f it else it }

private def remove (p : Swirl.Expr → Bool) (a : Air) : Air := { a with zeros := a.zeros.filter fun z => !p z }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

/-- Every single listed part of a row, changed in its table. -/
private def partsOf (m : Member) : List (String × (Air → Air)) :=
  (m.zeros.zipIdx.map fun (z, n) => (s!"no constraint {n}", remove (· == z))) ++
  (m.reads.zipIdx.map fun (it, n) => (s!"no request {n}", change (· == it) fun it => { it with count := .lit 0 })) ++
  (m.reads.zipIdx.map fun (it, n) =>
    (s!"request {n} of another message", change (· == it) fun it => { it with message := it.message.reverse })) ++
  [("free multiplicity", remove (· == m.off)),
    ("provider of another rank", change (· == m.provider) fun it =>
      { it with message := .add (.cur 1) (.lit 1) :: it.message.tail }),
    ("provider of another digest", change (· == m.provider) fun it => { it with message := it.message.reverse }),
    ("second provider", register { m.provider with message := m.message.reverse })]

private def mutations : List (Nat × String × (Air → Air)) :=
  (terms.flatMap fun m => (partsOf m).map fun (label, f) => (m.air, s!"AIR {m.air}: {label}", f)) ++
  [(0, "a provider in another table", register ⟨136, [], .cur 0, 0⟩),
    (72, "a request with a free count", change (·.bus == 136) fun it => { it with count := .cur 1 })]

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkInventory (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

/-- The listed rows name every interaction of their tables. -/
def checkComplete (key : OracleCircuit) : Bool :=
  terms.all fun m => (key.circuit.airs[m.air]?).any fun a =>
    a.interactions.all fun it => it == m.provider || m.reads.contains it

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key do throw (IO.userError "K relative term inventory mismatch")
  unless checkComplete key do throw (IO.userError "K relative term rows have an unlisted interaction")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K relative term mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched {terms.length} relative term rows in candidateCircuit and \
      rejected {tried} mutations"

end VLean.K.Family.Relative

#print axioms VLean.K.Family.Relative.Witness.meaning_needed
