import Proof.K.Family.Common
import Proof.K.CandidateSlots

/-! The admission registers of the direct rules on the candidate circuit, with
mutation controls. The controls also change the registers of the seal and of the
nested certificate, which the inventories of the seal and of the header list, and
they add a second provider and a second request of the bus. -/

set_option autoImplicit false
namespace VLean.K.Family.Common
open Swirl

/-- All checks of `Checks`. -/
def checkAll (key : OracleCircuit) : Bool :=
  Relative.checkInventory key && RuleFields.checkInventory key && Slot.FamilyIds.checkInventory key &&
    Seal.checkInventory key && Parent.checkInventory key && Parent.BlockDigest.checkInventory key &&
    Nested.Publication.checkInventory key && checkInventory key

theorem checks_of_all {key : OracleCircuit} (checked : checkAll key = true) : Checks key := by
  simp only [checkAll, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨terms, rules⟩, members⟩, sealed⟩, rows⟩, relative⟩, publication⟩, admissions⟩ := checked
  exact ⟨⟨terms, rules, members, sealed⟩, ⟨rows, relative, publication⟩, admissions⟩

/-- The checks that fix the registers of the admission bus. -/
private def own (key : OracleCircuit) : Bool :=
  checkInventory key && Seal.checkAdmission key && Nested.Header.checkAdmission key

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (n : Nat) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.mapIdx fun i it => if i = n then f it else it }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

/-- The five admission registers: the AIR and the register. -/
def registers : List (Nat × Nat) := ports.map (fun x => (213, x.register)) ++ [(242, 1799)]

private def mutations : List (Nat × String × (Air → Air)) :=
  (registers.flatMap fun (air, n) =>
    [(air, s!"register {air}/{n} is silent", change n fun it => { it with count := .lit 0 }),
      (air, s!"register {air}/{n} counts twice", change n fun it => { it with count := .add it.count it.count }),
      (air, s!"register {air}/{n} admits another rank",
        change n fun it => { it with message := it.message.map fun e => .add (.lit 1) e }),
      (air, s!"register {air}/{n} is on another bus", change n fun it => { it with bus := 1 })]) ++
  [(0, "a provider with a free count", register ⟨131, [.cur 0], .neg (.cur 1), 1⟩),
    (0, "a request outside the interface roots", register ⟨131, [.cur 0], .cur 0, 1⟩),
    (70, "a second request of an interface root", register ⟨131, [.cur 1], .cur 0, 1⟩)]

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    if (f original).interactions == original.interactions then throw s!"no change: {label}"
    if own (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

/-- Only the listed registers and the request of AIR 70 use the admission bus. The
proof does not need this: another provider with a bit count can only add a second
admission of a rank, which the balance of the bus excludes. -/
def checkComplete (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.zipIdx.all fun (it, n) =>
    it.bus != 131 || (a.id, n) == (70, 6) || registers.contains (a.id, n)

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkAll key do throw (IO.userError "K block admission inventory mismatch")
  unless checkComplete key do throw (IO.userError "K admission bus has an unlisted register")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K block admission mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched {registers.length} admission registers in candidateCircuit and \
      rejected {tried} mutations"

end VLean.K.Family.Common

#print axioms VLean.K.Family.Common.checks_of_all
