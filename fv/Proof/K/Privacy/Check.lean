import Proof.K.Privacy

/-! Run this executable on the exported production circuit. -/

set_option autoImplicit false
namespace VLean.K.Privacy
open Swirl
open Expressions (Requirement)

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
    airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def without (a : Air) (r : Requirement) : Air :=
  match r with
  | .zero poly => { a with zeros := a.zeros.filter (· != poly) }
  | .request bus cols gate => { a with interactions := a.interactions.filter fun i =>
      !(i.bus == bus && i.message == cols.map Swirl.Expr.cur && i.count == gate) }
  | .split .. => a

/-- Drop each required interaction or polynomial in turn, then test routing
against a foreign provider and an unconstrained count on each bus. -/
def checkControls (key : OracleCircuit) : Bool :=
  sources.all (fun s =>
    (key.circuit.airs[s.store.air]?).any (fun a =>
      !s.matches { a with interactions := a.interactions.filter (· != s.provider) } &&
      !s.matches (without a (.zero (Stores.off s.mult))) &&
      s.requirements.all (fun r => !s.matches (without a r))) &&
    !checkInventory (edit key 8 fun a => { a with interactions := a.interactions ++ [s.provider] }) &&
    !checkInventory (edit key 8 fun a => { a with interactions := a.interactions ++
      [⟨s.bus, [.cur 1, .lit 0], .cur 17, 1⟩] })) &&
  !checkInventory (edit key 49 fun a => { a with interactions := a.interactions.map fun i =>
    if i.bus == 127 then { i with message := [.cur 12, .cur 148] } else i })

/-- A public target alone does not make a projection with a private owner public. -/
example : mentionsPrivate (fun i => i == 7) (.proj 7 0 (.bvar 0)) = true := rfl

/-- Slot correspondence alone cannot constrain the separate declaration field. -/
example (env : VLean.Core.Environment) (decls : VLean.Core.RecursorRows.Declarations)
    (slot : F → Nat) (traces : List (Option Trace)) :
    let Γ : VLean.Core.Families.Context :=
      ({ env with slotPrivate := fun _ => false }, { decls with exprPrivate := fun _ => true })
    PublicSlots Γ.1 slot traces ∧ ¬ ExprPrivacy Γ := by
  refine ⟨fun _ _ => rfl, fun privacy => ?_⟩
  have bad := privacy (.bvar 0) rfl
  change true = false at bad
  contradiction

end VLean.K.Privacy

open VLean.K

def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K circuit did not pass checked decoding")
  unless Stores.checkInventory key && Expressions.checkInventory key do
    throw (IO.userError "K store or expression inventory failed")
  for s in Privacy.sources do
    let some a := key.circuit.airs[s.store.air]?
      | throw (IO.userError s!"Missing AIR {s.store.air}")
    unless s.matches a do
      throw (IO.userError s!"Privacy layout failed for AIR {s.store.air}")
  unless Privacy.checkInventory key do
    throw (IO.userError "Privacy bus routing failed")
  unless Privacy.checkControls key do
    throw (IO.userError "Privacy negative controls failed")
  IO.println "Matched production privacy constraints and routing on buses 127 and 128"
  IO.println "Rejected missing constraints and requests, foreign providers, unconstrained counts, and a swapped projection owner"
