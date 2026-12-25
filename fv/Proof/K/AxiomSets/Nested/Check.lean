import Proof.K.AxiomSets.Nested.Rows
import Proof.K.Family.Parent.Check
import Proof.K.CandidateSlots

/-! The two inventories of the axiom sets of a nested block on the candidate
circuit, with mutation controls. Each control changes one listed part of one
row, or adds or redirects one provider, and the inventory must reject the
changed key. The guard at the end runs when this module is built. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.NestedSupport
open Swirl
open LevelNorm (Member need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The parts of one selector of AIR 242, without a provider. -/
private def Part.row (p : Part) : Member := ⟨p.sel, 0, [], p.zeros, p.reads, [], 242, 0, true⟩

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def redirect (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == old then new else it }

/-- A changed set or flag in one request, or a provider without its gate. -/
private def redirections : List (Nat × (OracleCircuit → Bool) × (Air → Air)) :=
  (blockRows.map fun m => (231, checkBlockAxioms, fun a : Air => { a with zeros := a.zeros.filter (· != m.off) })) ++
  -- a member of the block answers with the set of its record
  [(231, checkBlockAxioms, redirect inside.provider { inside.provider with message := [c 15, c 14, c 23] }),
    -- a constant outside the block answers with the empty set
    (231, checkBlockAxioms, redirect outside.provider { outside.provider with message := [c 15, c 14, k 0] }),
    -- the union of a let expression leaves out its body
    (231, checkBlockAxioms, redirect (need 7 38 [c 51, c 32, c 41, c 50]) (need 7 38 [c 51, c 32, c 41, k 0])),
    -- the union of an auxiliary recursor leaves out its type
    (242, checkPublicationSets, redirect (absorbs 53 339) (need 53 38 [c 56, c 56, k 0, k 0])),
    -- the union of a rule leaves out its right side
    (242, checkPublicationSets, redirect (absorbs 54 250) (need 54 38 [c 56, c 56, k 0, k 0])),
    (242, checkPublicationSets, redirect (absorbs 55 229) (need 55 38 [c 56, c 56, k 0, k 0])),
    -- the result of a union is another set
    (242, checkPublicationSets, redirect (absorbs 52 346) (need 52 38 [c 57, c 56, c 346, k 0]))]

def checkRedirections (key : OracleCircuit) : Bool :=
  redirections.all fun (air, check, f) => (key.circuit.airs[air]?).any fun a =>
    let b := f a
    !(b.zeros == a.zeros && b.interactions == a.interactions) && !check (edit key air f)

/-- The number of rejected deletions and second providers. -/
def tryDeletions (key : OracleCircuit) : Except String Nat := do
  let relative ← Family.Parent.tryMutations key checkBlockAxioms blockRows []
  let published ← Family.Parent.tryMutations key checkPublicationSets [] (parts.map Part.row)
  return relative + published

def checkConcrete (key : OracleCircuit) : Bool :=
  checkBlockAxioms key && checkPublicationSets key && checkRedirections key && (tryDeletions key).isOk

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkConcrete

end VLean.K.AxiomSets.NestedSupport
