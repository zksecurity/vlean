import Proof.K.AxiomSets.Staged.Layout
import Proof.K.CandidateSlots

/-! The publications of the staged members on the candidate circuit, with
mutation controls. Each control deletes one listed constraint or request, or
redirects one request to another set, and the inventory must reject it. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Staged
open Swirl
open LevelNorm (Member)

local notation "c" => Swirl.Expr.cur

private def edit (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.mapIdx fun i a => if i = 212 then f a else a } }

private def redirect (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == old then new else it }

private def deletions (m : Member) : List (Air → Air) :=
  (m.zeros.map fun z a => { a with zeros := a.zeros.filter (· != z) }) ++
  (m.reads.map fun it => redirect it { it with count := .lit 0 }) ++
  [fun a => { a with zeros := a.zeros.filter fun z => !Range.requestCountBit [z] (c m.selector) }]

private def Place.redirections (p : Place) : List (Air → Air) :=
  [-- the empty set in place of the type's set
   redirect (absorbs p.gate p.set (p.type + 7))
     (LevelNorm.need p.gate 38 [c p.set, c p.set, .lit 0, .lit 0]),
   -- another result than the block's set
   redirect (absorbs p.gate p.set (p.type + 7))
     (LevelNorm.need p.gate 38 [c (p.slot + 6), c p.set, c (p.type + 7), .lit 0]),
   -- the block's set in place of the slot's set
   redirect (recordAt p.gate 34 (p.slot + 6) p.own 10) (recordAt p.gate 34 p.set p.own 10)]

def mutations : List (Air → Air) :=
  rows.flatMap deletions ++ places.flatMap Place.redirections ++
    [redirect (absorbs 1 20 376) (LevelNorm.need 1 38 [c 20, c 20, .lit 0, .lit 0])]

/-- Every control changes the table, and the inventory rejects it. -/
def checkMutations (key : OracleCircuit) : Bool :=
  (key.circuit.airs[212]?).any fun original => mutations.all fun f =>
    let altered := f original
    (altered.zeros != original.zeros || altered.interactions != original.interactions) &&
      !checkInventory (edit key f)

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkInventory

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMutations

end VLean.K.AxiomSets.Staged
