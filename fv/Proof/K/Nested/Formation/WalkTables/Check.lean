import Proof.K.Nested.Formation.WalkTables.Placeholders
import Proof.K.CandidateSlots

/-! The layout of the canonical parameters on a concrete key. Each control changes one
condition of the header row or of the two rules on bus 206, and the check must reject
the changed key. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.WalkTables
open Swirl
open LevelNorm (eq need on)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def reject (key : OracleCircuit) (index : Nat) (label : String) (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == index then altered else a
  if checkPlaceholders { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Placeholder check accepted mutation ({label})")

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != i) }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != e) }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

private def mutations : List (Nat × String × (Air → Air)) :=
  [(242, "length of the placeholders", dropZero (eq 0 150 (c 121))),
    (242, "sequence request", dropRead (need 0 206 [c 146, k 0])),
    (242, "sequence from another index", swapRead (need 0 206 [c 146, k 0]) (need 0 206 [c 146, k 1])),
    (242, "sequence of the canonical holes", swapRead (need 0 206 [c 146, k 0]) (need 0 206 [c 63, k 0])),
    (238, "empty sequence", dropZero (on 98 (c 104))),
    (238, "index of an entry", dropZero (eq 99 128 Tele.fvarIndex)),
    (238, "sort of an entry", dropZero (on 99 (c 104))),
    (238, "entries before the last", dropRead (need 99 206 [c 110, c 100])),
    (238, "unlisted provider on bus 206", fun a =>
      { a with interactions := a.interactions ++ [{ Tele.fvarSeqNil.provider with count := .neg (c 0) }] })]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkPlaceholders key do throw (IO.userError "Header placeholder layout mismatch")
  for (index, label, edit) in mutations do reject key index label edit
  IO.println s!"Matched the header placeholders and rejected {mutations.length} mutations"

end VLean.K.Nested.Formation.WalkTables
