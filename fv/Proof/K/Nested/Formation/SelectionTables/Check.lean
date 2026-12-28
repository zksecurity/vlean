import Proof.K.Nested.Formation.SelectionTables.TargetHoles
import Proof.K.CandidateSlots

/-! The layout of the target holes on a concrete key. Each control changes one condition
of the header row or of the member row, and the check must reject the changed key. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SelectionTables
open Swirl
open LevelNorm (eq need natural)
open Judgment.Normal (record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

private def reject (key : OracleCircuit) (label : String) (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[242]? | throw (IO.userError "Missing AIR 242")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR 242 unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == 242 then altered else a
  if checkTargetHoles { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Target hole check accepted mutation ({label})")

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != i) }

private def swapZero (old new : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.map fun e => if e == old then new else e }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != e) }

/-- Every range request at the two limbs of the split is removed. -/
private def unbound (s : LevelNorm.Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun i =>
      !(i.message.contains (c s.low) || i.message.contains (c s.high)) }

private def mutations : List (String × (Air → Air)) :=
  [("length of the target holes", dropZero (eq 0 206 (c 99))),
    ("length from the recursor count", swapZero (eq 0 206 (c 99)) (eq 0 206 (c 124))),
    ("array of the target holes", dropRead (record 0 5 202 7)),
    ("entry of the member", dropRead (need 2 8 [c 251, c 239, c 242])),
    ("entry of the walk holes", swapRead (need 2 8 [c 251, c 239, c 242]) (need 2 8 [c 98, c 239, c 242])),
    ("entry at another index", swapRead (need 2 8 [c 251, c 239, c 242]) (need 2 8 [c 251, c 148, c 242])),
    ("record of the hole", dropRead (record 2 3 242 9)),
    ("tag of the hole", dropZero (eq 2 243 (k 1))),
    ("index of the hole", swapZero (eq 2 244 (c 148 +ₑ c 239)) (eq 2 244 (c 239))),
    ("type of the hole", dropZero (eq 2 245 (c 267))),
    ("hole at the raw type", swapZero (eq 2 245 (c 267)) (eq 2 245 (c 258))),
    ("bound of the member index", unbound (natural 2 239)),
    ("bound of the parameter count", unbound (natural 2 148))]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkTargetHoles key do throw (IO.userError "Header target hole layout mismatch")
  for (label, edit) in mutations do reject key label edit
  IO.println s!"Matched the header target holes and rejected {mutations.length} mutations"

end VLean.K.Nested.Formation.SelectionTables
