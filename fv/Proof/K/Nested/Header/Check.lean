import Proof.K.Nested.Header.Inventory

/-! The inventory of the header tables on a concrete key, with mutation
controls. A control changes one register or constraint of one AIR and the
inventory must reject the changed key. -/

set_option autoImplicit false
namespace VLean.K.Nested.Header
open Swirl
open LevelNorm (Member Split on eq need natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def rejectMutation (key : OracleCircuit) (air : Nat) (label : String) (f : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := f original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  if checkInventory (edit key air f) then
    throw (IO.userError s!"Header inventory accepted mutation ({label})")

private def atRegister (n : Nat) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.mapIdx fun i it => if i = n then f it else it }

private def silence (n : Nat) : Air → Air := atRegister n fun it => { it with count := k 0 }

private def field (n i : Nat) (e : Swirl.Expr) : Air → Air :=
  atRegister n fun it => { it with message := it.message.set i e }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def unregister (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions.erase it }

private def unconstrain (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

/-- Every single range request at the two limbs of the split is removed. -/
private def unbound (s : Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun it =>
      !(it.message.contains (c s.low) || it.message.contains (c s.high)) }

private def mutations : List (Nat × String × (Air → Air)) := [
  (242, "member row requests no token", silence memEntry.take),
  (242, "member row repeats its own token", field memEntry.give 5 (c memEntry.index)),
  (242, "constructor table is not closed", silence ctorTable.stop),
  (242, "constructor table closes at the member index", field ctorTable.stop 5 (c 239)),
  (242, "recursor sum omits the rule count", field recOrigEntry.give 6 (c 56)),
  (242, "recursor table closes without its sum", field recTable.stop 6 (k 0)),
  (242, "rule row takes a constructor token", field ruleOrigEntry.take 2 (k 1)),
  (242, "rule table of an auxiliary recursor starts at another parent", field ruleAuxTable.start 3 (k 0)),
  (242, "header starts the member table twice", register (Source.root memTable).interaction),
  (0, "another AIR starts a recursor table", register (Source.root recTable).interaction),
  (0, "another AIR provides a member", register mem.provider),
  (0, "another AIR provides a scalar header", register hdr.provider),
  (242, "member index has no bound", unbound (natural 2 239)),
  (242, "recursor sum has no bound", unbound (natural 4 56)),
  (242, "member selector is not a bit", fun a =>
    { a with zeros := a.zeros.filter fun z => !Range.requestCountBit [z] (c 2) }),
  (242, "header row requests no anchor", silence 50),
  (242, "header anchor omits the rank", field 50 2 (k 0)),
  (242, "publication row provides a second anchor", register anchorGive),
  (242, "publication row requests no admission span", unregister (need 51 59 [k 1, c 56, c 74, c 132])),
  (242, "publication row admits another rank", field 1799 0 (c 74)),
  (70, "interface ranks need not increase", unbound ⟨c 5, rootStep, 8, 9⟩),
  (70, "interface roots request an admission twice", register admissionTake),
  (242, "recursor count equation removed", unconstrain (eq 0 124 (c 99 +ₑ c 112))),
  (242, "recursor prefix equation removed", unconstrain (eq 0 176 ((c 121 +ₑ c 124) +ₑ c 127))),
  (242, "member provider states another index", fun a =>
    { a with interactions := a.interactions.map fun it =>
        if it == mem.provider then { it with message := it.message.set 2 (k 0) } else it }),
  (242, "member kind is free", unconstrain (eq 2 209 (k 4))),
  (242, "constructor rank is free", unconstrain (eq 3 239 (c 204))),
  (242, "constructor row reads no owner", unregister (need 3 86 [c 232, c 118, c 96])),
  (242, "original recursor reads no member",
    unregister (need 4 226 [c 59, c 83, c 222, c 130, c 178, c 190, c 154, c 163])),
  (242, "auxiliary recursor target is free", unconstrain (eq 5 239 (c 111))),
  (242, "original rule reads no constructor",
    unregister (need 6 227 [c 56, c 105, c 162, c 120, c 63, c 135, c 87, c 96])),
  (242, "rule body may have loose variables", unconstrain (on 6 (c 176)))]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (bus, members) in buses do
    unless Judgment.Normal.checkBus key bus members do
      throw (IO.userError s!"Header routing mismatch at bus {bus}")
  for m in rows do
    unless (key.circuit.airs[242]?).any (contains m) do
      throw (IO.userError s!"Header layout mismatch at selector {m.selector}, bus {m.bus}")
  unless checkChain key do throw (IO.userError "Header chain mismatch at bus 225")
  unless checkAnchor key do throw (IO.userError "Header anchor mismatch at bus 402")
  unless checkAdmission key do throw (IO.userError "Header admission mismatch at bus 131")
  unless checkInventory key do throw (IO.userError "Admission span inventory mismatch")
  for (air, label, f) in mutations do rejectMutation key air label f
  IO.println s!"Matched {rows.length} header rows, {sources.length} chain providers and {sinks.length} chain requests"
  IO.println s!"Rejected {mutations.length} layout mutations"

end VLean.K.Nested.Header
