import Proof.K.Nested.HeaderRest.Levels

/-! The inventory of the remaining header tables on a concrete key, with
mutation controls. A control changes one register or constraint of one AIR,
and the inventory must reject the changed key. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record)
open Header (splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The guard of this family with the level array relation (bus 48). -/
def checkAll (key : OracleCircuit) : Bool := checkInventory key && checkLevelParams key

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def rejectMutation (key : OracleCircuit) (air : Nat) (label : String) (f : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := f original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  if checkAll (edit key air f) then
    throw (IO.userError s!"Remaining header inventory accepted mutation ({label})")

private def atRegister (n : Nat) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.mapIdx fun i it => if i = n then f it else it }

private def silence (n : Nat) : Air → Air := atRegister n fun it => { it with count := k 0 }

private def field (n i : Nat) (e : Swirl.Expr) : Air → Air :=
  atRegister n fun it => { it with message := it.message.set i e }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def unregister (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions.erase it }

private def unconstrain (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

/-- Every range request at the two limbs of the split is removed. -/
private def unbound (s : Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun it =>
      !(it.message.contains (c s.low) || it.message.contains (c s.high)) }

/-- The provider of the row gets another expression in one field. -/
private def restate (m : Member) (i : Nat) (e : Swirl.Expr) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it =>
      if it == m.provider then { it with message := it.message.set i e } else it }

private def mutations : List (Nat × String × (Air → Air)) := [
  (242, "motive row requests no token", silence slotMotiveEntry.take),
  (242, "minor row repeats its own token", field slotMinorEntry.give 5 (c slotMinorEntry.index)),
  (242, "motive row does not count itself", field slotMotiveEntry.give 6 (c 56)),
  (242, "minor row does not count itself", field slotMinorEntry.give 7 (c 59)),
  (242, "slot table closes without the class count", field slots.stop 6 (k 0)),
  (242, "slot table closes without the minor count", field slots.stop 7 (k 0)),
  (242, "class row omits its constructors", field clsEntry.give 6 (c 56)),
  (242, "class table closes without the constructor count", field classes.stop 6 (k 0)),
  (242, "hypothesis table is not closed", silence minorIhs.stop),
  (242, "motive may have hypotheses", field motiveIhs.stop 5 (c 151)),
  (242, "class constructor table closes at the class index", field clsCtors.stop 5 (c 66)),
  (242, "generated constructor table closes at the class index", field genCtors.stop 5 (c 66)),
  (242, "kind table closes at the constructor index", field kinds.stop 5 (c 69)),
  (242, "kind table starts at another constructor", field kinds.start 4 (k 0)),
  (254, "kind row takes a token of another table", field kindEntry.take 2 (k 5)),
  (254, "kind row requests no token", silence kindEntry.take),
  (242, "body table closes at the table index", field bodies.stop 5 (c 96)),
  (242, "projection table is not closed", silence tables.stop),
  (242, "auxiliary table closes at the slot count", field auxs.stop 5 (c 93)),
  (242, "auxiliary rule table is not closed", silence auxRules.stop),
  (242, "header starts the slot table twice", register (Source.root slots).interaction),
  (0, "another AIR starts a class table", register (Source.root classes).interaction),
  (0, "another AIR starts a kind table", register (Source.child kinds).interaction),
  (0, "another AIR provides a generator header", register genHdr.provider),
  (0, "another AIR provides a slot", register slotMotive.provider),
  (0, "another AIR provides a hypothesis", register ih.provider),
  (0, "another AIR provides a class", register cls.provider),
  (0, "another AIR provides a class constructor", register clsCtor.provider),
  (0, "another AIR provides a generated constructor", register genCtor.provider),
  (0, "another AIR provides a field kind", register kind.provider),
  (0, "another AIR provides a projection table", register tbl.provider),
  (0, "another AIR provides a body", register tblBody.provider),
  (0, "another AIR provides an auxiliary", register aux.provider),
  (0, "another AIR provides an auxiliary rule", register auxRule.provider),
  (242, "slot provider states another index", restate slotMinor 2 (k 0)),
  (242, "class provider states another count", restate cls 9 (k 0)),
  (242, "table provider states another member", restate tbl 3 (k 0)),
  (242, "auxiliary rule chain does not advance", restate auxRule 3 (c 111)),
  (242, "slot index has no bound", unbound (natural 8 195)),
  (242, "motive count has no bound", unbound (natural 8 56)),
  (242, "class constructor count has no bound", unbound (natural 11 136)),
  (254, "kind index has no bound", unbound (natural 1 43)),
  (242, "member code has no bound", unbound (splitAt 11 (c 115 +ₑ (c 127 *ₑ k (-1))) 182)),
  (254, "kind selector is not a bit", fun a =>
    { a with zeros := a.zeros.filter fun z => !Range.requestCountBit [z] (c 1) }),
  (242, "prefix variable count is free", unconstrain (eq 0 164 (c 121 +ₑ c 130))),
  (242, "header reads no parameter prefix", unregister (need 0 197 [c 160, c 121, c 139])),
  (242, "elimination level is absent", unregister (record 0 4 70 7)),
  (242, "elimination level has a free tag", unconstrain (eq 0 71 (c 102))),
  (242, "elimination universe index is free", unconstrain (on 0 (c 72))),
  (242, "result sort flag is free", unconstrain (eq 0 96 (c 220))),
  (242, "motive class is free", unconstrain (eq 8 69 (c 56))),
  (242, "motive constructor is free", unconstrain (eq 8 72 (c 106))),
  (242, "motive variable has another index", unconstrain (eq 8 207 (c 154 +ₑ c 195))),
  (242, "minor variable is not read", unregister (need 9 8 [c 182, c 157 +ₑ c 198, c 208])),
  (242, "minor former is free", unconstrain (eq 9 106 (c 72))),
  (242, "minor levels may be present", unconstrain (on 9 (c 143))),
  (242, "generated constructor reads no class constructor",
    unregister (need 13 233 [c 56, c 66, c 63, c 69, c 78, c 72])),
  (242, "auxiliary reads no recursor",
    unregister (need 16 228 [c 66, c 94, c 56 +ₑ c 130, c 202, c 166, c 242, c 178, c 245, c 82, c 109])),
  (242, "auxiliary rule count is free", unconstrain (eq 16 178 (c 97))),
  (242, "auxiliary container may be a member", unregister (need 16 46 [c 136, c 66, k 0])),
  (242, "auxiliary rule reads no constructor owner", unregister (need 17 86 [c 66, c 120, c 111])),
  (242, "auxiliary rule reads no recursor rule",
    unregister (need 17 229 [c 59, c 90, c 56 +ₑ c 114, c 111, c 66, c 150, c 183, c 93])),
  (0, "another AIR provides a level array", register levelSnoc.provider),
  (220, "level parameter has another index", unconstrain (eq 3 23 ((k (-1) +ₑ c 18) +ₑ c 32))),
  (220, "level array may skip its prefix", unregister (need 3 48 [c 12, c 18]))]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless Nested.Header.checkInventory key do throw (IO.userError "Header inventory mismatch")
  for (bus, members) in buses do
    unless Judgment.Normal.checkBus key bus members do
      throw (IO.userError s!"Header routing mismatch at bus {bus}")
  for m in rows do
    unless (key.circuit.airs[m.air]?).any (Nested.Header.contains m) do
      throw (IO.userError s!"Header layout mismatch at AIR {m.air}, selector {m.selector}, bus {m.bus}")
  unless checkChain key do throw (IO.userError "Remaining header chain mismatch at bus 225")
  unless checkLevelParams key do throw (IO.userError "Level array mismatch at bus 48")
  unless checkAll key do throw (IO.userError "Remaining header inventory mismatch")
  for (air, label, f) in mutations do rejectMutation key air label f
  IO.println s!"Matched {rows.length} header rows, {sources.length} chain providers and {sinks.length} chain requests"
  IO.println s!"Rejected {mutations.length} layout mutations"

end VLean.K.Nested.HeaderRest
