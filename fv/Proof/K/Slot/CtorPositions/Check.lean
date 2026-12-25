import Proof.K.Slot.CtorPositions.Inventory

/-! Executable controls for the constructor-owner inventory on a candidate key.

The check passes on the key, the only provider of bus 86 is register 36 of AIR 226,
and the check fails once the row loses a kind constraint, a slot read, a privacy
read, a compression, an address lookup or a range limb, once a header carries
another role, member or ordinal, once the provider is moved or its message is
changed, and once another AIR provides bus 86. An edit of another member of AIR 226
is still accepted. -/

set_option autoImplicit false
namespace VLean.K.Slot.CtorPositions
open Swirl
open LevelNorm (need eq on)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The AIR and register of each interaction on bus 86 that is not a request. -/
def providers (key : OracleCircuit) : List (Nat × Nat) :=
  key.circuit.airs.flatMap fun a =>
    (a.interactions.zipIdx.filter fun (it, _) => it.bus == 86 && it.weight != 1).map
      fun (_, register) => (a.id, register)

/-- The key with one AIR edited. The edit must change the AIR. -/
private def mutate (key : OracleCircuit) (air : Nat) (label : String) (edit : Air → Air) :
    IO OracleCircuit := do
  let some original := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := edit original
  if altered.id == original.id && altered.zeros == original.zeros &&
      altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i = air then altered else a
  return { key with circuit := { key.circuit with airs } }

private def rejectMutation (key : OracleCircuit) (air : Nat) (label : String) (edit : Air → Air) :
    IO Unit := do
  if checkInventory (← mutate key air label edit) then
    throw (IO.userError s!"Constructor-owner inventory accepted mutation ({label})")

private def replace (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == old then new else it }

/-- The mutations of AIR 226 that the inventory must reject. -/
private def mutations : List (String × (Air → Air)) :=
  (ctorOwner.zeros.zipIdx.map fun (z, i) =>
    (s!"polynomial {i} removed", fun a => { a with zeros := a.zeros.erase z })) ++
  (ctorOwner.reads.zipIdx.map fun (it, i) =>
    (s!"request {i} removed", fun a => { a with interactions := a.interactions.erase it })) ++
  [("multiplicity gate removed", fun a => { a with zeros := a.zeros.erase ctorOwner.off }),
   ("former kind changed", fun a =>
      { a with zeros := a.zeros.map fun z => if z == eq 4 6 (k 4) then eq 4 6 (k 5) else z }),
   ("constructor kind changed", fun a =>
      { a with zeros := a.zeros.map fun z => if z == eq 4 36 (k 5) then eq 4 36 (k 4) else z }),
   ("former header has the constructor role",
      replace (headerStep (k 0) (c 29) (k 0) 68) (headerStep (k 1) (c 29) (k 0) 68)),
   ("constructor header has the former role",
      replace (headerStep (k 1) (c 29) (c 32) 84) (headerStep (k 0) (c 29) (c 32) 84)),
   ("constructor header drops the ordinal",
      replace (headerStep (k 1) (c 29) (c 32) 84) (headerStep (k 1) (c 29) (k 0) 84)),
   ("constructor header has another member",
      replace (headerStep (k 1) (c 29) (c 32) 84) (headerStep (k 1) (c 32) (c 32) 84)),
   ("constructor address absorbs another root",
      replace (rootStep 84 92) { rootStep 84 92 with
        message := (rootStep 84 92).message.set 8 (c 67) }),
   ("constructor address is read at the former slot",
      replace (addressRead 35 92) (addressRead 5 92)),
   ("former slot read drops the kind column",
      replace (Judgment.Normal.record 4 7 5 24) (need 4 7 (c 5 :: c 7 :: (List.range' 7 22).map c))),
   ("provider message swaps the two slots",
      replace ctorOwner.provider { ctorOwner.provider with message := [c 5, c 35, c 32] }),
   ("provider message drops the ordinal",
      replace ctorOwner.provider { ctorOwner.provider with message := [c 35, c 5, k 0] }),
   ("provider multiplicity changed",
      replace ctorOwner.provider { ctorOwner.provider with count := .neg (c 103) }),
   ("ordinal low limb lookup removed", fun a =>
      { a with interactions := a.interactions.erase (need 4 0 [c 33]) }),
   ("member high limb lookup removed", fun a =>
      { a with interactions := a.interactions.erase (need 4 124 [c 31]) }),
   ("AIR renumbered", fun a => { a with id := 225 })]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless (key.circuit.airs[ctorOwner.air]?).any ctorOwner.matches do
    throw (IO.userError "Constructor-owner layout mismatch in AIR 226")
  unless checkInventory key do
    throw (IO.userError "Constructor-owner routing mismatch on bus 86")
  unless providers key == [(226, 36)] do
    throw (IO.userError s!"Unexpected providers of bus 86: {providers key}")
  let some a := key.circuit.airs[226]? | throw (IO.userError "Missing AIR 226")
  unless a.interactions[36]? == some ctorOwner.provider do
    throw (IO.userError "Register 36 of AIR 226 is not the constructor-owner provider")
  for (label, edit) in mutations do
    rejectMutation key 226 label edit
  rejectMutation key 233 "second provider in AIR 233" fun a =>
    { a with interactions := a.interactions ++ [⟨86, [c 79, c 13, c 76], .neg (c 4), 0⟩] }
  rejectMutation key 239 "provider of AIR 226 copied to AIR 239" fun a =>
    { a with interactions := a.interactions ++ [ctorOwner.provider] }
  rejectMutation key 239 "request with a count that is not a bit" fun a =>
    { a with interactions := a.interactions.map fun it =>
        if it == need 58 86 [c 117, c 83, c 114] then { it with count := k 2 } else it }
  -- The inventory does not depend on the other members of AIR 226.
  let other ← mutate key 226 "polynomial of apps-nil removed" fun a =>
    { a with zeros := a.zeros.erase (on 2 (c 15)) }
  unless checkInventory other do
    throw (IO.userError "Constructor-owner inventory rejected an edit of another member")
  IO.println "Matched the constructor-owner provider at AIR 226, register 36, the only provider of bus 86"
  IO.println s!"Rejected {mutations.length + 3} altered layouts and accepted one unrelated edit"

end VLean.K.Slot.CtorPositions
