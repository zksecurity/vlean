import Proof.K.Nested.Compare
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl
open LevelNorm (need on eq Split)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def rejectMutation (key : OracleCircuit) (index : Nat) (label : String)
    (edit : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let altered := edit original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  let mutated := { key with circuit := { key.circuit with airs := key.circuit.airs.set index altered } }
  if checkInventory mutated then
    throw (IO.userError s!"Nested comparison inventory accepted mutation ({label})")

private def drop (z : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase z }

private def unask (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase it }

private def swap (it other : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == it then other else i }

/-- Remove the recomposition of a range check from its limbs. -/
private def unchecked (s : Split) (a : Air) : Air :=
  drop (.mul s.gate (.sub s.value (.add (c s.low) (.mul (c s.high) (k 65536))))) a

/-- Match all 21 providers and the helper inventories on the candidate key,
then reject one broken row for each guard that a proof uses. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (bus, members) in buses do
    for m in members do
      unless (key.circuit.airs[m.air]?).any m.matches do
        throw (IO.userError s!"Nested comparison layout mismatch on bus {bus}, AIR {m.air}, selector {m.selector}")
  unless checkInventory key do throw (IO.userError "Nested comparison routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      checkHelpers key do
    throw (IO.userError "Nested comparison store or helper layout mismatch")
  let lamRest (depth : Swirl.Expr) := need 54 269 [c 77, c 105, c 74, c 134, .add (k (-1)) (c 146),
    depth, c 124, c 56, c 84, c 65, c 93]
  let teleRest (depth : Swirl.Expr) := need 39 264 [c 77, c 105, c 74, c 140, .add (k (-1)) (c 108),
    depth, c 127, c 175, c 84, c 184, c 93]
  let mutations : List (Nat × String × (Air → Air)) := [
    (253, "an unlisted NpCmp provider", fun a =>
      { a with interactions := a.interactions ++ [{ cmpScalar.provider with count := .neg (c 200) }] }),
    (253, "a comparison without its scalar premise", unask (need 16 265 [c 25, c 35, c 22, c 44, c 47, c 56])),
    (243, "a Pi comparison opened over a nonempty array", drop (on 38 (c 118))),
    (243, "a Pi comparison at zero fuel", unchecked (positive 38 108 142)),
    (243, "a telescope request at an unchecked height", unchecked (below 39 134 140 213)),
    (243, "a telescope opened at an unchanged depth", swap (teleRest (.add (k 1) (c 102))) (teleRest (c 102))),
    (243, "a telescope without its domain comparison",
      unask (need 39 263 [c 77, c 105, c 74, c 137, c 108, c 102, c 143, c 166])),
    (243, "a telescope stopped at two Pis", drop (on 40 (c 201))),
    (243, "a wrapper with an unchecked body index", drop (eq 42 70 (k 1))),
    (243, "a wrapper around a non-rigid type",
      unask (need 42 258 [c 86, c 135, stage 65 193, c 193, c 230])),
    (243, "a reversed wrapper read above its stage", unchecked (early 43 65 193 166 278)),
    (243, "a wrapped alias with universe arguments", drop (on 44 (c 222))),
    (243, "a wrapped alias without its stored definition",
      unask (need 45 243 [c 129, c 187, c 89, c 65, k 0, c 99, c 136])),
    (243, "an alias stored at another arity",
      swap (need 46 243 [c 59, c 108, c 114, c 66, k 0, c 99, c 126])
        (need 46 243 [c 59, c 108, c 114, c 66, k 1, c 99, c 126])),
    (243, "an alias whose type is not a sort", drop (eq 47 100 (k 2))),
    (243, "a head comparison without a non-proof head", unask (need 48 261 [c 59, c 66, c 56, c 90, k 1])),
    (243, "a head comparison with two proof heads",
      swap (need 49 261 [c 59, c 66, c 56, c 99, k 1]) (need 49 261 [c 59, c 66, c 56, c 99, k 0])),
    (243, "a sort shape at a false level comparison",
      swap (need 50 214 [c 56, c 63, k 2]) (need 50 214 [c 56, c 63, k 1])),
    (243, "a Pi shape without its codomain", unask (need 51 266 [c 74, c 83])),
    (252, "reflexivity at two identifiers", swap lsRefl.provider { lsRefl.provider with message := [c 17, c 18] }),
    (252, "a comparison above the fuel limit", unchecked (limited 14 33 57)),
    (243, "a stream comparison without its term comparison",
      unask (need 52 267 [c 59, c 69, c 56, c 66, c 75, c 84])),
    (243, "a lambda telescope above the limit", unchecked (limited 53 78 144)),
    (243, "a lambda telescope opened at an unchanged depth",
      swap (lamRest (.add (k 1) (c 102))) (lamRest (c 102))),
    (243, "a lambda telescope stopped at two lambdas", drop (on 55 (c 193))),
    (243, "a lambda telescope with untyped bodies",
      unask (need 55 253 [c 59, c 78, c 56, c 107, .add (k 1) (c 75), c 66, c 160])),
    (243, "a lambda telescope typed at an unchecked height", unchecked (below 55 104 107 187))]
  for (air, label, edit) in mutations do rejectMutation key air label edit
  IO.println s!"Matched {(buses.map (·.2.length)).sum} nested comparison providers and rejected {mutations.length} mutations"

end VLean.K.Nested.Compare
