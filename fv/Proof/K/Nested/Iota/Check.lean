import Proof.K.Nested.Iota
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl
open LevelNorm (Member Split need on eq)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def rejectMutation (key : OracleCircuit) (accepts : OracleCircuit → Bool) (index : Nat)
    (label : String) (edit : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let altered := edit original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  if accepts { key with circuit := { key.circuit with airs := key.circuit.airs.set index altered } } then
    throw (IO.userError s!"Nested iota inventory accepted mutation ({label})")

private def drop (z : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase z }

private def unask (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase it }

private def swap (it other : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == it then other else i }

/-- Remove the recomposition of a range check from its limbs. -/
private def unchecked (s : Split) (a : Air) : Air :=
  drop (.mul s.gate (.sub s.value (.add (c s.low) (.mul (c s.high) (k 65536))))) a

/-- Match all 26 providers and the shared layouts on the candidate key, then
reject broken rows. Every rule has a mutation of a guard or premise that its
proof uses. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (bus, members) in buses do
    for m in members do
      unless (key.circuit.airs[m.air]?).any m.matches do
        throw (IO.userError s!"Nested iota layout mismatch on bus {bus}, AIR {m.air}, selector {m.selector}")
  unless checkInventory key do throw (IO.userError "Nested iota routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      Compare.checkHelpers key && checkHelpers key do
    throw (IO.userError "Nested iota store or helper layout mismatch")
  unless Header.checkInventory key && View.checkInventory key && Slot.checkOwner key do
    throw (IO.userError "Nested iota header or view layout mismatch")
  let mutations : List (Member × String × (Air → Air)) := [
    (allNil, "an unlisted NpIotaAll provider", fun a =>
      { a with interactions := a.interactions ++ [{ allNil.provider with count := .neg (c 454) }] }),
    (firePlain, "a plain mode at an unchecked target", unchecked
      ⟨c 0, (k (-1) +ₑ c 70) +ₑ (c 152 *ₑ k (-1)), 164, 165⟩),
    (fireNested, "a nested mode at an unchecked target", unchecked
      ⟨c 1, (c 102 *ₑ k (-1)) +ₑ c 226, 244, 245⟩),
    (fireNested, "nested parameters which are not lowered",
      unask (need 1 175 [k 4, c 176, k 0, k 0, c 80, c 167, c 160, c 182])),
    (fireNested, "nested levels of another constant", drop (eq 1 154 (c 238))),
    (fireShort, "a missing major at an unchecked length", unchecked
      ⟨c 2, ((k (-1) +ₑ c 113) +ₑ c 126) +ₑ (c 132 *ₑ k (-1)), 185, 186⟩),
    (fireNoPi, "a missing major at a Pi", drop (on 3 (c 182))),
    (fireNoHead, "a missing container at a constant", drop (on 4 (c 207))),
    (frame, "a frame whose head is not a variable", drop (on 5 (c 53))),
    (frame, "a frame whose motive is not a sort", drop (eq 5 107 (k 2))),
    (frame, "a frame with an unchecked motive index", unchecked
      ⟨c 5, ((c 179 *ₑ k (-1)) +ₑ c 182) +ₑ c 192, 252, 253⟩),
    (minorsNil, "minor premises before the first binder", drop (on 6 (c 46))),
    (minorsHit, "a minor premise with another head", drop (eq 7 110 (c 117))),
    (minorsHit, "a minor premise at an unchecked position", unchecked
      ⟨c 7, (k (-1) +ₑ (c 120 *ₑ k (-1))) +ₑ c 133, 164, 165⟩),
    (minorsHit, "a minor premise recorded as another variable", drop (eq 7 138 (c 133))),
    (minorsBefore, "a skipped binder after the motive", unchecked
      ⟨c 8, c 113 +ₑ (c 126 *ₑ k (-1)), 148, 149⟩),
    (minorsIndex, "a skipped minor premise", drop (on 19 (c 127))),
    (minorsOther, "a skipped variable head", drop (on 9 (c 145))),
    (partsOf, "parts of another minor premise", drop (eq 10 354 (c 349))),
    (partsOf, "parts without the lift of the fields", unask
      (need 10 175 [k 3, c 215 +ₑ (c 349 *ₑ k (-1)), k 0, k 0, c 134, c 282, c 148, c 141])),
    (partsOf, "indices lifted at another cutoff", swap
      (need 10 175 [k 5, c 316, c 215 +ₑ (c 349 *ₑ k (-1)), c 325, c 134, c 282, c 272, c 247])
      (need 10 175 [k 5, c 316, c 215 +ₑ (c 349 *ₑ k (-1)), k 0, c 134, c 282, c 272, c 247])),
    (partsOf, "levels of another major premise", drop (eq 10 310 (c 419))),
    (partsPlain, "plain levels which are not the parameters", unask (need 11 48 [c 246, c 181])),
    (partsPlain, "plain levels at another arity", drop (eq 11 250 (c 45))),
    (partsPlain, "plain parameters which are not the prefix", unask (need 11 205 [c 261, c 214])),
    (partsPlain, "more parameters than the prefix", unchecked
      ⟨c 11, (c 86 *ₑ k (-1)) +ₑ c 214, 323, 324⟩),
    (partsPlain, "plain indices of another number", drop (eq 11 234 (c 252))),
    (partsNested, "nested parts without the firing mode",
      unask (need 12 385 [c 48, c 154, c 268, k 1, c 246, c 261])),
    (partsNested, "nested parameters of another number", drop (eq 12 265 (c 86))),
    (partsNested, "fewer levels than the constructor has", unchecked
      ⟨c 12, (c 45 *ₑ k (-1)) +ₑ c 250, 323, 324⟩),
    (lvlNil, "a level comparison stopped early", drop (eq 13 49 (c 69))),
    (lvlCons, "a level comparison without its entries", unask (need 14 219 [c 45, c 61])),
    (annLevels, "an annotation leaf without its comparison", unask (need 15 219 [c 67, c 52])),
    (annUnary, "a unary annotation without its role", unask (need 16 247 [c 54, c 70, c 81, k 1])),
    (annUnary, "a unary annotation at an unchecked height", unchecked
      ⟨c 16, (k (-1) +ₑ c 73) +ₑ (c 76 *ₑ k (-1)), 102, 103⟩),
    (annUnary, "a unary annotation with two levels", drop (eq 16 100 (k 1))),
    (annBinary, "a binary annotation at the unary role", swap (need 17 247 [c 54, c 79, c 90, k 2])
      (need 17 247 [c 54, c 79, c 90, k 1])),
    (annBinary, "a binary annotation which compares its other argument", drop (eq 17 73 (c 45))),
    (annNil, "an annotation list stopped early", drop (eq 18 63 (c 69))),
    (annCons, "an annotation list without its entries",
      unask (need 19 391 [c 70, c 84, c 87, c 45, c 61])),
    (ruleLevels, "a rule without its field comparison", unask (need 20 390 [c 48, c 108, c 94, c 101, k 0])),
    (ruleLevels, "a rule with other indices in its two readings", swap
      (need 20 389 [c 48, c 108, c 140, c 120, c 101, c 123, c 152, c 133])
      (need 20 389 [c 48, c 108, c 140, c 120, c 101, c 94, c 152, c 133])),
    (ruleAnn, "an annotated rule at a nested mode", unask (need 21 385 [c 48, c 120, c 241, k 0, k 0, k 0])),
    (ruleAnn, "an annotated rule without its parameter comparison",
      unask (need 21 392 [c 48, c 120, c 244, c 225, k 0])),
    (allStep, "a skipped rule", unask (need 23 393 [c 45, c 52, c 58, c 55])),
    (allNext, "a recursor left before its last rule", drop (eq 24 67 (c 73))),
    (allNext, "a skipped recursor", unask (need 24 394 [c 45, c 55, c 76, c 67]))]
  for (m, label, edit) in mutations do rejectMutation key checkInventory m.air label edit
  let shared : List (Member × String × (Air → Air)) := [
    (levelParamsNil, "level parameters of a nonempty array", drop (on 2 (c 16))),
    (levelParamsSnoc, "a level parameter with another index",
      drop (eq 3 23 ((k (-1) +ₑ c 18) +ₑ c 32))),
    (levelParamsSnoc, "level parameters without their prefix", unask (need 3 48 [c 12, c 18]))]
  for (m, label, edit) in shared do rejectMutation key checkLevelParams m.air label edit
  let providers := buses.flatMap (·.2)
  let covered := mutations.map fun (m, _) => (m.air, m.selector)
  for m in providers do
    unless covered.contains (m.air, m.selector) do
      throw (IO.userError s!"No mutation for selector {m.selector} of AIR {m.air}")
  IO.println <| s!"Matched {providers.length} nested iota providers and rejected " ++
    s!"{mutations.length + shared.length} mutations"

end VLean.K.Nested.Iota
