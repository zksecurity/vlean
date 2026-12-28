import Proof.K.Nested.Recursor
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl
open LevelNorm (eq need on)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `HelperChecks` as one computable check. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Levels.checkAir key && Arrays.checkGet key && Judgment.Stuck.checkConcat key &&
    Spine.checkInventory key && Tele.checkStrip key && Tele.checkStripL key && Tele.checkOpen key &&
    Shift.checkOne key && Tele.checkBvarSeq key && Close.checkMap key && Lift.checkLift key &&
    Close.checkPre key && Close.checkAbs key && Lift.checkRange key && Occur.checkLBB key &&
    Occur.checkNoFv key && Nested.Levels.checkLConcat key && Occur.checkLvIn key &&
    Occur.checkLvInA key && Occur.checkLpIn key && Tables.checkInventory key

theorem helperChecks_of_check {key : OracleCircuit} (checked : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨levels, get, concat, spine, strip, stripLams, opened, one, bvarSeq, map, lift, prefixed, abs,
    range, bound, noFvar, levelConcat, levelIn, levelsIn, levelRange, tables⟩ := checked
  exact ⟨levels, get, concat, spine, strip, stripLams, opened, one, bvarSeq, map, lift, prefixed, abs,
    range, bound, noFvar, levelConcat, levelIn, levelsIn, levelRange, tables⟩

/-- The key with one AIR edited must fail the inventory. -/
private def reject (key : OracleCircuit) (index : Nat) (label : String) (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == index then altered else a
  if checkInventory { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Recursor inventory accepted mutation ({label})")

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase i }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

/-- One altered or missing condition for each check that a clause depends on. -/
private def mutations : List (LevelNorm.Member × String × (Air → Air)) :=
  let outside := recRow 0 .outside true
  let outsideAt := recRow 1 .outside false
  let member := recRow 4 .members true
  let fields := recRow 8 .fields true
  let rule := ruleRow 19 true
  let ruleAt := ruleRow 20 false
  let ty := recTy
  [(outside, "the target of an outside class", dropZero (eq 0 216 (c 122))),
    (outside, "one id for both types", dropZero (eq 0 219 (c 110))),
    (outside, "sort of the stored type", dropZero (eq 0 175 (k 2))),
    (outside, "prefix length", dropZero (eq 0 158 (c 137 +ₑ c 146))),
    (outside, "rule count", dropZero (eq 0 186 (c 83))),
    (outside, "generated type", dropRead (need 0 365 [c 27, c 95, c 92, c 110])),
    (outside, "universe names of the generated type", dropRead (need 0 190 [c 110, k 0, c 125 +ₑ c 152])),
    (outside, "universe range without the motive", swapRead (need 0 190 [c 110, k 0, c 125 +ₑ c 152])
      (need 0 190 [c 110, k 0, c 152])),
    (outside, "typing at another bundle", swapRead (need 0 253 [c 27, c 95, k 3, c 98, k 0, c 110, c 101])
      (need 0 253 [c 27, c 95, k 2, c 98, k 0, c 110, c 101])),
    (outside, "comparison of a type with itself",
      swapRead (need 0 267 [c 27, c 95, k 3, k 0, c 219, c 110])
        (need 0 267 [c 27, c 95, k 3, k 0, c 110, c 110])),
    (outside, "shapes below the rule count", swapRead (need 0 376 [c 27, c 95, c 189, c 186])
      (need 0 376 [c 27, c 95, c 189, k 0])),
    (outsideAt, "stream comparison of the types", dropRead (need 1 379 [c 27, c 95, c 189])),
    (member, "block of several members", dropZero (on 4 (c 232))),
    (fields, "fields of the only constructor", dropZero (on 8 (c 259))),
    (fields, "entry of the only constructor",
      dropRead (need 8 233 [c 27, c 95, c 92, k 0, c 186, c 183])),
    (shapeStep, "constructor of the class", dropRead (need 11 233 [c 27, c 61, c 34, c 82, c 37, c 91])),
    (keysStep, "distinct constructor ids", dropZero (on 13 (c 136))),
    (nestedPlain, "class of a member", dropZero (on 14 (c 152))),
    (nestedAux, "class outside the block", dropZero (on 15 (c 103))),
    (nestedAux, "levels of the major premise", dropZero (eq 15 201 (c 97))),
    (nestedAux, "arguments of the major premise", dropRead (need 15 60 [c 213, c 50, c 27])),
    (ty, "open depth without the major premise",
      swapRead (need 16 380 [c 27, c 37, c 135, (k 1 +ₑ c 104) +ₑ c 129])
        (need 16 380 [c 27, c 37, c 135, c 104 +ₑ c 129])),
    (domStep, "stream depth of a domain", swapRead (need 18 268 [c 27, c 37, k 4, c 169, c 117, c 187, c 196])
      (need 18 268 [c 27, c 37, k 4, c 169, k 0, c 187, c 196])),
    (rule, "one id for both right-hand sides", dropZero (eq 19 274 (c 154))),
    (rule, "generated right-hand side", dropRead (need 19 368 [c 108, c 142, c 115, c 236, c 82, c 154])),
    (rule, "resolution from the first binder",
      swapRead (need 19 382 [c 108, c 142, c 248, c 236, c 260, k 0])
        (need 19 382 [c 108, c 142, c 248, c 236, c 260, k 1])),
    (rule, "keys against every earlier rule", swapRead (need 19 377 [c 108, c 142, c 248, c 236, c 236])
      (need 19 377 [c 108, c 142, c 248, c 236, k 0])),
    (ruleAt, "agreement of the right-hand sides", dropRead (need 20 381 [c 108, c 142, c 248, c 236])),
    (agree, "stream comparison of the terms", dropRead (need 22 268 [c 27, c 58, k 4, c 79, k 0, c 143, c 61])),
    (resNil, "end of the binder array", dropZero (eq 21 50 (c 40))),
    (resStep, "view of the resolution", swapRead (need 3 399 [c 13, c 20, k 2, c 4])
      (need 3 399 [c 13, c 20, k 3, c 4])),
    (stepNext, "every rule of a finished recursor", dropZero (eq 25 49 (c 55))),
    (stepNext, "check of a finished recursor", dropRead (need 25 374 [c 27, c 37, c 58])),
    (done, "loop closed at the recursor count", swapRead (need 26 383 [c 27, c 34, c 58, k 0])
      (need 26 383 [c 27, c 34, c 40, k 0]))]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  let members := buses.flatMap (·.2)
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Recursor layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do throw (IO.userError "Recursor bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      checkHelpers key && Typing.checkInventory key do
    throw (IO.userError "Recursor store, helper or typing layout mismatch")
  for (m, label, edit) in mutations do
    reject key m.air label edit
  -- Every listed polynomial and request of every rule is needed for its match.
  let mut dropped := 0
  for m in members do
    let some air := key.circuit.airs[m.air]? | throw (IO.userError s!"Missing AIR {m.air}")
    let edits := m.zeros.map dropZero ++ m.reads.map dropRead
    for edit in edits do
      if m.matches (edit air) then
        throw (IO.userError s!"Rule at AIR {m.air}, selector {m.selector} matched without one of its conditions")
      dropped := dropped + 1
  for (bus, rows) in buses do
    for m in rows.take 1 do
      reject key m.air s!"unlisted provider on bus {bus}" fun a =>
        { a with interactions := a.interactions ++ [{ m.provider with count := .neg (c 0) }] }
  IO.println <| s!"Matched {members.length} recursor providers, checked the store, helper and typing " ++
    s!"layouts, and rejected {mutations.length} mutations, {dropped} single omissions and " ++
    s!"{buses.length} unlisted providers"

end VLean.K.Nested.Recursor
