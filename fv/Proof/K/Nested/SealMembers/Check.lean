import Proof.K.Nested.SealMembers
import Proof.K.CandidateSlots

/-! Computable forms of the layout premises, and their evaluation on the
candidate key. `checkConcrete` also alters the key, one condition at a time,
and each altered key must fail. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl
open LevelNorm (eq need on)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- `HelperChecks` as one computable check. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Arrays.checkGet key && Judgment.Stuck.checkConcat key && Spine.checkInventory key &&
    Judgment.Projection.checkTail key && Tele.checkStrip key && Tele.checkPiAll key &&
    Tele.checkOpen key && Shift.checkOne key && Tele.checkBvarSeq key && Tele.checkDrop key &&
    ArrayOps.checkTake key && Occur.checkMent key && Occur.checkPiDomMent key

theorem helperChecks_of_check {key : OracleCircuit} (checked : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨get, concat, spine, tail, strip, piAll, opened, one, bvarSeq, drop, take, mention, piMention⟩ :=
    checked
  exact ⟨get, concat, spine, tail, strip, piAll, opened, one, bvarSeq, drop, take, mention, piMention⟩

/-- `HeaderChecks` as one computable check. -/
def checkHeader (key : OracleCircuit) : Bool :=
  Header.checkInventory key && (key.circuit.airs[242]?).any (Header.contains hdrLevels) &&
    checkLevelParams key

theorem headerChecks_of_check {key : OracleCircuit} (checked : checkHeader key = true) :
    HeaderChecks key := by
  simp only [checkHeader, Bool.and_eq_true, and_assoc] at checked
  exact ⟨checked.1, checked.2.1, checked.2.2⟩

/-- `Inventories` from the computable checks and the judgment inventory. -/
theorem inventories_of_checks {key : OracleCircuit} (judgment : Judgment.Inventory key)
    (typing : Typing.checkInventory key = true) (norm : Normal.checkInventory key = true)
    (external : Normal.checkExternal key = true) (members : checkInventory key = true)
    (helpers : checkHelpers key = true) (indMember : Occur.checkIndMember key = true)
    (header : checkHeader key = true) : Inventories key :=
  ⟨judgment, Typing.checks_of_test typing, norm, external, members, helperChecks_of_check helpers,
    indMember, headerChecks_of_check header⟩

/-- The key with one AIR edited must fail the check. -/
private def reject (check : OracleCircuit → Bool) (key : OracleCircuit) (index : Nat) (label : String)
    (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == index then altered else a
  if check { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Seal member inventory accepted mutation ({label})")

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase i }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

/-- Remove the lookups of the low limb of a range check. -/
private def dropRange (s : LevelNorm.Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun i => !i.message.contains (c s.low) }

/-- A provider with another message, as a rule with a weaker request pattern gives. -/
private def swapMessage (m : LevelNorm.Member) (message : List Swirl.Expr) : Air → Air :=
  swapRead m.provider { m.provider with message }

/-- One altered or missing condition for each check that a clause depends on. -/
private def mutations : List (LevelNorm.Member × String × (Air → Air)) :=
  [(memberOk, "sort at the end of the former's telescope", dropZero (eq 18 353 (k 2))),
    (memberOk, "telescope without the indices",
      swapRead (need 18 201 [c 368, c 166 +ₑ c 172, c 345, c 352]) (need 18 201 [c 368, c 172, c 345, c 352])),
    (memberOk, "the member as head of the major premise", dropZero (eq 18 129 (c 295))),
    (memberOk, "shifted levels of the major premise", dropZero (eq 18 130 (c 289))),
    (memberOk, "major premise below the recursor prefix",
      swapRead (need 18 105 [c 261, c 166 +ₑ c 276, c 102]) (need 18 105 [c 261, c 276, c 102])),
    (memberOk, "parameters of the major premise", dropRead (need 18 205 [c 136, c 166 +ₑ c 276])),
    (memberOk, "number of leading parameters", dropZero (eq 18 140 (c 172))),
    (memberOk, "former typed at another bundle",
      swapRead (need 18 253 [c 56, c 77, k 0, c 386, k 0, c 377, c 389])
        (need 18 253 [c 56, c 77, k 1, c 386, k 0, c 377, c 389])),
    (memberOk, "type of the former is a sort", dropZero (eq 18 390 (k 2))),
    (memberOk, "result sort of the block", dropZero (eq 18 328 (c 319))),
    (memberOk, "opening at the certificate's parameters",
      dropRead (need 18 202 [c 377, c 172, k 0, c 199, c 190])),
    (memberOk, "every index of the member", swapRead (need 18 404 [c 56, c 77, c 342, c 166])
      (need 18 404 [c 56, c 77, c 342, k 0])),
    (idxStep, "type of the opened index", dropZero (eq 20 69 (c 75))),
    (idxStep, "sort of an index type", dropZero (eq 20 91 (k 2))),
    (idxStep, "position of the index", swapRead (need 20 8 [c 184, c 84 +ₑ c 123, c 66])
      (need 20 8 [c 184, c 84, c 66])),
    (idxStep, "the indices before", dropRead (need 20 404 [c 56, c 63, c 181, c 84])),
    (ctorOk, "head of the constructor's result", dropZero (eq 21 140 (c 328))),
    (ctorOk, "unshifted levels of the result", dropZero (eq 21 141 (c 154))),
    (ctorOk, "type of the constructor is a sort", dropZero (eq 21 430 (k 2))),
    (ctorOk, "number of arguments of the stripped result", dropZero (eq 21 363 (c 198 +ₑ c 204))),
    (ctorOk, "number of arguments of the opened result", dropZero (eq 21 226 (c 198 +ₑ c 204))),
    (ctorOk, "parameters of the result", dropRead (need 21 205 [c 391, c 195 +ₑ c 204])),
    (ctorOk, "one opening for the former and the constructor",
      dropRead (need 21 202 [c 417, c 204, k 0, c 245, c 270])),
    (ctorOk, "fields opened after the parameters",
      swapRead (need 21 202 [c 261, c 195, c 204, c 279, c 252])
        (need 21 202 [c 261, c 195, k 0, c 279, c 252])),
    (ctorOk, "opened parameters of the result", dropRead (need 21 197 [c 222, c 204, c 245])),
    (ctorOk, "sorts of the fields",
      dropRead (need 21 293 [c 56, c 119, k 1, c 160, c 169, c 352, c 204, c 279, c 238, k 0])),
    (flagNil, "scan closed before the last member", swapMessage flagNil [c 56, c 63, k 0, k 0, k 0]),
    (flagHit, "mention found", swapRead (need 23 184 [c 87, c 56, k 1]) (need 23 184 [c 87, c 56, k 0])),
    (flagMiss, "constructor without a mention", dropRead (need 24 184 [c 90, c 59, k 0])),
    (flagNext, "next member after the last constructor",
      swapMessage flagNext [c 59, c 66, c 99, k 0, c 56]),
    (membersStep, "check of the member", dropRead (need 27 403 [c 56, c 63, c 66])),
    (membersStep, "check of another member", swapRead (need 27 403 [c 56, c 63, c 66])
      (need 27 403 [c 56, c 63, k 0])),
    (ctorsStep, "check of the constructor", dropRead (need 2 405 [c 27, c 34, c 40, c 37])),
    (ctorsNext, "all constructors of the member", swapRead (need 29 415 [c 56, c 63, c 96, c 66])
      (need 29 415 [c 56, c 63, c 96, k 0]))]

/-- Altered conditions of the header row and of the parameter lists. -/
private def headerMutations : List (Nat × String × (Air → Air)) :=
  [(242, "number of plain levels", dropZero (eq 0 94 (c 136))),
    (242, "number of shifted levels", dropZero (eq 0 193 (c 136))),
    (242, "start of the plain levels", swapRead (need 0 48 [c 90, k 0]) (need 0 48 [c 90, k 1])),
    (242, "start of the shifted levels", swapRead (need 0 48 [c 189, c 102]) (need 0 48 [c 189, k 0])),
    (242, "comparison of the sort with zero", dropRead (need 0 214 [c 195, c 209, c 77])),
    (242, "the level zero", dropZero (on 0 (c 210))),
    (242, "result of the comparison", dropZero (eq 0 96 (c 220))),
    (220, "consecutive parameters", dropZero (eq 3 23 ((k (-1) +ₑ c 18) +ₑ c 32))),
    (220, "parameters as entries", dropZero (eq 3 22 (k 1))),
    (220, "parameters before the last", dropRead (need 3 48 [c 12, c 18]))]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  let members := buses.flatMap (·.2)
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Seal member layout mismatch at AIR {m.air}, selector {m.selector}")
  for (label, matched) in [("bus routing", checkInventory key), ("helper", checkHelpers key),
      ("header", checkHeader key), ("membership", Occur.checkIndMember key),
      ("typing", Typing.checkInventory key), ("normalization", Normal.checkInventory key),
      ("normalization helper", Normal.checkExternal key), ("store", Stores.checkInventory key),
      ("expression", Expressions.checkInventory key), ("array", Arrays.checkInventory key)] do
    unless matched do throw (IO.userError s!"Seal member {label} layout mismatch")
  for (m, label, edit) in mutations do
    reject checkInventory key m.air label edit
  for (air, label, edit) in headerMutations do
    reject checkHeader key air label edit
  -- Every listed polynomial, request and range check of every rule is needed for its match.
  let mut dropped := 0
  for m in members ++ levelParamsMembers do
    let some air := key.circuit.airs[m.air]? | throw (IO.userError s!"Missing AIR {m.air}")
    let edits := m.zeros.map dropZero ++ m.reads.map dropRead ++ m.splits.map dropRange
    for edit in edits do
      if m.matches (edit air) then
        throw (IO.userError s!"Rule at AIR {m.air}, selector {m.selector} matched without one of its conditions")
      dropped := dropped + 1
  for (bus, rows) in buses do
    for m in rows.take 1 do
      reject checkInventory key m.air s!"unlisted provider on bus {bus}" fun a =>
        { a with interactions := a.interactions ++ [{ m.provider with count := .neg (c 0) }] }
  reject checkHeader key levelParamsNil.air "unlisted provider on bus 48" fun a =>
    { a with interactions := a.interactions ++ [{ levelParamsNil.provider with count := .neg (c 0) }] }
  IO.println <| s!"Matched {members.length} seal member providers, checked the helper, header, typing and " ++
    s!"store layouts, and rejected {mutations.length + headerMutations.length} mutations, " ++
    s!"{dropped} single omissions and {buses.length + 1} unlisted providers"

end VLean.K.Nested.SealMembers
