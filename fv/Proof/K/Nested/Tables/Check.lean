import Proof.K.Nested.Tables
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `HelperChecks` as one computable check. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Levels.checkAir key && Arrays.checkGet key && Judgment.Stuck.checkConcat key &&
    ArrayOps.checkReverse key && Tele.checkStrip key && Tele.checkBvarSeq key &&
    Lift.checkLift key && Lift.checkInstLift key && Occur.checkLBB key && Occur.checkNoFv key &&
    Nested.Levels.checkLConcat key && Occur.checkLvIn key && Occur.checkLvInA key &&
    Occur.checkLpIn key

theorem helperChecks_of_check {key : OracleCircuit} (checked : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨levels, get, concat, reverse, strip, bvarSeq, lift, instLift, bound, noFvar, levelConcat,
    levelIn, levelsIn, levelRange⟩ := checked
  exact ⟨levels, get, concat, reverse, strip, bvarSeq, lift, instLift, bound, noFvar, levelConcat,
    levelIn, levelsIn, levelRange⟩

private def rejectMutation (key : OracleCircuit) (member : LevelNorm.Member) (label : String)
    (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[member.air]? | throw (IO.userError s!"Missing AIR {member.air}")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {member.air} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == member.air then altered else a
  if checkInventory { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Table inventory accepted mutation ({label})")

private def dropRequest (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase it }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  let members := buses.flatMap (·.2)
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Table layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Table bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      checkHelpers key && View.checkInventory key && Slot.checkOwner key do
    throw (IO.userError "Table store, helper or view layout mismatch")
  let mutations : List (LevelNorm.Member × String × (Air → Air)) :=
    [(tablesStruct, "missing member entry", dropRequest (LevelNorm.need 26 226
        [c 45, c 97, c 226, c 161, c 158, c 155, c 185, c 194])),
      (tablesStruct, "missing single constructor test", dropZero (LevelNorm.eq 26 155 (k 1))),
      (tablesStruct, "missing zero index test", dropZero (LevelNorm.on 26 (c 158))),
      (tablesStruct, "missing table entry", dropRequest (LevelNorm.need 26 236
        [c 45, c 97, c 152, c 226, c 55, c 52])),
      (tablesSkipIndex, "missing nonzero index test", dropZero (LevelNorm.on 27 (c 109))),
      (tablesSkipCtors, "missing constructor count test", dropZero (LevelNorm.on 28 (c 109))),
      (bodiesStep, "missing body entry", dropRequest (LevelNorm.need 29 237
        [c 63, c 88, c 153, c 91, c 54])),
      (bodiesStep, "missing field index in projection", dropZero (LevelNorm.eq 29 114 (c 91))),
      (bodiesNil, "missing field count entry", dropRequest (LevelNorm.need 30 236
        [c 45, c 76, c 118, c 82, c 52, c 79])),
      (proj, "missing view level bound", dropZero (LevelNorm.on 31
        ((k 2 +ₑ (c 139 *ₑ k (-1))) -ₑ (c 151 +ₑ (c 152 *ₑ k 65536))))),
      (bodiesStep, "missing positive count bound", dropZero (LevelNorm.on 29
        ((k (-1) +ₑ c 94) -ₑ (c 170 +ₑ (c 171 *ₑ k 65536))))),
      (proj, "missing former lookup", dropRequest (LevelNorm.need 31 240
        [c 48, c 79, c 139, c 88, c 45, c 142])),
      (bodyStep, "missing free variable check", dropRequest (LevelNorm.need 33 195 [c 52])),
      (bodyStep, "missing level range check", dropRequest (LevelNorm.need 33 190
        [c 52, c 70, (c 70 +ₑ c 97)])),
      (bodyStep, "missing bound variable check", dropRequest (LevelNorm.need 33 194
        [c 52, (k 1 +ₑ c 82)])),
      (resConst, "missing constant lookup", dropRequest (LevelNorm.need 36 240
        [c 48, c 64, c 70, c 57, c 45, c 73])),
      (resApp, "missing argument check", dropRequest (LevelNorm.need 20 399
        [c 40, c 56, c 59, c 31])),
      (resNat, "missing literal tag", dropZero (LevelNorm.eq 40 53 (k 9))),
      (allStep, "missing projection request", dropRequest (LevelNorm.need 43 397
        [c 45, c 52, c 55])),
      (done, "unlisted provider", fun a =>
        { a with interactions := a.interactions ++ [{ done.provider with count := .neg (c 454) }] }),
      (done, "shifted table count", fun a =>
        { a with interactions := a.interactions.map fun it =>
            if it == LevelNorm.need 44 401 [c 45, c 52, c 85] then
              LevelNorm.need 44 401 [c 45, c 52, c 82] else it })]
  for (m, label, edit) in mutations do
    rejectMutation key m label edit
  IO.println <| s!"Matched {members.length} table providers, checked the store, helper and view " ++
    s!"layouts, and rejected {mutations.length} mutations"

end VLean.K.Nested.Tables
