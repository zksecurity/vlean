import Proof.K.Nested.Generator
import Proof.K.CandidateSlots

/-! The layouts of the generator family on a concrete key, with mutation
controls. A control changes one interaction, constraint or range check of one
AIR, and the family's inventory must reject the changed key. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl
open LevelNorm (Member Split on eq need natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `HelperChecks` as one computable check. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Tele.checkInventory key && Close.checkInventory key && Judgment.Stuck.checkConcat key &&
    Arrays.checkGet key && Shift.checkOne key && Lift.checkLift key && Lift.checkInstLift key &&
    Lift.checkRange key && Apps.checkRep key && Apps.checkErase key && Levels.checkAir key &&
    Nested.Levels.checkLConcat key && Judgment.Quotient.checkApps key && Spine.checkInventory key &&
    Occur.checkOcc key && Occur.checkIndMember key && Substitution.checkSubst key &&
    Substitution.checkSubstArray key && Substitution.checkExpr key

theorem helperChecks_of_check {key : OracleCircuit} (checked : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Close.checkInventory, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨tele, abs, pre, drop, closeT, closeL, map, concat, get, one, lift, instLift, range, rep,
    erase, levels, levelConcat, apps, spine, occ, member, subst, substArray, inst⟩ := checked
  exact ⟨tele, ⟨map, concat, get, one, lift, instLift, drop, abs, pre, range, rep, erase, levels,
    levelConcat, subst, substArray, inst⟩, closeT, closeL, apps, spine, occ, member⟩

/-- `Checks` as one computable check. -/
def checkAll (key : OracleCircuit) : Bool :=
  Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
    Levels.checkAir key && checkInventory key && checkHelpers key

theorem checks_of_check {key : OracleCircuit} (checked : checkAll key = true) : Checks key := by
  simp only [checkAll, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨stores, expressions, arrays, levels, generator, helpers⟩ := checked
  exact ⟨stores, expressions, arrays, levels, generator, helperChecks_of_check helpers⟩

private def rejectMutation (key : OracleCircuit) (air : Nat) (label : String) (edit : Air → Air) :
    IO _root_.Unit := do
  let some original := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := edit original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == air then altered else a
  if checkInventory { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Generator inventory accepted mutation ({label})")

private def dropRequest (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase it }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

private def replace (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == old then new else it }

private def provide (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions ++ [it] }

/-- Every range request at the two limbs of the split is removed. -/
private def unbound (s : Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun it =>
      !(it.message.contains (c s.low) || it.message.contains (c s.high)) }

/-- At least one control for each of the 22 buses. -/
private def mutations : List (Nat × String × (Air → Air)) := [
  (253, "scan passes a slot without testing its constructor", dropZero (on 17 (c 132))),
  (254, "scan hit leaves the count unchanged", replace scanHit.provider
    { scanHit.provider with message := [c 30, c 71, c 37, c 40, k 1 +ₑ c 110, c 74, c 110] }),
  (245, "minor slot accepts no hit", replace
    (need 39 352 [c 65, c 99, c 72, c 75, c 129, k 1, c 154])
    (need 39 352 [c 65, c 99, c 72, c 75, c 129, k 0, c 154])),
  (245, "hypothesis hit at another field", dropZero (eq 40 75 (c 84))),
  (245, "field walk ends before the last field", unbound ⟨c 41, c 130 +ₑ c 136 *ₑ k (-1), 144, 145⟩),
  (245, "ordinary field may mention a member", replace (need 42 181 [c 112, c 65, k 0, k 0, k 0])
    (need 42 181 [c 112, c 65, k 0, k 0, k 1])),
  (245, "recursive field without its telescope", dropRequest (need 43 201 [c 128, c 125, c 103, c 110])),
  (245, "outside constructor with too few levels", unbound ⟨c 47, c 65 *ₑ k (-1) +ₑ c 205, 303, 304⟩),
  (245, "outside constructor from a later view", replace
    (need 47 242 [c 77, c 103, k 0, c 246, c 65, c 294, c 291, c 288, c 219])
    (need 47 242 [c 77, c 103, k 2, c 246, c 65, c 294, c 291, c 288, c 219])),
  (245, "outside former type is not a sort", dropZero (eq 45 164 (k 2))),
  (245, "major opened at depth zero", replace (need 49 202 [c 180, c 174, c 91, c 122, c 79])
    (need 49 202 [c 180, c 174, k 0, c 122, c 79])),
  (245, "motive result at a free level", dropZero (eq 50 218 (c 111))),
  (245, "hypothesis indices keep the parameters", replace (need 51 198 [c 65, c 165, c 110])
    (need 51 198 [c 65, k 0, c 110])),
  (245, "minor premise without its hypotheses", dropRequest
    (need 52 362 [c 72, c 147, c 79, c 242, c 116, c 159, c 418, c 314, c 65])),
  (245, "hypothesis closed at the wrong depth", replace
    (need 53 172 [c 337, k 0, c 69 +ₑ c 98 +ₑ c 267, c 86, c 198])
    (need 53 172 [c 337, k 0, c 98 +ₑ c 267, c 86, c 198])),
  (245, "recorded minor binder is not compared", dropRequest (need 55 8 [c 196, c 193, c 170])),
  (254, "constructor search passes a match", dropZero (on 17 (c 118))),
  (245, "recursor type binds no major", dropZero (eq 57 87 (c 173))),
  (254, "recursor scan passes a match", dropZero (on 19 (c 97))),
  (245, "recursor of a class without the scan", dropRequest (need 59 366 [c 65, c 72, c 126, c 90])),
  (245, "rule at a later minor slot", replace
    (need 60 352 [c 79, c 126, c 95, c 286, c 280, k 0, k 0])
    (need 60 352 [c 79, c 126, c 95, c 286, c 280, k 1, k 0])),
  (245, "rule hypothesis at a free recursor", dropRequest (need 61 367 [c 79, c 121, c 265, c 214])),
  (245, "class walk ends at a free count", replace genstepNil.provider
    { genstepNil.provider with message := [c 65, c 72, c 84] }),
  (245, "generator without the class majors", dropRequest (need 64 349 [c 65, c 79])),
  (245, "generator starts at a later class", replace (need 64 370 [c 65, c 79, k 0])
    (need 64 370 [c 65, c 79, k 1])),
  (245, "prefix of another length", dropZero (eq 64 246 (c 109))),
  (254, "prefix walk skips a slot", dropRequest (need 18 363 [c 27, c 34, c 37])),
  (254, "constructor walk skips a constructor", dropRequest (need 13 356 [c 27, c 37, c 34, c 40])),
  (245, "class index has no bound", unbound (natural 49 88)),
  (0, "another AIR provides a generator input", provide gen.provider),
  (245, "unlisted rule provider", provide { rule.provider with count := .neg (c 484) })]

def checkConcrete (key : OracleCircuit) : IO _root_.Unit := do
  let members := buses.flatMap (·.2)
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Generator layout mismatch at AIR {m.air}, selector {m.selector}")
  for (bus, rows) in buses do
    unless Judgment.Normal.checkBus key bus rows do
      throw (IO.userError s!"Generator routing mismatch at bus {bus}")
  unless checkHelpers key do throw (IO.userError "Generator helper layout mismatch")
  unless checkAll key do throw (IO.userError "Generator store layout mismatch")
  unless Header.checkInventory key do throw (IO.userError "Generator header layout mismatch")
  for (air, label, edit) in mutations do rejectMutation key air label edit
  IO.println <| s!"Matched {members.length} generator providers on {buses.length} buses, checked " ++
    s!"the store, helper and header layouts, and rejected {mutations.length} mutations"

end VLean.K.Nested.Generator
