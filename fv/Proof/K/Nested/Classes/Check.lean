import Proof.K.Nested.Classes
import Proof.K.CandidateSlots

/-! The inventory and helper layouts checked on a concrete key, with negative controls: the
inventory must reject the key when any one listed equation, request or range check of any
of the 43 rows is dropped, when a rule loses its multiplicity gate, and when a provider is added. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl

local notation "c" => Swirl.Expr.cur

/-- `HelperChecks` as one computable check. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  (Levels.checkAir key && Arrays.checkGet key && Judgment.Stuck.checkConcat key &&
    Shift.checkOne key && Shift.checkList key && ArrayOps.checkTake key &&
    ArrayOps.checkReverse key && Nested.Levels.checkLConcat key && Substitution.checkSubst key &&
    Substitution.checkSubstArray key && Substitution.checkExpr key) &&
  (Infer.checkInventory key && Spine.checkInventory key && Tele.checkPiAll key &&
    Tele.checkOpen key && Tele.checkInstPis key && Close.checkMap key && Apps.checkRep key &&
    Occur.checkScopeA key && Occur.checkOccAny key && Occur.checkOcc key &&
    Occur.checkIndMember key) &&
  (Nested.Levels.checkClNeq key && Substitution.checkSubst1 key && Substitution.checkByCases key &&
    Substitution.checkComb key && Substitution.checkSimp key && Leq.checkClLeq key &&
    Substitution.checkLeqTop key && Substitution.checkEquiv key)

theorem helperChecks_of_check {key : OracleCircuit} (checked : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨levels, get, concat, one, list, take, reverse, levelConcat, levelSubst, levelArray,
    levelExpr, inference, spine, piAll, openPis, instPis, map, repF, scope, occAny, occ, indMember,
    neq, subst1, byCases, comb, simp, leq, top, equiv⟩ := checked
  exact ⟨⟨levels, get, concat, one, list, take, reverse, levelConcat, levelSubst, levelArray,
    levelExpr⟩, inference, spine, piAll, openPis, instPis, map, repF, scope, occAny, occ, indMember,
    ⟨levels, neq, subst1, byCases, comb, simp, leq, top, equiv⟩⟩

/-- A listed rule which its AIR no longer matches makes the whole inventory fail, so the
controls below which drop a constraint only match that rule again. -/
theorem checkInventory_eq_false {key : OracleCircuit} {bus : Nat} {rows : List LevelNorm.Member}
    (listed : (bus, rows) ∈ buses) {m : LevelNorm.Member} (mem : m ∈ rows)
    (mismatch : (key.circuit.airs[m.air]?).any m.matches = false) : checkInventory key = false := by
  rw [← Bool.not_eq_true]
  intro checked
  have ok := checkedBus checked listed
  simp only [Judgment.Normal.checkBus, Bool.and_eq_true, List.all_eq_true] at ok
  exact Bool.noConfusion (mismatch.symm.trans (ok.2 m mem))

private def mutate (key : OracleCircuit) (m : LevelNorm.Member) (label : String)
    (edit : Air → Air) : IO OracleCircuit := do
  let some air := key.circuit.airs[m.air]? | throw (IO.userError s!"Missing AIR {m.air}")
  let altered := edit air
  if altered.zeros.length == air.zeros.length &&
      altered.interactions.length == air.interactions.length then
    throw (IO.userError s!"Mutation left AIR {m.air} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == m.air then altered else a
  return { key with circuit := { key.circuit with airs } }

private def dropRequest (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase it }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

/-- Every listed equation, request and range check of a rule, as a dropped constraint. -/
private def dropped (m : LevelNorm.Member) : List (String × (Air → Air)) :=
  m.zeros.zipIdx.map (fun (e, i) => (s!"equation {i}", dropZero e)) ++
    m.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropRequest it)) ++
    m.splits.zipIdx.map fun (s, i) => (s!"range check {i}",
      dropZero (.mul s.gate (.sub s.value (.add (c s.low) (.mul (c s.high) (.lit 65536))))))

def checkConcrete (key : OracleCircuit) : IO Unit := do
  let members := buses.flatMap (·.2)
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Class layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Class bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      checkHelpers key && View.checkInventory key do
    throw (IO.userError "Class store, helper or view layout mismatch")
  let mut rejected := 0
  for m in members do
    let place := s!"AIR {m.air}, selector {m.selector}"
    for (label, edit) in ("multiplicity gate", dropZero m.off) :: dropped m do
      let altered ← mutate key m s!"{place}: {label}" edit
      if (altered.circuit.airs[m.air]?).any m.matches then
        throw (IO.userError s!"Class rule matched without its {label} ({place})")
      rejected := rejected + 1
  for (bus, rows) in buses do
    for m in rows.take 1 do
      let altered ← mutate key m s!"bus {bus}: unlisted provider" fun a =>
        { a with interactions := a.interactions ++ [{ m.provider with count := .neg (c 0) }] }
      if checkInventory altered then
        throw (IO.userError s!"Class inventory accepted an unlisted provider of bus {bus}")
      rejected := rejected + 1
  IO.println <| s!"Matched {members.length} class providers, checked the store, helper and view " ++
    s!"layouts, and rejected {rejected} mutations"

end VLean.K.Nested.Classes
