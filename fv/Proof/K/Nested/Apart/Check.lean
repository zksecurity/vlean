import Proof.K.Nested.Apart

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl

/-- All helper layouts used by the apartness interpretations. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Infer.checkInventory key && Spine.checkInventory key && Apps.checkRep key &&
    Replace.checkConst key && Occur.checkIndMember key && Occur.checkNeq key &&
    Nested.Levels.checkClNeq key && Nested.Levels.checkNpLvNeqA key &&
    Substitution.checkComb key && Substitution.checkSimp key && Leq.checkClLeq key &&
    Substitution.checkLeqTop key && Substitution.checkEquiv key && Substitution.checkEquivList key &&
    Substitution.checkByCases key && Substitution.checkSubst1 key &&
    Levels.checkAir key && Arrays.checkGet key && Judgment.Stuck.checkConcat key &&
    Shift.checkOne key && Shift.checkList key && ArrayOps.checkTake key && ArrayOps.checkReverse key &&
    Nested.Levels.checkLConcat key && Substitution.checkSubst key &&
    Substitution.checkSubstArray key && Substitution.checkExpr key

/-- The Boolean check gives every layout premise of `HelperChecks`. -/
theorem helperChecks_of_check {key : OracleCircuit} (h : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true] at h
  constructor
  case infer => constructor <;> simp only [h]
  all_goals simp only [h]

private def rejectMutation (key : OracleCircuit) (label : String) (edit : Air → Air) :
    IO _root_.Unit := do
  let some air := key.circuit.airs[241]? | throw (IO.userError "Missing AIR 241")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR 241 unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == 241 then altered else a
  if checkInventory { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Apartness inventory accepted mutation ({label})")

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.erase i }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

private def mutations : List (String × (Air → Air)) :=
  let need := LevelNorm.need
  [("level comparison of the class key omitted", dropRead (need 85 215 [.cur 178, .cur 196, .lit 0, .lit 1])),
   ("level comparison result changed",
     swapRead (need 85 215 [.cur 178, .cur 196, .lit 0, .lit 1])
       (need 85 215 [.cur 178, .cur 196, .lit 0, .lit 0])),
   ("literal parameter pair omitted",
     dropRead (need 88 314 [.cur 143, .cur 160, .cur 118, .cur 134])),
   ("strict height range omitted", dropRead (need 88 124 [.cur 173])),
   ("scope rejection bit unconstrained", dropZero (LevelNorm.on 91 (.cur 152))),
   ("closedness of the left parameter omitted", dropZero (LevelNorm.on 95 (.cur 123))),
   ("canonical parameter request omitted", dropRead (need 95 176 [.cur 118, .cur 214, .cur 143])),
   ("spine length equality omitted", dropZero (LevelNorm.eq 97 159 (.cur 175))),
   ("level shape of a skipped argument omitted", dropRead (need 100 266 [.cur 118, .cur 134])),
   ("term disequality omitted", dropRead (need 101 193 [.cur 155, .cur 164])),
   ("non-proof result changed",
     swapRead (need 102 261 [.cur 118, .cur 128, .lit 2, .cur 164, .lit 1])
       (need 102 261 [.cur 118, .cur 128, .lit 2, .cur 164, .lit 0])),
   ("sort of the head type omitted", dropRead (need 105 262 [.cur 146, .lit 1])),
   ("direct head tag omitted", dropZero (LevelNorm.eq 110 128 (.lit 4))),
   ("stage family flag changed",
     swapRead (need 116 246 [.cur 118, .cur 125, .lit 2, .cur 130, .lit 1])
       (need 116 246 [.cur 118, .cur 125, .lit 2, .cur 130, .lit 0])),
   ("provider multiplicity off the selected rows", dropZero atDirect.off),
   ("unlisted provider", fun a =>
     { a with interactions := a.interactions ++ [{ atDirect.provider with count := .neg (.cur 0) }] })]

def checkConcrete (key : OracleCircuit) : IO _root_.Unit := do
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Apartness layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Apartness bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      ClosedExpr.checkInventory key && ClosedExpr.checkCommitInventory key &&
      Literals.checkInventory key && View.checkInventory key do
    throw (IO.userError "Apartness store layout mismatch")
  unless checkHelpers key do
    throw (IO.userError "Apartness helper layout mismatch")
  for (label, edit) in mutations do
    rejectMutation key label edit
  IO.println s!"Matched {members.length} apartness providers, checked the store and helper layouts, and rejected {mutations.length} mutations"

end VLean.K.Nested.Apart
