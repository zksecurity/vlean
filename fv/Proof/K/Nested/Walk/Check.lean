import Proof.K.Nested.Apart.Check
import Proof.K.Nested.Walk

/-! The concrete layout check of the walk rules, with negative controls. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl
open LevelNorm (Member need on eq)

/-- All helper layouts used by the walk interpretations. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Apart.checkHelpers key && Judgment.Quotient.checkApps key && Occur.checkOcc key &&
    Occur.checkOccAny key && Occur.checkBOcc key && Occur.checkWsc key && Occur.checkWscA key &&
    Occur.checkScopeA key && Tele.checkDrop key && Tele.checkStrip key && Tele.checkPiAll key &&
    Tele.checkInstPis key && Tele.checkFvarSeq key && Replace.checkApps key &&
    Replace.checkPh key && Close.checkClose key false && Close.checkMap key &&
    Judgment.Stuck.checkConcat key && Arrays.checkGet key && Shift.checkOne key &&
    Lift.checkLift key && Lift.checkInstLift key && Close.checkDrop key && Close.checkAbs key && Close.checkPre key &&
    Lift.checkRange key && Apps.checkRep key && Apps.checkErase key && Levels.checkAir key &&
    Nested.Levels.checkLConcat key && Substitution.checkSubst key &&
    Substitution.checkSubstArray key && Substitution.checkExpr key

/-- The Boolean check gives every layout premise of `HelperChecks`. -/
theorem helperChecks_of_check {key : OracleCircuit} (h : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true] at h
  constructor
  case apart => exact Apart.helperChecks_of_check (by simp only [h])
  case map => constructor <;> simp only [h]
  all_goals simp only [h]

/-! ### Negative controls -/

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != e) }

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != i) }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

private def rangeEquation (s : LevelNorm.Split) : Swirl.Expr :=
  .mul s.gate (.sub s.value (.add (.cur s.low) (.mul (.cur s.high) (.lit 65536))))

/-- Every single requirement of a layout, with the AIR which lacks only it. -/
private def omissions (m : Member) : List (String × (Air → Air)) :=
  let lookup (bus col : Nat) (gate : Swirl.Expr) (a : Air) : Air :=
    { a with interactions := a.interactions.filter fun i =>
        !(i.bus == bus && i.message == [.cur col] && i.count == gate) }
  [("provider", dropRead m.provider), ("multiplicity gate", dropZero m.off)] ++
    m.zeros.map (fun e => ("polynomial", dropZero e)) ++
    m.reads.map (fun i => (s!"request on bus {i.bus}", dropRead i)) ++
    m.splits.flatMap fun s =>
      [("range equation", dropZero (rangeEquation s)), ("low limb", lookup 0 s.low s.gate),
       ("high limb", lookup 124 s.high s.gate)]

/-- The request number `i` of a rule on a bus. -/
private def request (m : Member) (bus i : Nat) : Interaction :=
  (m.reads.filter (·.bus == bus)).getD i m.provider

private def drop (m : Member) (bus : Nat) (i : Nat := 0) : Air → Air := dropRead (request m bus i)

/-- Replace one argument of a request. -/
private def poke (m : Member) (bus i position : Nat) (value : Swirl.Expr) : Air → Air :=
  let old := request m bus i
  swapRead old { old with message := old.message.set position value }

private def free (m : Member) (i : Nat) : Air → Air := dropZero (m.zeros.getD i m.off)

/-- Remove the last range checks of a rule, counted from the end. They bound
the fuel, the height and the indices of its recursive requests. -/
private def unbound (m : Member) (i : Nat) : Air → Air :=
  match m.splits.reverse[i]? with
  | some s => dropZero (rangeEquation s)
  | none => id

/-- One argument of the rule's own message. -/
private def own (m : Member) (position : Nat) : Swirl.Expr := m.message.getD position (.lit 0)

/-- Altered rules whose requests or results have another meaning. -/
private def mutations : List (String × Member × (Air → Air)) :=
  let k := Swirl.Expr.lit
  [("ordinary field whose normal form has an occurrence", const, poke const 181 0 4 (k 1)),
   ("normal form taken over without an occurrence", const, free const 0),
   ("binder domain with an occurrence", pi, poke pi 181 1 4 (k 1)),
   ("binder body walked at the same depth", pi, poke pi 270 0 8 (own pi 8)),
   ("binder body walked at the same fuel", pi, unbound pi 1),
   ("binder body walked at the same height", pi, unbound pi 0),
   ("recursive occurrence with an unchecked index count", hole, free hole 3),
   ("recursive occurrence with an occurrence in its indices", hole, poke hole 182 0 5 (k 1)),
   ("recursive occurrence of a variable past the members", hole, unbound hole 1),
   ("hole read from the key array", frameHole, poke frameHole 8 0 0 (own frameHole 5)),
   ("frame hole with an unchecked index count", frameHole, free frameHole 6),
   ("container among the block members", contAppFlat, poke contAppFlat 46 0 2 (k 1)),
   ("flat frame of parameters over the frame holes", contAppFlat, poke contAppFlat 305 0 3 (k 0)),
   ("container key already in progress", contAppStack, drop contAppStack 274),
   ("unscoped frame parameters", contAppStack, drop contAppStack 189),
   ("container under a let inside of a frame", contLetFlat, free contLetFlat 0),
   ("frame walked at the same height", contLetStack, unbound contLetStack 0),
   ("frame without the other containers of its block", frame, drop frame 306),
   ("frame constructors walked under the old keys", frame, poke frame 272 0 4 (own frame 4)),
   ("frame constructors walked under the old stack", frame, poke frame 272 0 5 (own frame 5)),
   ("group with fewer types than names", frame, free frame 0),
   ("constructor list ended early", ctorsNil, free ctorsNil 0),
   ("untyped constructor", ctorsCons, drop ctorsCons 253),
   ("constructor row which is not selected", ctorsCons, drop ctorsCons 307),
   ("constructor index with an occurrence", ctorsCons, poke ctorsCons 182 0 5 (k 1)),
   ("constructor list walked from the same index", ctorsCons,
     poke ctorsCons 272 0 14 (own ctorsCons 14)),
   ("telescope ended with fields left", teleNil, free teleNil 0),
   ("telescope field walked at the base depth", teleCons, poke teleCons 270 0 8 (own teleCons 8)),
   ("key in progress without the disequality", notinCons, drop notinCons 193),
   ("stack key with unscoped arguments", progCons, drop progCons 189),
   ("repeated group member", grpTail, poke grpTail 46 0 2 (k 1)),
   ("group member outside of the block", grpTail, poke grpTail 46 1 2 (k 0)),
   ("untyped group member", grpHead, drop grpHead 283),
   ("unconstrained frame key", newsCons, drop newsCons 61),
   ("nonzero kind read as ordinary", u4Ord, free u4Ord 1),
   ("later use of a recursive field", u4Rec, poke u4Rec 186 0 2 (k 1)),
   ("site at an unbounded fuel", siteFvar, unbound siteFvar 0),
   ("site with an unread occurrence", siteNone, poke siteNone 181 0 4 (k 1)),
   ("literal sites checked from the same field", sitesStep, poke sitesStep 280 0 4 (own sitesStep 4)),
   ("former in another sort", instLit, drop instLit 214),
   ("index binder with an occurrence", bindStep, poke bindStep 181 0 4 (k 1)),
   ("untyped frame key", keyAt, drop keyAt 254),
   ("group constructors at another parameter count", groupEmpty, free groupEmpty 5),
   ("dropped block member which is not listed", matesDup, poke matesDup 46 0 2 (k 0)),
   ("container kept among its mates", filterKeep, free filterKeep 4),
   ("another container dropped from the mates", filterDrop, free filterDrop 2),
   ("constructor crest with other levels", crest, poke crest 179 0 2 (k 0)),
   ("unlisted provider", u4Ord, fun a =>
     { a with interactions := a.interactions ++ [{ const.provider with count := .neg (.cur 0) }] })]

private def altered (key : OracleCircuit) (index : Nat) (label : String) (edit : Air → Air) :
    IO OracleCircuit := do
  let some air := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let next := edit air
  if next.zeros == air.zeros && next.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  return { key with circuit := { key.circuit with
    airs := key.circuit.airs.mapIdx fun i a => if i == index then next else a } }

def checkConcrete (key : OracleCircuit) : IO _root_.Unit := do
  for m in members do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Walk layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Walk bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      ClosedExpr.checkInventory key && ClosedExpr.checkCommitInventory key &&
      Literals.checkInventory key do
    throw (IO.userError "Walk store layout mismatch")
  unless checkHelpers key do
    throw (IO.userError "Walk helper layout mismatch")
  let mut omitted := 0
  for m in members do
    for (label, edit) in omissions m do
      let label := s!"{label}, AIR {m.air}, selector {m.selector}"
      let other ← altered key m.air label edit
      if (other.circuit.airs[m.air]?).any m.matches then
        throw (IO.userError s!"Walk layout accepted an omission ({label})")
      omitted := omitted + 1
  for (label, m, edit) in mutations do
    if checkInventory (← altered key m.air label edit) then
      throw (IO.userError s!"Walk inventory accepted mutation ({label})")
  IO.println s!"Matched {members.length} walk providers, checked the store and helper layouts, and rejected {omitted} single omissions and {mutations.length} mutations"

end VLean.K.Nested.Walk
