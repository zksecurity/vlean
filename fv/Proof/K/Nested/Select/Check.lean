import Proof.K.Nested.Apart.Check
import Proof.K.Nested.Select

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl
open LevelNorm (Member need on eq)

/-- All helper layouts used by the selection interpretations. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Apart.checkHelpers key && Apps.checkErase key && Occur.checkOcc key && Tele.checkDrop key &&
    Tele.checkStrip key && Tele.checkOpen key && Tele.checkPiDoms key && Tele.checkFvarSeq key &&
    Judgment.Quotient.checkApps key

/-- The Boolean check gives every layout premise of `HelperChecks`. -/
theorem helperChecks_of_check {key : OracleCircuit} (h : checkHelpers key = true) :
    HelperChecks key := by
  simp only [checkHelpers, Bool.and_eq_true] at h
  constructor
  case apart => exact Apart.helperChecks_of_check (by simp only [h])
  all_goals simp only [h]

/-! ### Negative controls -/

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != e) }

private def dropRead (i : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != i) }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

/-- Every single requirement of a layout, with the AIR which lacks only it. -/
private def omissions (m : Member) : List (String × (Air → Air)) :=
  let lookup (bus col : Nat) (gate : Swirl.Expr) (a : Air) : Air :=
    { a with interactions := a.interactions.filter fun i =>
        !(i.bus == bus && i.message == [.cur col] && i.count == gate) }
  [("provider", dropRead m.provider), ("multiplicity gate", dropZero m.off)] ++
    m.zeros.map (fun e => ("polynomial", dropZero e)) ++
    m.reads.map (fun i => (s!"request on bus {i.bus}", dropRead i)) ++
    m.splits.flatMap fun s =>
      [("range equation", dropZero (.mul s.gate
        (.sub s.value (.add (.cur s.low) (.mul (.cur s.high) (.lit 65536)))))),
       ("low limb", lookup 0 s.low s.gate), ("high limb", lookup 124 s.high s.gate)]

/-- Altered rules, by AIR, whose requests or results have another meaning. -/
private def mutations : List (String × Nat × (Air → Air)) :=
  let c := Swirl.Expr.cur
  let k := Swirl.Expr.lit
  [("row checked up to another class count", 246,
     swapRead (need 0 308 [c 33, c 71, c 40, c 83, c 64, c 132, c 92])
       (need 0 308 [c 33, c 71, c 40, c 83, c 64, c 132, c 95])),
   ("apart class without the failed key match", 246, dropRead (need 1 311 [c 36, c 77, c 43, c 80, c 70])),
   ("apart class without the apartness derivation", 246,
     dropRead (need 1 324 [c 36, c 77, c 43, c 80, c 70])),
   ("class levels only compared from below", 246,
     swapRead (need 2 215 [c 93, c 111, k 0, k 2]) (need 2 215 [c 93, c 111, k 0, k 1])),
   ("failed level comparison unconstrained", 246, dropZero (on 3 (.mul (c 111) (.add (k (-1)) (c 111))))),
   ("skipped pair of parameters", 246, dropRead (need 6 314 [c 58, c 72, c 33, c 49])),
   ("alias in the wrong direction", 246,
     swapRead (need 10 316 [c 51, c 114, c 137, c 58]) (need 10 316 [c 51, c 114, c 58, c 137])),
   ("differing pair without the disequality", 246, dropRead (need 13 193 [c 208, c 217])),
   ("differing pair with one alias direction", 246, dropRead (need 13 317 [c 51, c 90, c 171, c 147])),
   ("alias to a definition with arguments", 246, dropZero (on 14 (c 161))),
   ("missing definition read at another tag", 246,
     swapRead (need 16 244 [c 33, c 64, c 67, k 3]) (need 16 244 [c 33, c 64, c 67, k 0])),
   ("row type compared from a later field", 246,
     swapRead (need 22 320 [c 51, c 70, c 67, c 83, k 0, c 33, c 42])
       (need 22 320 [c 51, c 70, c 67, c 83, k 1, c 33, c 42])),
   ("member occurrence bit cleared", 246,
     swapRead (need 24 181 [c 33, c 163, k 0, k 0, k 1]) (need 24 181 [c 33, c 163, k 0, k 0, k 0])),
   ("constructor miss without the disequality", 251, dropZero (on 6 (c 80))),
   ("absent class with a found constructor", 252,
     swapRead (need 16 309 [c 17, c 58, c 24, c 27, k 0, k 0, k 0])
       (need 16 309 [c 17, c 58, c 24, c 27, k 0, k 1, k 0])),
   ("constructor search read at another class", 253,
     swapRead (need 18 232 [c 22, c 56, c 29, c 68, c 102, c 95, c 117, c 114, c 108, c 111, c 59])
       (need 18 232 [c 22, c 56, c 32, c 68, c 102, c 95, c 117, c 114, c 108, c 111, c 59])),
   ("matched class without the field leaves", 254, dropRead (need 23 323 [c 30, c 71, c 37, c 27, c 80, k 0])),
   ("matched class without the key match", 254, dropRead (need 23 310 [c 30, c 71, c 37, c 74, c 64])),
   ("matched class at another constructor", 254,
     swapRead (need 23 318 [c 30, c 71, c 37, c 27, c 80]) (need 23 318 [c 30, c 71, c 37, c 37, c 80])),
   ("unlisted provider", 254, fun a =>
     { a with interactions := a.interactions ++ [{ clsNil.provider with count := .neg (.cur 0) }] })]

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
      throw (IO.userError s!"Selection layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Selection bus routing mismatch")
  unless Apart.checkInventory key do
    throw (IO.userError "Apartness bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      ClosedExpr.checkInventory key && ClosedExpr.checkCommitInventory key &&
      Literals.checkInventory key && View.checkInventory key &&
      Judgment.Delta.checkValueProviders key do
    throw (IO.userError "Selection store layout mismatch")
  unless checkHelpers key do
    throw (IO.userError "Selection helper layout mismatch")
  let mut omitted := 0
  for m in members do
    for (label, edit) in omissions m do
      let label := s!"{label}, AIR {m.air}, selector {m.selector}"
      let other ← altered key m.air label edit
      if (other.circuit.airs[m.air]?).any m.matches then
        throw (IO.userError s!"Selection layout accepted an omission ({label})")
      omitted := omitted + 1
  for (label, index, edit) in mutations do
    if checkInventory (← altered key index label edit) then
      throw (IO.userError s!"Selection inventory accepted mutation ({label})")
  IO.println s!"Matched {members.length} selection providers, checked the store and helper layouts, and rejected {omitted} single omissions and {mutations.length} mutations"

end VLean.K.Nested.Select
