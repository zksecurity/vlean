import Proof.K.Nested.Apart.Check
import Proof.K.Nested.RootWalk

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl
open LevelNorm (Member need on eq)

/-- All helper layouts used by the root walk interpretations. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Apart.checkHelpers key && checkContains key && Judgment.Quotient.checkApps key &&
    Occur.checkOcc key && Occur.checkPiDomsOcc key && Occur.checkDepth key && Occur.checkLvIn key &&
    Occur.checkLvInA key && Occur.checkLpIn key && Tele.checkStrip key && Tele.checkPiAll key &&
    Tele.checkOpen key && Tele.checkInstPis key && Close.checkClose key false &&
    Lift.checkRange key && Close.checkMap key && Replace.checkApps key && Replace.checkPh key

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
  let head := Swirl.Expr.mul (.add (k (-3)) (c 147)) (c 218)
  [("rejected entry without the head test", 244, dropZero (on 78 head)),
   ("rejected entry with a passing head test", 244, dropZero (on 78 (c 218))),
   ("missing constructor read at another tag", 244,
     swapRead (need 80 244 [c 86, c 117, c 120, k 2]) (need 80 244 [c 86, c 117, c 120, k 0])),
   ("skipped constructor without its rejection", 244,
     dropRead (need 83 284 [c 103, c 141, c 110, c 150, k 0, k 0, k 0])),
   ("kept constructor that is rejected", 244,
     swapRead (need 82 284 [c 110, c 157, c 117, c 166, k 1, c 209, c 199])
       (need 82 284 [c 110, c 157, c 117, c 166, k 0, c 209, c 199])),
   ("container read from the second constructor", 244,
     swapRead (need 85 285 [c 103, c 141, c 110, k 0, c 86, c 144])
       (need 85 285 [c 103, c 141, c 110, k 1, c 86, c 144])),
   ("member image at another member", 244,
     swapRead (need 49 8 [c 257, .add (c 242) (.mul (c 254) (k (-1))), c 264])
       (need 49 8 [c 257, c 242, c 264])),
   ("missing image that is a term", 244, dropZero (on 51 (c 268))),
   ("row type before the images", 244,
     swapRead (need 52 176 [c 100, c 86, c 329]) (need 52 176 [c 109, c 86, c 329])),
   ("uniform type with a remaining occurrence", 244,
     swapRead (need 53 181 [c 93, c 285, k 0, k 0, k 0]) (need 53 181 [c 93, c 285, k 0, k 0, k 1])),
   ("occurrence in a parameter domain", 244,
     swapRead (need 53 185 [c 111, c 285, c 282, .add (c 282) (c 289), c 282, k 0])
       (need 53 185 [c 111, c 285, c 282, .add (c 282) (c 289), c 282, k 1])),
   ("hole outside its member's index", 244, dropZero (eq 59 230 (.add (c 243) (c 277)))),
   ("hole typed by another expression", 244, dropZero (eq 59 231 (c 212))),
   ("field walk from the second field", 244,
     swapRead (need 65 293 [c 86, c 117, k 1, c 147, k 0, c 229, .add (c 253) (c 260), c 281, c 243, k 0])
       (need 65 293 [c 86, c 117, k 1, c 147, k 0, c 229, .add (c 253) (c 260), c 281, c 243, k 1])),
   ("proposition field with a large sort", 244, dropRead (need 56 214 [c 165, c 172, k 2])),
   ("field absent from the indices", 244,
     swapRead (need 57 68 [c 133, c 114, k 1]) (need 57 68 [c 133, c 114, k 0])),
   ("field sort compared in the wrong direction", 254,
     swapRead (need 4 213 [c 106, c 90, k 2]) (need 4 213 [c 90, c 106, k 2])),
   ("root telescope in a nonempty frame", 244, dropZero (on 66 (c 301))),
   ("root record without its abstracted sorts", 244,
     dropRead (need 66 294 [c 86, c 138, c 307, c 297, c 93])),
   ("fuel bound that stops early", 244, dropZero (eq 67 96 (c 102))),
   ("root walk without the fuel bound", 244, dropRead (need 69 296 [c 86, c 100, c 279, k 0, c 229])),
   ("root walk from the second constructor", 244,
     swapRead (need 69 272 [c 86, c 100, c 103, c 229, c 248, c 248, c 248, c 248,
         .add (c 238) (c 245), c 209, c 173, c 241, c 120, c 93, k 0])
       (need 69 272 [c 86, c 100, c 103, c 229, c 248, c 248, c 248, c 248,
         .add (c 238) (c 245), c 209, c 173, c 241, c 120, c 93, k 1])),
   ("root constructor without uniformity", 244, dropRead (need 73 292 [c 86, c 144, c 102])),
   ("root constructor without its sites", 244, dropRead (need 73 280 [c 86, c 144, c 150, c 147, k 0])),
   ("next member before the last constructor", 244, dropZero (eq 74 96 (c 99))),
   ("root certificate without the walks", 244, dropRead (need 75 303 [c 86, c 102, c 241])),
   ("root certificate with another hole count", 244, dropZero (eq 75 123 (c 241))),
   ("seed fuel selected by a free value", 244,
     dropZero (on 61 (.mul (c 124) (.add (k (-1)) (c 124))))),
   ("seed parameter without the member images", 244,
     swapRead (need 63 176 [c 310, c 226, c 287]) (need 63 176 [c 264, c 226, c 287])),
   ("seed parameter count unchecked", 244, dropZero (eq 64 119 (c 328))),
   ("seed frame headed by another family", 244, dropZero (eq 64 136 (c 283))),
   ("unlisted provider", 244, fun a =>
     { a with interactions := a.interactions ++ [{ rootWalkAllNil.provider with count := .neg (.cur 0) }] })]

private def altered (key : OracleCircuit) (index : Nat) (label : String) (edit : Air → Air) :
    IO OracleCircuit := do
  let some air := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let next := edit air
  if next.zeros == air.zeros && next.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  return { key with circuit := { key.circuit with
    airs := key.circuit.airs.mapIdx fun i a => if i == index then next else a } }

def checkConcrete (key : OracleCircuit) : IO _root_.Unit := do
  let layouts := members ++ containsMembers
  for m in layouts do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Root walk layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Root walk bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      View.checkInventory key && Slot.checkOwner key do
    throw (IO.userError "Root walk store layout mismatch")
  unless checkHelpers key do
    throw (IO.userError "Root walk helper layout mismatch")
  let mut omitted := 0
  for m in layouts do
    for (label, edit) in omissions m do
      let label := s!"{label}, AIR {m.air}, selector {m.selector}"
      let other ← altered key m.air label edit
      if (other.circuit.airs[m.air]?).any m.matches then
        throw (IO.userError s!"Root walk layout accepted an omission ({label})")
      omitted := omitted + 1
  for (label, index, edit) in mutations do
    if checkInventory (← altered key index label edit) then
      throw (IO.userError s!"Root walk inventory accepted mutation ({label})")
  let unused ← altered key 218 "membership without its search" (dropRead (need 7 68 [.cur 22, .cur 38, .cur 19]))
  if checkContains unused then
    throw (IO.userError "Membership layout accepted a mutation")
  IO.println s!"Matched {layouts.length} root walk providers, checked the store and helper layouts, and rejected {omitted} single omissions and {mutations.length + 1} mutations"

end VLean.K.Nested.RootWalk
