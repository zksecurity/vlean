import Proof.K.Family.Direct
import Proof.K.CandidateSlots

/-! The direct rules on a concrete key, with controls. Each listed
constraint, request, range check and publication is dropped in turn, some
registers are exchanged, and the inventory must reject every changed key. A
small row of each rule passes the whole AIR, and changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl
open LevelNorm (Member Split on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
    airs := key.circuit.airs.map fun a => if a.id == air then f a else a } }

private def dropZero (e : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.filter (· != e) }

private def swapZero (e e' : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.map fun z => if z == e then e' else z }

private def dropSend (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != it) }

private def swapSend (it it' : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == it then it' else i }

private def dropSplit (s : Split) (a : Air) : Air :=
  dropZero (s.gate *ₑ .sub s.value (c s.low +ₑ c s.high *ₑ k 65536)) a

private def dropMember (label : String) (m : Member) : List (String × (Air → Air)) :=
  m.zeros.zipIdx.map (fun (e, i) => (s!"{label}, constraint {i}", dropZero e)) ++
  m.reads.zipIdx.map (fun (it, i) => (s!"{label}, request {i}", dropSend it)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"{label}, range check {i}", dropSplit s)) ++
  [(s!"{label}, gate of the provider", dropZero m.off)]

private def label : Kind → String
  | .positive => "positive"
  | .prop => "prop"

private def droppedRows (t : Kind) : List (String × (Air → Air)) :=
  dropMember (label t) (rule t) ++
  (publications t).map (fun (it, m) => (s!"{label t}, publication {m}", dropSend it)) ++
  (publications t).map (fun (_, m) => (s!"{label t}, gate of publication {m}",
    dropZero ((.sub (k 1) (c t.selector)) *ₑ c m)))

private def changedRows (t : Kind) : List (String × (Air → Air)) :=
  let s := t.selector
  [("recursor checked as the former", swapSend (need s 18 [c 51, c 81, c (163 + t.early)])
      (need s 18 [c 11, c 81, c (163 + t.early)])),
    ("major premise of the recursor's own slot", swapZero (eq s (129 + t.early) (c 8))
      (eq s (129 + t.early) (c 48))),
    ("result about the last minor premise", swapZero (eq s (189 + t.early) (k 1 +ₑ c 36))
      (eq s (189 + t.early) (c 36))),
    ("arity of the former", swapZero (eq s 50 t.arity) (eq s 50 (c 10))),
    ("loop over another constructor array", swapSend (need s 51 (loopEnd t))
      (need s 51 ((loopEnd t).set 8 (c 90)))),
    ("loop with the other field form", swapSend (need s 51 (loopEnd t))
      (need s 51 ((loopEnd t).set 6 (k 1 +ₑ t.propFlag)))),
    ("loop with a free K flag", swapSend (need s 51 (loopEnd t))
      (need s 51 ((loopEnd t).set 7 (c 105)))),
    ("sort of the other rule", swapSend t.sortTest { t.sortTest with bus := 33 - t.sortTest.bus }),
    ("private former", swapSend (need s 127 [c 8, k 0]) (need s 127 [c 8, c 292])),
    ("span of another array", swapSend (need s 59 [k 1, c 32, c 39, c 97])
      (need s 59 [k 1, c 90, c 39, c 97]))].map fun (l, f) => (s!"{label t}, {l}", f)

private def droppedEquations : List (String × (Air → Air)) :=
  dropMember "direct rule" directRule ++ dropMember "equation" equationRule ++
  [("equation at a later rank", swapSend (need 7 150 [c 60, c 53, c 34, c 41, c 8, c 69, c 87])
      (need 7 150 [c 60, c 53, c 34, c 41, c 8, c 69, k 1 +ₑ c 87])),
    ("equation of the prefix alone", swapSend (need 7 64 [c 8, k 0]) (need 7 64 [c 53, k 0])),
    ("one-sided inference", swapSend (need 6 19 [c 92, c 8, c 143]) (need 6 19 [c 49, c 8, c 143])),
    ("eager conversion", swapSend ⟨21, [c 8, c 33, k 0, c 149], c 6 *ₑ c 148, 1⟩
      ⟨21, [c 8, c 33, k 1, c 149], c 6 *ₑ c 148, 1⟩),
    ("a second provider on bus 151", fun a =>
      { a with interactions := ⟨151, [k 0, k 0, k 0, k 0, k 0, k 0], .neg (c 483), 0⟩ :: a.interactions })]

private def droppedHelpers : List (String × (Air → Air)) :=
  [("lam-nil", closeNil), ("lam-snoc", closeSnoc), ("locals-after-nil", localsNil),
    ("locals-after-snoc", localsSnoc), ("lam-tail-nil", tailNil),
    ("lam-tail-step", tailStep)].flatMap fun (l, m) => dropMember l m

/-- A row for a type without universe parameters and with one nullary
constructor: the former at slot 1 and the recursor at slot 2, the span from
rank 1 to rank 2, the check at rank 0. Every digest limb is zero. -/
def sample : Kind → List (Nat × F)
  | .positive => [(1, 1), (8, 1), (9, 4), (15, 2), (48, 2), (49, 6), (50, 1), (55, 2),
      (36, 1), (94, 1), (39, 1), (40, 1), (97, 2), (98, 2), (100, 1), (164, 1), (73, 3), (74, 2),
      (82, 2), (169, 1), (104, 2), (112, 6), (120, 6), (128, 3), (129, 1), (141, 2), (149, 1),
      (172, 6), (180, 4), (189, 2), (229, 1), (270, 1), (293, 1), (369, 1)]
  | .prop => [(2, 1), (8, 1), (9, 4), (15, 2), (48, 2), (49, 6), (50, 1), (55, 2),
      (36, 1), (94, 1), (39, 1), (40, 1), (97, 2), (98, 2), (100, 1), (166, 1), (73, 3), (74, 2),
      (82, 2), (171, 1), (104, 1), (106, 2), (114, 6), (122, 6), (130, 3), (131, 1), (143, 2),
      (151, 1), (174, 6), (182, 4), (191, 2), (207, 1), (232, 1), (273, 1), (274, 1), (296, 1),
      (372, 1)]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

private def badRows (t : Kind) : List (String × (Nat × F)) :=
  let common : List (String × (Nat × F)) := [("former has a value", (13, 1)), ("recursor has a value", (53, 1)),
    ("former is a constructor", (9, 5)), ("former's type is a product", (104 + t.early, 6)),
    ("former's rank differs", (15, 1)), ("recursor's arity equals the former's", (50, 0)),
    ("rule array of another length", (94, 2)), ("no constructor", (36, 0)),
    ("motive in the second parameter", (150 + t.early, 1)),
    ("major premise of another slot", (129 + t.early, 2)),
    ("major premise of another arity", (139 + t.early, 1)),
    ("result about the last minor premise", (189 + t.early, 1)),
    ("result has another major premise", (173 + t.early, 1)),
    ("check at the last rank", (163 + t.early, 2)), ("flag of the loop is not a bit", (204 + t.early, 2)),
    ("former exported at another address", (326 + t.late, 1)),
    ("recursor exported at another address", (394 + t.late, 1)),
    ("recursor has another name", (56, 1))]
  common ++ match t with
  | .positive => [("positive sort with a K rule", (448, 1))]
  | .prop => [("large elimination without the test", (104, 0)),
      ("K flag of a recursive proposition", (206, 1)), ("no K flag", (207, 0))]

private def rejects (check : OracleCircuit → Bool) (key : OracleCircuit) (air : Nat)
    (mutations : List (String × (Air → Air))) : IO Unit := do
  let some a := key.circuit.airs.find? (·.id == air) | throw (IO.userError s!"Missing AIR {air}")
  for (label, f) in mutations do
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
    if check (edit key air f) then
      throw (IO.userError s!"Direct rule inventory accepted mutation ({label})")

/-- Check the candidate's inventories, the export routes, the sample rows
under the given setup values, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  unless checkRows key do throw (IO.userError "Direct rule mismatch in AIR 213")
  unless checkEquations key do throw (IO.userError "Equation rule mismatch at buses 150 and 151")
  unless checkHelpers key do throw (IO.userError "Helper mismatch at buses 63, 64 and 106")
  unless checkAll key do throw (IO.userError "Direct rule dependency mismatch")
  let some a := key.circuit.airs.find? (·.id == 213) | throw (IO.userError "Missing AIR 213")
  if checkRows { key with circuit := { key.circuit with
      airs := key.circuit.airs.filter (·.id != 213) } } then
    throw (IO.userError "Direct rule inventory accepted a key without AIR 213")
  for t in [Kind.positive, .prop] do
    for route in [formerRoute t, recursorRoute t] do
      unless a.interactions[route.register]? == some route.provider do
        throw (IO.userError s!"Direct rule export mismatch at register {route.register}")
    rejects checkRows key 213 (droppedRows t ++ changedRows t)
    unless (row a params (frame (sample t))).isSome do
      throw (IO.userError s!"AIR 213 rejected the sample row ({label t})")
    for (l, cell) in badRows t do
      if (row a params (frame (sample t ++ [cell]))).isSome then
        throw (IO.userError s!"AIR 213 accepted a changed row ({label t}, {l})")
    IO.println s!"Matched {label t} of AIR 213: {(rule t).zeros.length} constraints, {(rule t).reads.length} requests, {(rule t).splits.length} range checks, {(publications t).length} publications; rejected {(droppedRows t ++ changedRows t).length} layout mutations and {(badRows t).length} changed rows; accepted the sample row"
  rejects checkEquations key 213 droppedEquations
  rejects checkHelpers key 218 droppedHelpers
  IO.println s!"Rejected {droppedEquations.length} mutations of the equation rules and {droppedHelpers.length} of the helpers"

#guard Generated.candidateCircuit.any checkAll

end VLean.K.Family.Direct
