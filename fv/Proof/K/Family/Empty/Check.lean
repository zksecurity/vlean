import Proof.K.Family.Empty
import Proof.K.CandidateSlots

/-! The empty rule on a concrete key, with controls. Each listed constraint,
request, range check and publication is dropped in turn, some registers are
exchanged, and the inventory must reject every changed key. A small row of
the rule passes the whole AIR, and changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl
open LevelNorm (Split on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The checks of the empty rule that are not in the history's layout. -/
def checkAll (key : OracleCircuit) : Bool :=
  checkInventory key && Nested.HeaderRest.checkLevelParams key && Spans.checkInventory key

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

private def dropped : List (String × (Air → Air)) :=
  rule.zeros.zipIdx.map (fun (e, i) => (s!"constraint {i}", dropZero e)) ++
  rule.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropSend it)) ++
  rule.splits.zipIdx.map (fun (s, i) => (s!"range check {i}", dropSplit s)) ++
  publications.map (fun (it, m) => (s!"publication {m}", dropSend it)) ++
  publications.map (fun (_, m) => (s!"gate of publication {m}", dropZero ((.sub (k 1) (c 0)) *ₑ c m)))

private def changed : List (String × (Air → Air)) :=
  [("recursor checked as the former", swapSend (need 0 18 [c 38, c 59, c 132])
      (need 0 18 [c 11, c 59, c 132])),
    ("major premise of the recursor's own slot", swapZero (eq 0 98 (c 8)) (eq 0 98 (c 35))),
    ("universe parameters numbered from zero", swapSend (need 0 48 [c 99, k 1])
      (need 0 48 [c 99, k 0])),
    ("motive in the second parameter", swapZero (on 0 (c 119)) (eq 0 119 (k 1))),
    ("result about the motive variable", swapZero (on 0 (c 160)) (eq 0 160 (k 1))),
    ("recursor without an added universe", swapZero (eq 0 37 (k 1 +ₑ c 10)) (eq 0 37 (c 10))),
    ("private former", swapSend (need 0 127 [c 8, k 0]) (need 0 127 [c 8, c 286])),
    ("point span", swapSend (need 0 59 [k 1, k 0, c 32, c 68]) (need 0 59 [k 0, k 0, c 32, c 68])),
    ("other rule's selector", fun a =>
      { a with interactions := a.interactions.map fun it =>
        if it.count == c 0 then { it with count := c 1 } else it })]

/-- A row of the rule for a type without universe parameters: the former at
slot 1, the recursor at slot 2, the span from rank 1 to rank 2 and the check
at rank 0. Every digest limb is zero. -/
def sample : List (Nat × F) :=
  [(0, 1), (8, 1), (9, 4), (15, 2), (35, 2), (36, 6), (37, 1), (42, 2),
    (32, 1), (33, 1), (68, 2), (69, 2), (71, 1), (133, 1),
    (60, 2), (73, 2), (81, 6), (89, 6), (97, 3), (98, 1), (110, 2), (118, 1),
    (135, 6), (143, 4), (152, 1), (223, 1), (264, 1), (287, 1), (363, 1)]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

private def badRows : List (String × (Nat × F)) :=
  [("former has a value", (13, 1)), ("recursor has a value", (40, 1)),
    ("former is a constructor", (9, 5)), ("former's type is a product", (73, 6)),
    ("former's rank differs", (15, 1)), ("recursor's arity equals the former's", (37, 0)),
    ("motive in the second parameter", (119, 1)), ("major premise of another slot", (98, 2)),
    ("major premise of another arity", (108, 1)), ("result about the motive variable", (160, 1)),
    ("result applies the major premise", (152, 0)), ("result has another major premise", (136, 1)),
    ("check at the last rank", (132, 2)), ("recursor has a K rule", (433, 1)),
    ("former exported at another address", (320, 1)),
    ("recursor exported at another address", (388, 1)), ("recursor has another name", (43, 1))]

/-- Check the candidate's inventory, both export routes, the sample row under
the given setup values, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  unless checkInventory key do throw (IO.userError "Empty rule mismatch in AIR 213")
  unless Nested.HeaderRest.checkLevelParams key do
    throw (IO.userError "Level parameter mismatch at bus 48")
  unless Spans.checkInventory key do throw (IO.userError "Span mismatch at bus 59")
  let some a := key.circuit.airs.find? (·.id == 213) | throw (IO.userError "Missing AIR 213")
  for route in [formerRoute, recursorRoute] do
    unless a.interactions[route.register]? == some route.provider do
      throw (IO.userError s!"Empty rule export mismatch at register {route.register}")
  if checkInventory { key with circuit := { key.circuit with
      airs := key.circuit.airs.filter (·.id != 213) } } then
    throw (IO.userError "Empty rule inventory accepted a key without AIR 213")
  for (label, f) in dropped ++ changed do
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR 213 unchanged ({label})")
    if checkAll (edit key 213 f) then
      throw (IO.userError s!"Empty rule inventory accepted mutation ({label})")
  unless (row a params (frame sample)).isSome do
    throw (IO.userError "AIR 213 rejected the sample row of the empty rule")
  for (label, cell) in badRows do
    if (row a params (frame (sample ++ [cell]))).isSome then
      throw (IO.userError s!"AIR 213 accepted a changed row ({label})")
  IO.println <| s!"Matched the empty rule of AIR 213: {rule.zeros.length} constraints, " ++
    s!"{rule.reads.length} requests, {rule.splits.length} range checks, " ++
    s!"{publications.length} publications"
  IO.println <| s!"Rejected {dropped.length + changed.length} layout mutations and " ++
    s!"{badRows.length} changed rows; accepted the sample row"

#guard Generated.candidateCircuit.any checkAll

end VLean.K.Family.Empty
