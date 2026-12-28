import Proof.EndToEnd.Readback.Recursors.Direct.Inventory
import Proof.K.Family.Direct.Check

/-! The header rows of direct blocks on a concrete key, with controls. Each
listed constraint and request is dropped in turn, some registers are
exchanged, and the inventory must reject every changed key. The sample rows of
`Family.Direct.Check` pass AIR 213 with the constraints listed here, and rows
with other addresses or privacy flags fail. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors.Direct
open Swirl K
open K.LevelNorm (on eq)
open K.Family.Empty (setupStep cols shifted)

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

private def label : Rule → String
  | .positive => "positive"
  | .prop => "prop"

private def dropped (t : Rule) : List (String × (Air → Air)) :=
  (header t).zeros.zipIdx.map (fun (e, i) => (s!"{label t}, constraint {i}", dropZero e)) ++
  (header t).reads.zipIdx.map (fun (it, i) => (s!"{label t}, request {i}", dropSend it)) ++
  [(s!"{label t}, gate of the provider", dropZero (header t).off),
    (s!"{label t}, provider", dropSend (header t).provider)]

private def changed (t : Rule) : List (String × (Air → Air)) :=
  let s := t.selector
  let l := t.late
  let root := GroupedExport.headerStep s 52 10 [k 0, k 1, k 0, k 0, k 0, k 0] (230 + l)
  let bind := setupStep (c s *ₑ c (369 + l)) 17 (cols (238 + l)) (370 + l)
  let absorb := { GroupedExport.compressStep s (370 + l) (294 + l) (378 + l) with
    count := c s *ₑ c (369 + l) }
  let child := setupStep (c s) 15 (shifted (378 + l) (386 + l)) (394 + l)
  [("two formers", swapSend root
      (GroupedExport.headerStep s 52 10 [k 0, k 2, k 0, k 0, k 0, k 0] (230 + l))),
    ("no number of formers", swapSend root
      (GroupedExport.headerStep s 52 10 [k 0, k 0, k 0, k 0, k 0, k 0] (230 + l))),
    ("free number of formers", swapSend root
      (GroupedExport.headerStep s 52 10 [k 0, c 36, k 0, k 0, k 0, k 0] (230 + l))),
    ("root with another tag", swapSend root
      (GroupedExport.headerStep s 53 10 [k 0, k 1, k 0, k 0, k 0, k 0] (230 + l))),
    ("recursor's interface of another root", swapSend bind
      (setupStep (c s *ₑ c (369 + l)) 17 (cols (205 + l)) (370 + l))),
    ("recursor's interface with another header", swapSend bind
      (setupStep (c s *ₑ c (369 + l)) 13 (cols (238 + l)) (370 + l))),
    ("recursor with its own interfaces", swapSend absorb
      { GroupedExport.compressStep s (370 + l) (213 + l) (378 + l) with
        count := c s *ₑ c (369 + l) }),
    ("recursor at a former's address", swapSend child
      (setupStep (c s) 14 (shifted (378 + l) (386 + l)) (394 + l))),
    ("recursor address of the former's interface", swapSend child
      (setupStep (c s) 15 (shifted (310 + l) (386 + l)) (394 + l))),
    ("recursor stored at the former's address", fun a => (List.range 8).foldl (fun a i =>
      swapZero (eq s (394 + l + i) (c (64 + i))) (eq s (394 + l + i) (c (24 + i))) a) a),
    ("header of another former", swapSend (header t).provider
      { (header t).provider with message := (header t).message.set 0 (c 48) }),
    ("header under the other rule's selector", swapZero (header t).off
      (.mul (.sub (k 1) (c (3 - s))) (c (header t).mult)))].map fun (n, f) => (s!"{label t}, {n}", f)

/-- A second provider of bus 52. -/
private def extra (a : Air) : Air :=
  { a with interactions := ⟨52, (header .positive).message, .neg (c 459), 0⟩ :: a.interactions }

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

private def badRows (t : Rule) : List (String × List (Nat × F)) :=
  [("former's address differs from its slot", [(326 + t.late, 1)]),
    ("former's slot has another address", [(24, 1)]),
    ("recursor's address differs from its slot", [(394 + t.late, 1)]),
    ("recursor's slot has another address", [(64, 1)]),
    ("public former without an interface", [(293 + t.late, 0)]),
    ("public recursor without an interface", [(369 + t.late, 0)]),
    ("private former with an interface", [(292 + t.late, 1)]),
    ("private recursor with an interface", [(368 + t.late, 1)]),
    ("corrected interface of a public former", [(318 + t.late, 1)]),
    ("corrected interface of a public recursor", [(386 + t.late, 1)]),
    ("provider of an unselected row", [(t.selector, 0), ((header t).mult, 1)])]

/-- Check the inventory and the sample rows of a key, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  unless checkInventory key do throw (IO.userError "Direct header mismatch on bus 52")
  let some a := key.circuit.airs.find? (·.id == 213) | throw (IO.userError "Missing AIR 213")
  if checkInventory { key with circuit := { key.circuit with
      airs := key.circuit.airs.filter (·.id != 213) } } then
    throw (IO.userError "Direct header inventory accepted a key without AIR 213")
  for air in [212, 213, 214] do
    unless key.circuit.airs.any (·.id == air) do throw (IO.userError s!"Missing AIR {air}")
  for air in [212, 214] do
    if checkInventory (edit key air extra) then
      throw (IO.userError s!"Direct header inventory accepted a provider in AIR {air}")
  for t in [K.Family.Direct.Kind.positive, .prop] do
    let mutations := dropped t ++ changed t
    for (name, f) in mutations do
      let altered := f a
      if altered.zeros == a.zeros && altered.interactions == a.interactions then
        throw (IO.userError s!"Mutation left AIR 213 unchanged ({name})")
      if checkInventory (edit key 213 f) then
        throw (IO.userError s!"Direct header inventory accepted mutation ({name})")
    unless (row a params (frame (K.Family.Direct.sample t))).isSome do
      throw (IO.userError s!"AIR 213 rejected the sample row ({label t})")
    for (name, cells) in badRows t do
      if (row a params (frame (K.Family.Direct.sample t ++ cells))).isSome then
        throw (IO.userError s!"AIR 213 accepted a changed row ({label t}, {name})")
    IO.println <| s!"Matched the {label t} header row: {(header t).zeros.length} constraints, " ++
      s!"{(header t).reads.length} requests; rejected {mutations.length} mutations and " ++
      s!"{(badRows t).length} changed rows; accepted the sample row"
  IO.println "Rejected a key without AIR 213 and two keys with a second provider on bus 52"

end VLean.EndToEnd.Recursors.Direct
