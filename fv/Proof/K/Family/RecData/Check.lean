import Proof.K.Family.RecData.Producer
import Proof.K.CandidateSlots

/-! The inventories on the candidate circuit, with controls. The list of
providers makes sure that the check covers every table that provides RecData
or RecK, and that none is counted as a request. A changed key has to be
rejected. Each site also has a row that satisfies its constraints with active
providers, and a changed row violates one of them. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl

/-- The table, bus and multiplicity column of each provider. -/
def providers : List (Nat × Nat × Nat) :=
  [(56, 81, 92), (56, 83, 94), (212, 81, 766), (212, 83, 768), (213, 81, 432), (213, 83, 433),
    (213, 81, 447), (213, 83, 448), (213, 81, 463), (213, 83, 464), (242, 81, 601), (242, 81, 613)]

/-- The number of requests on the two buses of each table that has one. -/
def requesters : List (Nat × Nat × Nat) :=
  [(166, 1, 0), (167, 1, 0), (168, 1, 1), (233, 1, 0), (234, 4, 1), (237, 1, 0)]

private def found (key : OracleCircuit) : List (Nat × Nat × Nat) :=
  key.circuit.airs.zipIdx.flatMap fun (a, n) => a.interactions.filterMap fun i =>
    match i.count with
    | .neg (.cur mult) => if i.bus == 81 || i.bus == 83 then some (n, i.bus, mult) else none
    | _ => none

private def requested (key : OracleCircuit) : List (Nat × Nat × Nat) :=
  key.circuit.airs.zipIdx.filterMap fun (a, n) =>
    let count (bus : Nat) := a.interactions.countP fun i =>
      i.bus == bus && Range.requestCountBit a.zeros i.count
    if count 81 + count 83 = 0 then none else some (n, count 81, count 83)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if p i then f i else i }

private def drop (z : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != z) }

private def register (i : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [i] }

private def name (p : Provider) : String := toString (repr p)

/-- The changes of the key at one site. -/
private def mutations (p : Provider) : List (Nat × String × (Air → Air)) :=
  let j := p.slotRequest
  let message (i : Interaction) (n : Nat) (e : Swirl.Expr) := { i with message := i.message.set n e }
  let edits (i : Interaction) (label : String) :=
    [(s!"{label} names another slot", change (· == i) (message · 0 (.cur (p.slot + 1)))),
      (s!"{label} has another count", change (· == i) (message · 1 (.cur (p.slot + 2)))),
      (s!"{label} has another rank", change (· == i) (message · (i.message.length - 1) (.cur (p.slot + 3)))),
      (s!"{label} is on the other bus", change (· == i) fun x => { x with bus := 164 - x.bus }),
      (s!"{label} has another multiplicity", change (· == i) fun x => { x with count := .neg (.cur 5) })]
  let zeros := (p.zeros ++ p.kZeros).zipIdx.map fun (z, n) => (s!"constraint {n} is missing", drop z)
  let slots := [("the slot request is silent", change (· == j) fun x => { x with count := .lit 0 }),
    ("the slot request is a provider", change (· == j) fun x => { x with count := .neg j.count }),
    ("the slot request has a free kind", change (· == j) (message · 1 (.cur 5))),
    ("the slot request has another gate", change (· == j) fun x => { x with count := .cur 6 })]
  let all := slots ++ zeros ++ edits p.dataProvides "RecData" ++
    match p.kProvides with
    | some i => edits i "RecK"
    | none => [("RecK is provided", register ⟨83, p.kMessage, .neg (.cur p.dataMult), 0⟩)]
  all.map fun (label, f) => (p.air, s!"{name p}: {label}", f)

/-- The changes of the import row, for its own inventory. -/
private def importMutations : List (Nat × String × (Air → Air)) :=
  let plan := RecItem.importPlan
  let sends (i : Interaction) := change (· == i) fun x => { x with count := .lit 0 }
  let tag : Interaction → Interaction := fun x => { x with message := x.message.set 8 (.lit 69) }
  let field (n : Nat) : Interaction → Interaction :=
    fun x => { x with message := x.message.set (10 + n) (.lit 0) }
  [(56, "the header is not hashed", sends plan.initial),
    (56, "the header has another tag", change (· == plan.initial) tag)] ++
  ((List.range 6).map fun n =>
    (56, s!"header field {n} is not a column", change (· == plan.initial) (field n))) ++
  [(56, "the name is not hashed", sends (Point.rowStep 95 9)),
    (56, "the type is not hashed", sends (Point.rowStep 103 26)),
    (56, "the rules are not requested", sends Slot.Interface.recRequest),
    (56, "the CORE is not requested", sends (Slot.importRequest RecItem.importRoute)),
    (56, "the universe count is free", drop (.mul (.cur 0) (.sub (.cur 3) (.cur 25)))),
    (56, "the K flag is not a bit",
      drop (.mul (.cur 0) (.mul (.cur 80) (.add (.lit (-1)) (.cur 80)))))] ++
  [68, 71, 74, 77, 81].map fun n => (56, s!"column {n} has no bound",
    change (fun i => i.bus == 124 && i.message == [.cur (n + 2)]) fun x => { x with count := .lit 0 })

private def tryAll (check : OracleCircuit → Bool) (key : OracleCircuit)
    (all : List (Nat × String × (Air → Air))) : Except String Nat := do
  let mut tried := 0
  for (air, label, f) in all do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if check (edit key air f) then throw s!"accepted: {label}"
    tried := tried + 1
  return tried

/-- The changes of the three array lookups that count the minor premises of a
direct recursor. -/
private def headerMutations : List (Nat × String × (Air → Air)) :=
  [(5, 10, 98), (1, 32, 33), (2, 32, 33)].flatMap fun (gate, id, first) =>
    let read := GroupedExport.snocRequest gate id first
    [(213, s!"selector {gate} does not read its constructors",
        change (· == read) fun x => { x with count := .lit 0 }),
      (213, s!"selector {gate} reads another length",
        change (· == read) fun x => { x with message := x.message.set 4 (.cur 6) })]

/-- A site that a table lacks: its slot request or one of its constraints. -/
private def siteMutations : List (Nat × String × (Air → Air)) :=
  Provider.all.flatMap fun p =>
    (p.air, s!"{name p}: no slot request", change (· == p.slotRequest) fun x => { x with count := .lit 0 }) ::
      p.zeros.zipIdx.map fun (z, n) => (p.air, s!"{name p}: site constraint {n} is missing", drop z)

/-- The number of rejected keys, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  let extra := [(0, "a provider at no site", register ⟨81, [.cur 0, .lit 0, .lit 0, .lit 0], .neg (.cur 0), 0⟩),
    (0, "a request with a free count", register ⟨83, [.cur 0, .lit 0, .lit 0], .cur 100000, 1⟩),
    (212, "an ordinary provider in another table", register Provider.empty.dataProvides)]
  let first ← tryAll checkInventory key (extra ++ Provider.all.flatMap mutations)
  let imports ← tryAll checkImports key importMutations
  let headers ← tryAll checkHeaders key headerMutations
  return first + imports + headers + (← tryAll checkSites key siteMutations)

/-! ### Rows -/

/-- Cells of a row at the site with an active RecData provider, and with an
active RecK provider at the three sites that have one. -/
def sample (p : Provider) : List (Nat × F) :=
  let shared : List (Nat × F) := [(p.gate, 1), (p.slot + 1, 6), (p.dataMult, 1)]
  shared ++ match p with
  | .imported => [(68, 2), (71, 1), (74, 1), (77, 3), (80, 1), (93, 1), (94, 1)]
  | .ordinary => [(26, 1), (163, 1), (223, 2), (114, 1), (372, 9), (240, 9), (86, 1), (587, 1), (768, 1)]
  | .empty => [(68, 9), (42, 9)]
  | .positive => [(36, 2), (97, 9), (55, 9)]
  | .prop => [(36, 1), (97, 9), (55, 9), (207, 1), (274, 1), (104, 1), (206, 0), (464, 1)]
  | .original => [(136, 2), (139, 3), (142, 1), (220, 6), (236, 9), (191, 9)]
  | .auxiliary => [(125, 2), (128, 3), (131, 1), (218, 6), (234, 9), (183, 9)]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (n, x) => row.set! n x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

private def satisfies (p : Provider) (cells : List (Nat × F)) : Bool :=
  (p.zeros ++ p.kZeros).all fun z => total #[] (frame cells) z == 0

/-- The cells whose change breaks a constraint, with the changed value. -/
private def badCells (p : Provider) : List (Nat × F) :=
  let shared : List (Nat × F) := [(p.gate, 0), (p.slot + 1, 5), (p.slot + 7, 8)]
  shared ++ match p with
  | .imported => [(80, 0), (80, 2), (93, 0)]
  | .ordinary => [(86, 0), (587, 0)]
  | .empty => [(433, 1), (265, 1)]
  | .positive => [(448, 1), (271, 1)]
  | .prop => [(36, 2), (207, 0), (104, 0), (206, 1), (274, 0)]
  | .original => [(220, 7), (142, 0)]
  | .auxiliary => [(218, 7), (131, 0)]

private def tryRows : Except String Nat := do
  let mut tried := 0
  for p in Provider.all do
    unless satisfies p (sample p) do throw s!"{name p}: the sample row is rejected"
    let sum := Swirl.Expr.add (.add p.numParams p.numMotives) p.numMinors
    unless total #[] (frame (sample p)) (.sub p.recPrefix sum) == 0 do
      throw s!"{name p}: the sample row has another prefix"
    for (n, x) in badCells p do
      if satisfies p (sample p ++ [(n, x)]) then throw s!"{name p}: accepted a changed column {n}"
      tried := tried + 1
  return tried

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless found key == providers do
    throw (IO.userError s!"K RecData and RecK providers changed: {found key}")
  unless requested key == requesters do
    throw (IO.userError s!"K RecData and RecK requests changed: {requested key}")
  unless checkInventory key do
    throw (IO.userError "A RecData or RecK provider is not one of the listed sites")
  unless checkImports key do
    throw (IO.userError "The imported recursor row does not compute the listed interface")
  unless checkHeaders key do
    throw (IO.userError "A direct recursor row does not read its array of constructors")
  unless checkSites key do
    throw (IO.userError "A table lacks the slot request or a constraint of a recursor row")
  let keys ← IO.ofExcept ((tryMutations key).mapError fun label =>
    IO.userError s!"K recursor data mutation control failed: {label}")
  let rows ← IO.ofExcept (tryRows.mapError fun label =>
    IO.userError s!"K recursor data row control failed: {label}")
  IO.println s!"Matched {providers.length} RecData and RecK providers in candidateCircuit and rejected \
    {keys} changed keys and {rows} changed rows"

end VLean.K.Family.RecData
