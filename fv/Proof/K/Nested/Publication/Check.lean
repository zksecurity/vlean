import Proof.K.Nested.Publication

/-! The inventory of the last ten nested seal rules on a concrete key, with
mutation controls. Every listed constraint, request, range check and provider
of the ten rules is removed once, and the inventory must reject each changed
key. Further controls change one field. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore
open LevelNorm (Member Split on eq need natural)
open Header (Tables MemData contains)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def reject (key : OracleCircuit) (air : Nat) (label : String) (f : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := f original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  if checkInventory (edit key air f) then
    throw (IO.userError s!"Publication inventory accepted mutation ({label})")

private def withoutZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != e) }

private def withoutRead (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != it) }

private def withoutRange (s : Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun it =>
      !(it.count == s.gate && (it.message == [c s.low] || it.message == [c s.high])) }

private def replace (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == old then new else it }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def field (it : Interaction) (n : Nat) (e : Swirl.Expr) : Interaction :=
  { it with message := it.message.set n e }

/-- The ten rules in the order of the contract. -/
def rules : List (String × Member) :=
  [("np-seal-spec-nil", specNil), ("np-seal-spec-ctor-nil", specCtorNil), ("np-seal-spec-ctor-step", specCtorStep),
    ("np-seal-spec-member", specMember), ("np-seal-spec-root", specRoot), ("np-seal-adm", admission),
    ("np-seal-publish-type", publishType), ("np-seal-publish-aux", publishAux),
    ("np-seal-publish-ctor", publishCtor), ("np-seal-publish-rule", publishRule)]

/-- The providers of the chain buses with their rules. -/
def providers : List (Member × Interaction) :=
  ([specNil, specCtorNil, specCtorStep, specMember, specRoot].map fun m => (m, m.provider)) ++
    outerRows.map (fun m => (m, gives m)) ++
    [(admission, anchor), (publishType, typeStart), (publishAux, auxStart), (publishCtor, gives publishCtor),
      (publishRule, gives publishRule)]

private def removals (key : OracleCircuit) : IO Nat := do
  let mut count := 0
  for (name, m) in rules do
    for (e, n) in m.zeros.zipIdx do
      reject key 242 s!"{name}: constraint {n}" (withoutZero e)
    for (it, n) in m.reads.zipIdx do
      reject key 242 s!"{name}: request {n} on bus {it.bus}" (withoutRead it)
    for (s, n) in m.splits.zipIdx do
      reject key 242 s!"{name}: range check {n}" (withoutRange s)
    count := count + m.zeros.length + m.reads.length + m.splits.length
  return count

/-- A chain provider with a changed key, a changed state or a free count, and
a second provider on another AIR. -/
private def providerControls (key : OracleCircuit) : IO Nat := do
  let mut count := 0
  for (m, it) in providers do
    let label := s!"selector {m.selector} on bus {it.bus}"
    reject key 242 s!"{label}: other first rank" (replace it (field it 1 (k 0)))
    reject key 242 s!"{label}: other state" (replace it (field it (it.message.length - 2) (k 0)))
    reject key 242 s!"{label}: free count" (replace it { it with count := .neg (c 0) })
    reject key 8 s!"{label}: other AIR" (register it)
    count := count + 4
  for m in [specNil, specCtorNil, specCtorStep, specMember, specRoot] do
    reject key 242 s!"selector {m.selector}: multiplicity off the row" (withoutZero m.off)
    count := count + 1
  return count

private def fieldControls (key : OracleCircuit) : IO Nat := do
  let swaps : List (String × Interaction × Interaction) :=
    [("constructor name is the slot address", GroupedExport.compressStep 48 193 71 201,
        GroupedExport.compressStep 48 193 79 201),
      ("member absorbs the prior state again", GroupedExport.compressStep 49 155 163 171,
        GroupedExport.compressStep 49 155 155 171),
      ("certificate of another first rank", need 51 408 [c 56, c 74], need 51 408 [c 56, c 98]),
      ("recursor address with the inductive role", headerCall 52 [k 54, k 2, c 121, k 0, k 0, k 0, k 0, k 0] 391,
        headerCall 52 [k 54, k 0, c 121, k 0, k 0, k 0, k 0, k 0] 391),
      ("constructor address without its index", headerCall 54 [k 54, k 1, c 128, c 134, k 0, k 0, k 0, k 0] 423,
        headerCall 54 [k 54, k 1, c 128, k 0, k 0, k 0, k 0, k 0] 423),
      ("interface root of another rank", ⟨139, c 236 :: digest 359, recAddress.open_, 1⟩,
        ⟨139, c 160 :: digest 359, recAddress.open_, 1⟩)]
  for (label, old, new) in swaps do
    reject key 242 label (replace old new)
  let some a := key.circuit.airs[242]? | throw (IO.userError "Missing AIR 242")
  let declarations := a.interactions.filter (·.bus == 26)
  unless declarations.length == 4 do
    throw (IO.userError "AIR 242 has another number of declaration providers")
  for it in declarations do
    reject key 242 "declaration at another rank" (replace it (field it 1 (c 0)))
  return swaps.length + declarations.length

/-- The inventory holds on the key, and it rejects the changed keys. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  let some a := key.circuit.airs[242]? | throw (IO.userError "Missing AIR 242")
  for (name, m) in rules do
    unless contains m a do throw (IO.userError s!"The row of {name} differs from the inventory")
  for (bus, listed) in sites do
    unless GroupedExport.checkBus bus listed key do throw (IO.userError s!"Bus {bus} has another provider")
  unless checkDeclarations a do throw (IO.userError "A declaration provider names another slot or rank")
  unless checkInventory key do throw (IO.userError "Publication inventory failed")
  let removed ← removals key
  let changed ← providerControls key
  let fields ← fieldControls key
  IO.println s!"Matched the ten publication rules of AIR 242 and buses 402 and 409 to 413; rejected {
    removed + changed + fields} changed keys"

/-! ## The premises of the binding theorem hold together -/

private def d (x : F) : Digest := [x, 0, 0, 0, 0, 0, 0, 0]
private def exampleFrame : Frame := ⟨#[], #[], #[], false, false⟩

/-- One member at slot 7 with type 9 and without constructors. -/
private def exampleTables : Tables :=
  ⟨[{ slot := 7, numIndices := 0, type := 9, typeR := 9, ctors := [] }], []⟩

private def exampleEvents : List Event :=
  [((7, [7, 4, 0, 9, 0, 0, 0, 1] ++ (d 21 ++ d 22)), 1), ((55, 0 :: 9 :: d 23), 1), ((78, [0, 9, 3]), 1),
    ((38, [5, 0, 3, 0]), 1)]

private def exampleLog : Log :=
  [⟨zero, [53, 0, 0, 0, 0, 0, 0, 0], d 101⟩, ⟨d 101, d 21, d 102⟩, ⟨d 102, d 23, d 103⟩,
    ⟨zero, [52, 0, 0, 1, 0, 0, 0, 0], d 104⟩, ⟨d 104, d 103, d 105⟩]

private theorem example_opens : RootOpens exampleLog exampleEvents exampleFrame exampleTables (d 105) 5 := by
  refine ⟨[(d 103, 3)], .cons ⟨⟨d 21, d 23, 3⟩, [], ⟨⟨0, 1, d 22, 0, 0, 0, ?_⟩, ?_, ?_, rfl⟩, .nil, ?_, .nil⟩ .nil, ?_,
    .snoc (xs := []) .nil ?_⟩
  · decide
  · decide
  · decide
  · exact .step (next := d 101) (by decide) (.step (next := d 102) (by decide) (.step (by decide) .done))
  · exact .step (next := d 104) (by decide) (.step (by decide) .done)
  · decide

/-- A log without collisions opens a block root to a nonempty table. -/
example : ¬Bad exampleLog ∧
    ∃ ps, List.Forall₂ (MemberRecords exampleEvents 0) exampleTables.members ps ∧ ps ≠ [] := by
  have good : ¬Bad exampleLog := by
    unfold Bad
    decide
  refine ⟨good, ?_⟩
  obtain ⟨_, _, ps, left, _⟩ := RootOpens.binds good example_opens example_opens
  refine ⟨ps, left, ?_⟩
  rintro rfl
  cases left

end VLean.K.Nested.Publication
