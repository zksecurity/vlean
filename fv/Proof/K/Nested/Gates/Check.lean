import Proof.K.Nested.Gates
import Proof.K.CandidateSlots

/-! The inventory of the seal gates on a concrete key, with negative
controls. A control changes one register or constraint of one AIR, and the
inventory must reject the changed key. For the sixteen seal rows the listing
is also complete: these selectors gate no other constraint or request. -/

set_option autoImplicit false
namespace VLean.K.Nested.Gates
open Swirl
open LevelNorm (Member Split eq need natural on)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `Checks` as one computable check. -/
def checkAll (key : OracleCircuit) : Bool :=
  checkInventory key && Header.checkInventory key && View.checkDataRanks key &&
    Judgment.Projection.checkTail key && Spine.checkInventory key && Substitution.checkNever key

theorem checks_of_test {key : OracleCircuit} (checked : checkAll key = true) : Checks key := by
  simp only [checkAll, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨rows, header, ranks, tails, spines, never⟩ := checked
  exact ⟨rows, header, ranks, tails, spines, never⟩

/-! ## Completeness of the sixteen rows -/

private def splitEquation (s : Split) : Swirl.Expr :=
  s.gate *ₑ (s.value -ₑ (c s.low +ₑ (c s.high *ₑ k 65536)))

/-- The constraints and unit requests gated by the selector of `m` are the
listed ones, the bit constraint and the range checks. -/
def complete (m : Member) (a : Air) : Bool :=
  let gate := c m.selector
  let known := m.zeros ++ m.splits.map splitEquation ++ [gate *ₑ (gate -ₑ k 1)]
  let requests := m.reads ++ m.splits.flatMap fun s =>
    [need m.selector 0 [c s.low], need m.selector 124 [c s.high]]
  (a.zeros.all fun z => match z with
    | .mul g _ => g != gate || known.contains z
    | _ => true) &&
  a.interactions.all fun it => it.count != gate || requests.contains it

/-! ## Negative controls -/

private def dropRead (i : Interaction) (a : Air) : Air := { a with interactions := a.interactions.erase i }

private def dropZero (e : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.erase e }

private def swapRead (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == old then new else i }

private def dropBound (s : Split) (a : Air) : Air :=
  { a with interactions := a.interactions.filter fun it =>
      !(it.count == s.gate && (it.message == [c s.low] || it.message == [c s.high])) }

private def add (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def changed (a b : Air) : Bool := a.zeros != b.zeros || a.interactions != b.interactions

private def reject (key : OracleCircuit) (index : Nat) (label : String) (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[index]? | throw (IO.userError s!"Missing AIR {index}")
  let altered := edit air
  unless changed air altered do throw (IO.userError s!"Mutation left AIR {index} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == index then altered else a
  if checkInventory { key with circuit := { key.circuit with airs } } then
    throw (IO.userError s!"Gate inventory accepted mutation ({label})")

private def groupRead (sel : Nat) (group : F) : Interaction := need sel 407 [c 56, c 63, k group]

private def mutations : List (String × (Air → Air)) := [
  ("certificate without the class group", dropRead (groupRead 45 3)),
  ("certificate reads the header group twice", swapRead (groupRead 45 9) (groupRead 45 0)),
  ("certificate at another first rank", swapRead (groupRead 45 4) (need 45 407 [c 56, k 0, k 4])),
  ("members gate closed at no member", swapRead (need 36 414 [c 56, c 63, c 69]) (need 36 414 [c 56, c 63, k 0])),
  ("members gate closed at the auxiliary count",
    swapRead (need 36 414 [c 56, c 63, c 69]) (need 36 414 [c 56, c 63, c 75])),
  ("constructor gate without the recursive flag", dropRead (need 37 406 [c 56, c 63, k 0, k 0, c 108])),
  ("recursive flag from the second member",
    swapRead (need 37 406 [c 56, c 63, k 0, k 0, c 108]) (need 37 406 [c 56, c 63, k 1, k 0, c 108])),
  ("class gate requests the generator", swapRead (need 38 349 [c 56, c 63]) (need 38 371 [c 56, c 63])),
  ("root gate without the seeds", dropRead (need 39 416 [c 56, c 63, c 78])),
  ("seeds closed at the member count",
    swapRead (need 39 416 [c 56, c 63, c 78]) (need 39 416 [c 56, c 63, c 69])),
  ("iota gate starts at the second recursor",
    swapRead (need 43 394 [c 56, c 63, c 87, k 0]) (need 43 394 [c 56, c 63, c 87, k 1])),
  ("auxiliary gate closed at no recursor",
    swapRead (need 44 417 [c 56, c 63, c 75]) (need 44 417 [c 56, c 63, k 0])),
  ("auxiliary gate without the header", dropRead (Header.scalars 44 okColumns)),
  ("group row of another group", fun a => { a with interactions := a.interactions.map fun it =>
    if it == okAux.provider then { it with message := [c 56, c 63, k 0] } else it }),
  ("seed loop skips a class", fun a => { a with interactions := a.interactions.map fun it =>
    if it == seedOutside.provider then { it with message := [c 56, c 66, k 2 +ₑ c 63] } else it }),
  ("outside class without a seed", dropRead (need 32 302 [c 56, c 66, c 63])),
  ("seed of another class", swapRead (need 32 302 [c 56, c 66, c 63]) (need 32 302 [c 56, c 66, k 0])),
  ("member step at a class without a member", dropZero (on 31 (c 127))),
  ("member code has no zero test", dropZero (on 31 ((c 121 *ₑ c 128) -ₑ (k 1 +ₑ (c 127 *ₑ k (-1)))))),
  ("auxiliary step without its source", dropRead (need 34 238 [c 59, c 66, c 56, c 84, c 72, c 69])),
  ("auxiliary step reads an original recursor",
    swapRead (need 34 228 [c 59, c 66, c 56 +ₑ c 78, c 156, c 150, c 180, c 153, c 183, c 138, c 141])
      (need 34 228 [c 59, c 66, c 56, c 156, c 150, c 180, c 153, c 183, c 138, c 141])),
  ("rule table closed at no rule",
    swapRead (need 34 239 [c 59, c 66, c 56, c 153]) (need 34 239 [c 59, c 66, c 56, k 0])),
  ("source may be a member of the block", dropRead (need 16 46 [c 136, c 66, k 0])),
  ("source rule count is free", dropZero (eq 16 178 (c 97))),
  ("source head is free", dropZero (eq 16 120 (c 136))),
  ("source may be a later block", dropBound (Header.splitAt 16 ((k (-1) +ₑ c 260) +ₑ (c 267 *ₑ k (-1))) 268)),
  ("rule names another constructor", swapRead (need 17 86 [c 66, c 120, c 111]) (need 17 86 [c 66, c 120, k 0])),
  ("rule states its own field count",
    swapRead (need 17 85 [c 66, c 105, c 150, c 204]) (need 17 85 [c 66, c 105, k 0, c 204])),
  ("large block with any sort", dropRead neverRead),
  ("large elimination asks for any answer", swapRead neverRead { neverRead with message := [c 195, k 0] }),
  ("parameter count is free", dropZero (eq 0 143 (c 121))),
  ("propositional flag is free", dropZero (eq 0 96 (c 220)))]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  let some air := key.circuit.airs[242]? | throw (IO.userError "Missing AIR 242")
  let members := buses.flatMap (·.2)
  for m in members do
    unless m.matches air do throw (IO.userError s!"Gate layout mismatch at selector {m.selector}")
  unless Header.contains headerRow air do throw (IO.userError "Header row mismatch at selector 0")
  for m in gates do
    unless complete m air do throw (IO.userError s!"Unlisted condition at selector {m.selector}")
  unless gates.map (·.selector) == [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] do
    throw (IO.userError "The seal rows are not the selectors 30 to 45")
  unless checkInventory key do throw (IO.userError "Gate bus routing mismatch")
  unless checkAll key && Compare.checkHelpers key do
    throw (IO.userError "Gate helper, header or rank layout mismatch")
  for (label, edit) in mutations do reject key 242 label edit
  -- Every listed condition of every row is needed for its match.
  let mut dropped := 0
  for m in members do
    for edit in m.zeros.map dropZero ++ m.reads.map dropRead ++ m.splits.map dropBound do
      if m.matches (edit air) then
        throw (IO.userError s!"The row at selector {m.selector} matched without one of its conditions")
      dropped := dropped + 1
  for edit in headerRow.zeros.map dropZero ++ headerRow.reads.map dropRead ++ headerRow.splits.map dropBound do
    if Header.contains headerRow (edit air) then
      throw (IO.userError "The header row matched without one of its conditions")
    dropped := dropped + 1
  for m in gates do
    if complete m (add (need m.selector 5 [c 0]) air) then
      throw (IO.userError s!"The listing of selector {m.selector} accepted an unlisted request")
  for (bus, rows) in buses do
    for m in rows.take 1 do
      reject key 242 s!"unlisted provider on bus {bus}" (add { m.provider with count := .neg (c 0) })
      reject key 0 s!"provider of another AIR on bus {bus}" (add m.provider)
  IO.println <| s!"Matched {gates.length} complete seal rows, {members.length - gates.length} auxiliary " ++
    s!"providers and the header row, and rejected {mutations.length} mutations, {dropped} single omissions " ++
    s!"and {2 * buses.length} unlisted providers"

end VLean.K.Nested.Gates
