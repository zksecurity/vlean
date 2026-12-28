import Proof.K.Family.Visibility
import Proof.K.CandidateSlots

/-! The rows behind visible fields on a concrete key, with controls. Every
listed constraint, request, range check, gate and provider is dropped in turn,
some registers are exchanged, and the inventory must reject every changed key.
A constructor row and a closing row pass their whole AIRs, so the premises of
`visible_of_row` on the row itself are satisfiable, and changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Visibility
open Swirl
open LevelNorm (Member Split on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The checks of `Checks` that are not in the judgment inventory. -/
def checkAll (key : OracleCircuit) : Bool :=
  checkInventory key && Fields.checkInventory key && Levels.Predicates.checkInventory key &&
    Direct.checkHelpers key

theorem Checks.of_checkAll {key : OracleCircuit} (inv : Judgment.Inventory key)
    (checked : checkAll key = true) : Checks key := by
  simp only [checkAll, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨rows, fields⟩, predicates⟩, helpers⟩ := checked
  exact .of_inventory inv rows fields predicates helpers

private def rules : List (String × Member) :=
  [("close-pi-nil", closeNil), ("close-pi-snoc", closeSnoc), ("chain start", chainStart),
    ("family-ctor", constructor)]

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
    airs := key.circuit.airs.map fun a => if a.id == air then f a else a } }

private def dropZero (e : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.filter (· != e) }

private def dropSend (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != it) }

private def swapZero (e e' : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.map fun z => if z == e then e' else z }

private def swapSend (it it' : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if i == it then it' else i }

private def dropSplit (s : Split) (a : Air) : Air :=
  dropZero (s.gate *ₑ .sub s.value (c s.low +ₑ c s.high *ₑ k 65536)) a

/-- Drop the lookups of one limb. -/
private def dropLimb (limb : Nat) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (·.message != [c limb]) }

private def dropped (m : Member) : List (String × (Air → Air)) :=
  [("provider", dropSend m.provider), ("gate", dropZero m.off)] ++
  m.zeros.zipIdx.map (fun (e, i) => (s!"constraint {i}", dropZero e)) ++
  m.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropSend it)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"range check {i}", dropSplit s)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"low limb {i}", dropLimb s.low)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"high limb {i}", dropLimb s.high))

private def changed : List (String × Nat × (Air → Air)) :=
  [("motive applied to other indices", 212, swapSend (need 1 61 [c 250, c 361, c 11])
      (need 1 61 [c 250, c 134, c 11])),
    ("fold over other indices", 212,
      swapSend (need 1 66 [c 31, c 113, c 103, c 361, c 199, c 110, c 456])
        (need 1 66 [c 31, c 113, c 103, c 134, c 199, c 110, c 456])),
    ("closing over the fields only", 212, swapSend (need 1 62 [c 225, c 218, c 234])
      (need 1 62 [c 225, c 113, c 234])),
    ("closing without the motive", 212, swapSend (need 1 62 [c 225, c 218, c 234])
      (need 1 62 [c 69, c 218, c 234])),
    ("hypotheses above the prefix only", 212, swapSend (need 1 64 [c 141, c 292 +ₑ c 462])
      (need 1 64 [c 141, c 292])),
    ("binders without the hypotheses", 212, swapSend (need 1 60 [c 113, c 141, c 218])
      (need 1 60 [c 113, c 113, c 218])),
    ("application replaced in the result", 212, swapZero (eq 1 227 (c 11)) (eq 1 227 (c 250))),
    ("abstraction of another array", 218, swapSend (need 1 11 [c 44, c 25, c 41, k 0, c 32])
      (need 1 11 [c 44, c 94, c 41, k 0, c 32])),
    ("Pi over the unabstracted body", 218, swapZero (eq 1 79 (c 32)) (eq 1 79 (c 44))),
    ("another provider of closings", 212, fun a =>
      { a with interactions := a.interactions ++ [closeNil.provider] }),
    ("another provider of chains", 218, fun a =>
      { a with interactions := a.interactions ++ [constructor.provider] })]

/-- A constructor with one field, at rank and ready rank one. The field bound
two exceeds the prefix bound one. -/
private def constructorRow : List (Nat × F) :=
  [(1, 1), (11, 20), (69, 21), (79, 3), (88, 3), (117, 1), (119, 2), (167, 5), (173, 1), (210, 1),
    (212, 30), (226, 4), (227, 20), (228, 21), (234, 30), (292, 1), (317, 1), (318, 1), (416, 2),
    (424, 1), (425, 1), (447, 1), (461, 1), (462, 1), (463, 1), (468, 1), (470, 1), (472, 1),
    (474, 1), (476, 1), (522, 1), (523, 1), (565, 1), (622, 1)]

/-- One closing step over the variable 3 of depth one. The body 8 has free
variable bound one. -/
private def closeRow : List (Nat × F) :=
  [(1, 1), (26, 1), (27, 1), (28, 3), (32, 8), (38, 1), (41, 1), (42, 1), (44, 7), (53, 1),
    (69, 5), (76, 9), (77, 6), (79, 8), (85, 3), (86, 1), (87, 1), (95, 1), (96, 5), (97, 3)]

private def badRows : List (String × Nat × List (Nat × F)) :=
  [("result is not an application", 212, constructorRow ++ [(226, 5)]),
    ("result without the motive application", 212, constructorRow ++ [(227, 21)]),
    ("smaller bound for the hypotheses", 212, constructorRow ++ [(461, 0), (462, 0)]),
    ("bound with a free offset", 212, constructorRow ++ [(462, 0)]),
    ("fold at the row's own rank", 212, constructorRow ++ [(456, 1), (472, 0)]),
    ("variable left at the binder's level", 218, closeRow ++ [(38, 2)]),
    ("binder is not a variable", 218, closeRow ++ [(86, 2)]),
    ("another variable is abstracted", 218, closeRow ++ [(28, 4)]),
    ("two variables are abstracted", 218, closeRow ++ [(54, 1)]),
    ("Pi over another body", 218, closeRow ++ [(79, 7)])]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 791 0)
  ⟨cur, cur, #[], false, false⟩

/-- Check the inventory of the candidate, the sample rows under the given
setup values, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  unless Judgment.Normal.checkBus key 62 closeMembers do
    throw (IO.userError "Closing mismatch at bus 62")
  unless Judgment.Normal.checkBus key 71 chainMembers do
    throw (IO.userError "Constructor chain mismatch at bus 71")
  unless checkAll key do throw (IO.userError "Helper mismatch for visible fields")
  let mut count := 0
  let edits := rules.flatMap (fun (rule, m) =>
      (dropped m).map fun (label, f) => (s!"{rule}, {label}", m.air, f)) ++ changed
  for (label, air, f) in edits do
    let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
    if checkInventory (edit key air f) then
      throw (IO.userError s!"Visibility inventory accepted mutation ({label})")
    count := count + 1
  for (label, air, cells) in
      [("family-ctor", 212, constructorRow), ("close-pi-snoc", 218, closeRow)] do
    let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
    unless (row a params (frame cells)).isSome do
      throw (IO.userError s!"AIR {air} rejected the sample row of {label}")
  for (label, air, cells) in badRows do
    let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
    if (row a params (frame cells)).isSome then
      throw (IO.userError s!"AIR {air} accepted a changed row ({label})")
  IO.println <| s!"Matched {rules.length} rules behind visible constructor fields; rejected " ++
    s!"{count} layout mutations and {badRows.length} changed rows; accepted 2 sample rows"

end VLean.K.Family.Visibility
