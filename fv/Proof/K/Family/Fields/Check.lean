import Proof.K.Family.Fields
import Proof.K.CandidateSlots

/-! The constructor field fold on a concrete key, with controls. Every listed
constraint, request, range check, gate and provider of the fold, the
comparison rules, both comparison boundaries and the containment rules is
dropped in turn, some registers are exchanged, and the inventory must reject
every changed key. A small row of each field rule passes the whole AIR, and
changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl
open LevelNorm (Member Split on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The checks of this rule that are not in the judgment inventory. -/
def checkAll (key : OracleCircuit) : Bool := checkInventory key && checkExport key

/-- Every rule whose layout the two checks read. -/
def rules : List (String × Member) :=
  [("fields-nil", nil), ("fields-prop", prop), ("fields-snoc", snoc),
    ("leq import", imported), ("leq export", exported)] ++
  comparisons.zipIdx.map (fun (m, i) => (s!"comparison {i}", m)) ++
  Nested.RootWalk.containsMembers.zipIdx.map (fun (m, i) => (s!"contains {i}", m))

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
  [("comparison reversed", 232, swapSend (need 2 22 [c 38, k 0, c 52, k 0, c 121])
      (need 2 22 [c 52, k 0, c 38, k 0, c 121])),
    ("comparison with an offset", 232, swapSend (need 2 22 [c 38, k 0, c 52, k 0, c 121])
      (need 2 22 [c 38, k 1, c 52, k 0, c 121])),
    ("zero test of the field's universe", 232, swapSend (need 1 16 [c 52]) (need 1 16 [c 38])),
    ("type of the field variable", 232, swapSend (need 2 18 [c 3, c 12, c 112])
      (need 2 18 [c 95, c 12, c 112])),
    ("visibility among the fields", 232, swapSend (need 2 68 [c 76, c 95, c 92])
      (need 2 68 [c 45, c 95, c 92])),
    ("premise at the row's own rank", 232,
      swapSend (need 2 66 [c 21, c 59, c 69, c 76, c 52, c 66, c 109])
        (need 2 66 [c 21, c 59, c 69, c 76, c 52, c 66, c 104])),
    ("premise about other indices", 232,
      swapSend (need 1 66 [c 21, c 59, c 69, c 76, c 52, c 66, c 109])
        (need 1 66 [c 21, c 59, c 69, c 45, c 52, c 66, c 109])),
    ("domain is the field variable", 232, swapZero (eq 2 31 (c 3)) (eq 2 31 (c 95))),
    ("bit copied from the premise", 232, swapZero (eq 2 35 (c 125)) (eq 2 35 (c 66))),
    ("empty fold sends a free bit", 232, fun a =>
      { a with interactions := a.interactions.map fun it =>
        if it == nil.provider then { it with message := [c 3, c 17, c 10, c 31, c 24, c 25, c 38] }
        else it }),
    ("import at a free rank", 44, fun a =>
      { a with interactions := a.interactions.map fun it =>
        if it == imported.provider then { it with message := [c 2, c 4, c 3, c 5, c 6] }
        else it }),
    ("export of another comparison", 45, swapSend (need 0 22 [c 7, c 9, c 8, c 10, c 2])
      (need 0 22 [c 8, c 9, c 7, c 10, c 2])),
    ("another provider of fields", 230, fun a =>
      { a with interactions := a.interactions ++ [nil.provider] }),
    ("another provider of comparisons", 232, fun a =>
      { a with interactions := a.interactions ++ [imported.provider] })]

/-- The empty fold at rank one. Every other cell is zero. -/
private def nilRow : List (Nat × F) := [(0, 1), (38, 1), (39, 1)]

/-- One more field: the variable 7 of type 9, whose type 8 is the sort of the
zero level 4. The rank is 2, and the premises have rank at most 1. -/
private def stepRow : List (Nat × F) :=
  [(3, 9), (12, 8), (28, 11), (29, 1), (30, 6), (31, 9), (35, 1), (36, 1), (38, 4), (43, 1),
    (45, 10), (46, 1), (47, 5), (48, 7), (59, 5), (66, 1), (67, 1), (69, 6), (83, 8), (84, 2),
    (85, 4), (95, 7), (96, 1), (104, 2), (105, 2), (107, 1), (109, 1), (112, 1), (115, 1)]

private def propRow : List (Nat × F) := (1, 1) :: stepRow ++ [(122, 1)]

private def snocRow : List (Nat × F) := (2, 1) :: stepRow ++ [(121, 1), (125, 1)]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 256 0)
  ⟨cur, cur, #[], false, false⟩

/-- Changes that both step rows must reject. -/
private def badSteps : List (String × List (Nat × F)) :=
  [("field is not a variable", [(96, 2)]), ("type is not a sort", [(84, 3)]),
    ("sort of another level", [(85, 3)]), ("type differs from the sort", [(12, 3)]),
    ("another domain", [(31, 8)]), ("another field", [(48, 6)]), ("another prefix", [(47, 4)]),
    ("another prefix of domains", [(30, 5)]), ("bit cleared", [(35, 0), (36, 0)]),
    ("bit kept for a hidden field", [(43, 0)]),
    ("bit kept after a cleared bit", [(66, 0), (67, 0)]),
    ("premise at the row's own rank", [(109, 2)]), ("typing at the row's own rank", [(112, 2)])]

private def badRows : List (String × List (Nat × F)) :=
  [("empty fold with a field", nilRow ++ [(18, 1)]),
    ("empty fold with a domain", nilRow ++ [(11, 1)]),
    ("empty fold at rank zero", nilRow ++ [(38, 0), (39, 0)]),
    ("comparison at the row's own rank", snocRow ++ [(121, 2)]),
    ("two rules at once", propRow ++ [(2, 1)])] ++
  badSteps.map (fun (label, cells) => (s!"prop, {label}", propRow ++ cells)) ++
  badSteps.map (fun (label, cells) => (s!"snoc, {label}", snocRow ++ cells))

/-- Check the inventory of the candidate, the sample rows under the given
setup values, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  unless checkFields key do throw (IO.userError "Field fold mismatch at bus 66")
  unless checkComparisons key do throw (IO.userError "Comparison mismatch at bus 22")
  unless Nested.RootWalk.checkContains key do
    throw (IO.userError "Containment mismatch at bus 68")
  unless checkExport key do throw (IO.userError "Comparison export mismatch in AIR 45")
  let mut count := 0
  for (rule, m) in rules do
    let some a := key.circuit.airs[m.air]? | throw (IO.userError s!"Missing AIR {m.air}")
    if checkAll (edit key m.air fun a => { a with zeros := [], interactions := [] }) then
      throw (IO.userError s!"Field inventory accepted an empty AIR {m.air}")
    for (label, f) in dropped m do
      let altered := f a
      if altered.zeros == a.zeros && altered.interactions == a.interactions then
        throw (IO.userError s!"Mutation left AIR {m.air} unchanged ({rule}, {label})")
      if checkAll (edit key m.air f) then
        throw (IO.userError s!"Field inventory accepted mutation ({rule}, {label})")
      count := count + 1
  for (label, air, f) in changed do
    let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
    if checkAll (edit key air f) then
      throw (IO.userError s!"Field inventory accepted mutation ({label})")
    count := count + 1
  let some a := key.circuit.airs[232]? | throw (IO.userError "Missing AIR 232")
  for (label, cells) in [("nil", nilRow), ("prop", propRow), ("snoc", snocRow)] do
    unless (row a params (frame cells)).isSome do
      throw (IO.userError s!"AIR 232 rejected the sample row of {label}")
  for (label, cells) in badRows do
    if (row a params (frame cells)).isSome then
      throw (IO.userError s!"AIR 232 accepted a changed row ({label})")
  IO.println <| s!"Matched {rules.length} rules of the constructor field fold and its comparisons"
  IO.println <| s!"Rejected {count} layout mutations and {badRows.length} changed rows; " ++
    "accepted 3 sample rows"

end VLean.K.Family.Fields
