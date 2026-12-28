import Proof.K.Family.Tele
import Proof.K.CandidateSlots

/-! The rules of docs/rules.md §9.3 on a concrete key, with controls. Every
listed constraint, request, range check, provider and multiplicity gate is
dropped in turn, some registers are exchanged, and the inventory must reject
every changed key. Small rows of the three rules pass their whole AIR, and
changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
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

/-- All rules whose layout this development uses. -/
def listed : List Member :=
  telescopeMembers ++ [formation, formationType] ++ occursMembers ++ annotationMembers ++
    Nested.Occur.indMemberMembers

/-- An unlisted provider of the same message. Bus 24 has providers in many
AIRs, which `Slot.checkTypes` classifies. -/
private def extra (m : Member) : List (String × (Air → Air)) :=
  if m.bus = 24 then [] else
    [("extra provider", fun a =>
      { a with interactions := a.interactions ++ [{ m.provider with count := .neg (k 1) }] })]

private def dropped (m : Member) : List (String × (Air → Air)) :=
  m.zeros.zipIdx.map (fun (e, i) => (s!"constraint {i}", dropZero e)) ++
  m.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropSend it)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"range check {i}", dropSplit s)) ++
  [("provider", dropSend m.provider), ("gate of the provider", dropZero m.off)] ++
  extra m

private def changed : List (Nat × String × (Air → Air)) :=
  [(216, "conversion of the domain to the stripped domain", swapSend
      (gated 1 206 21 [c 2, c 29, k 0, c 207]) (gated 1 206 21 [c 2, c 156, k 0, c 207])),
    (216, "sort check of the domain in place of the carried type", swapSend
      (gated 1 206 18 [c 29, c 47, c 218]) (gated 1 206 18 [c 2, c 47, c 218])),
    (216, "parameter at the wrong position", swapSend
      (gated 1 255 8 [c 118, c 115, c 174]) (gated 1 255 8 [c 118, k 0, c 174])),
    (216, "parameter domain that mentions the block", swapSend
      (gated 1 255 47 [c 2, c 63, k 0]) (gated 1 255 47 [c 2, c 63, k 1])),
    (216, "earlier telescope in the other mode", swapSend
      (need 1 76 (telescopeMessage 165 63 118 141 101 111 134 79 195))
      (need 1 76 (telescopeMessage 165 63 118 254 101 111 134 79 195))),
    (216, "domain array with the carried type", swapZero (eq 1 94 (c 2)) (eq 1 94 (c 29))),
    (216, "body opened with the array of all variables", swapSend
      (need 1 10 [c 70, c 56, k 0, c 144]) (need 1 10 [c 70, c 183, k 0, c 144])),
    (216, "index domains from the position after the start", swapZero
      (eq 1 98 (c 236)) (eq 1 98 (c 231))),
    (213, "type checked at the last rank", swapSend
      (need 3 59 [k 1, c 17, c 72, c 60]) (need 3 59 [k 1, c 17, c 60, c 60])),
    (213, "completion of a point span", swapSend
      (need 3 59 [k 1, c 17, c 72, c 60]) (need 3 59 [k 0, c 17, c 72, c 60])),
    (213, "constructor in place of the type", swapZero (eq 3 25 (k 4)) (eq 3 25 (k 5))),
    (213, "type that mentions the block", swapSend
      (need 3 47 [c 27, c 17, k 0]) (need 3 47 [c 27, c 17, k 1])),
    (219, "annotation kept at a matching arity", swapZero
      (on 15 (annotationSum 66)) (on 15 (.sub (annotationSum 66) (k 1)))),
    (219, "annotation stripped to its second argument", swapSend
      (need 16 8 [c 17, k 0, c 66]) (need 16 8 [c 17, k 1, c 66]))]

/-! ### Sample rows -/

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

/-- The empty telescope of record 5 at rank 1. -/
def nilSample : List (Nat × F) :=
  [(0, 1), (29, 5), (31, 2), (45, 1), (46, 1), (266, 1)]

/-- One more binder, of a syntactic product at record 9 with domain 3 and body
4, opened at rank 2 with no shared parameters and no index checks. -/
def snocSample : List (Nat × F) :=
  [(1, 1), (190, 2), (191, 2), (193, 1), (195, 1),
    (125, 9), (126, 6), (127, 3), (128, 4), (79, 9), (165, 9), (2, 3), (29, 3), (156, 3), (70, 4),
    (91, 21), (92, 1), (93, 20), (94, 3), (134, 20), (104, 22), (56, 23), (57, 1), (58, 22), (59, 30),
    (111, 24), (183, 25), (184, 1), (185, 24), (186, 30), (174, 30), (175, 1), (177, 3), (144, 4),
    (198, 1), (204, 1), (221, 1), (227, 1), (248, 1), (267, 1)]

/-- The type at slot 6 of block 2, checked at rank 1 for the span from 2 to 4. -/
def formationSample : List (Nat × F) :=
  [(3, 1), (17, 2), (24, 6), (25, 4), (27, 7), (31, 4), (48, 8), (49, 3), (50, 6),
    (60, 4), (61, 4), (72, 2), (73, 2), (75, 1), (8, 9), (63, 9), (64, 2), (82, 1), (85, 1),
    (476, 1), (477, 1)]

/-- The same binder when the domains from position 1 on are checked as types. -/
def indexCells : List (Nat × F) :=
  [(101, 1), (102, 1), (227, 0), (228, 1), (229, 1), (236, 1), (98, 1), (99, 1), (237, 2), (245, 1)]

/-- The same binder as a shared parameter, whose carried type need not be the
stripped domain. -/
def sharedCells : List (Nat × F) := [(122, 1), (153, 1), (154, 1), (255, 1), (156, 5)]

private def badNil : List (String × List (Nat × F)) :=
  [("local in the empty array", [(39, 1)]), ("domain in the empty array", [(10, 1)]),
    ("open term", [(34, 1)]), ("mode that is not a bit", [(26, 2), (27, 2)]),
    ("rank zero", [(45, 0), (46, 0)])]

private def badSnoc : List (String × List (Nat × F)) :=
  [("cursor that is not a product", [(126, 5)]), ("domain of another product", [(127, 4)]),
    ("body of another product", [(128, 3)]), ("unreduced cursor", [(79, 10)]),
    ("another carried type without a conversion", [(29, 4), (177, 4), (156, 4)]),
    ("another stripped domain", [(156, 4)]), ("earlier telescope at the same rank", [(195, 2)]),
    ("local that is not a variable", [(175, 0)]), ("local with another index", [(176, 1)]),
    ("local with another type", [(177, 4)]), ("open source", [(170, 1)]), ("open result", [(149, 1)]),
    ("variable of the source is not older", [(171, 1)]),
    ("variable of the product is not older", [(131, 1)]),
    ("variable of a local is not older", [(117, 1)]),
    ("parameter without a shared binder", [(122, 1)]),
    ("shared binder without a parameter", [(153, 1), (154, 1), (255, 1)]),
    ("index domain without a check", [(101, 1), (102, 1), (227, 0), (228, 1), (229, 1)]),
    ("index domain without a sort", indexCells ++ [(237, 3)]),
    ("index check at the same rank", indexCells ++ [(245, 2)]),
    ("another last domain", [(94, 4)]), ("another last local", [(186, 31)]),
    ("another substituted variable", [(59, 31)])]

private def badFormation : List (String × List (Nat × F)) :=
  [("constructor slot", [(25, 5)]), ("slot of another rank", [(31, 3)]),
    ("entry that is not a constant", [(49, 4)]), ("entry of another slot", [(50, 7)]),
    ("entry with universes", [(80, 1)]), ("type of no sort", [(64, 6)]), ("unreduced sort", [(8, 10)]),
    ("check at the first rank", [(82, 2)]), ("rank zero", [(72, 0), (73, 0)])]

/-- The setup values. The rules with sample rows do not read them, but other
rules of the same AIR do. -/
private def setup : Array F := Array.replicate 4096 0

/-- Check the candidate's inventory, the sample rows, and every control. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (name, ok) in [("telescope", checkTelescope key), ("type formation", checkFormation key),
      ("occurrence", checkOccurs key), ("annotation", checkAnnotation key),
      ("membership", Nested.Occur.checkIndMember key)] do
    unless ok do throw (IO.userError s!"Mismatch in the {name} rules")
  unless checkInventory key do throw (IO.userError "Family telescope inventory mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Levels.checkAir key &&
      Arrays.checkInventory key && Arrays.checkGet key && Spine.checkInventory key &&
      Instantiation.checkInventory key && JudgmentRouting.checkInventory key &&
      Ranks.checkProviderInventory key && Spans.checkInventory key do
    throw (IO.userError "Store or helper layout mismatch")
  let reject (air : Nat) (label : String) (f : Air → Air) : IO Unit := do
    let some a := key.circuit.airs.find? (·.id == air) | throw (IO.userError s!"Missing AIR {air}")
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
    if checkInventory (edit key air f) then
      throw (IO.userError s!"Family telescope inventory accepted mutation of AIR {air} ({label})")
  let mut count := 0
  for m in listed do
    for (label, f) in dropped m do
      reject m.air s!"selector {m.selector}, bus {m.bus}, {label}" f
      count := count + 1
  for (air, label, f) in changed do
    reject air label f
    count := count + 1
  let samples := [("open-tele-nil", 216, nilSample, badNil), ("open-tele-snoc", 216, snocSample, badSnoc),
    ("open-tele-snoc with an index domain", 216, snocSample ++ indexCells, []),
    ("open-tele-snoc with a shared parameter", 216, snocSample ++ sharedCells, []),
    ("adm-family-type", 213, formationSample, badFormation)]
  let mut rows := 0
  for (rule, air, sample, bad) in samples do
    let some a := key.circuit.airs.find? (·.id == air) | throw (IO.userError s!"Missing AIR {air}")
    unless (row a setup (frame sample)).isSome do
      throw (IO.userError s!"AIR {air} rejected the sample row of {rule}")
    for (label, cells) in bad do
      if (row a setup (frame (sample ++ cells))).isSome then
        throw (IO.userError s!"AIR {air} accepted a changed row of {rule} ({label})")
      rows := rows + 1
  IO.println s!"Matched {listed.length} providers of the type formation and telescope rules"
  IO.println <| s!"Rejected {count} layout mutations and {rows} changed rows; " ++
    s!"accepted {samples.length} sample rows"

end VLean.K.Family.Tele
