import Proof.K.Family.Member
import Proof.K.CandidateSlots

/-! The member rule of docs/rules.md §9.3 on a concrete key, with controls.
Every listed constraint, request, range check, provider and multiplicity gate
is dropped in turn, some registers are exchanged, and the inventory must
reject every changed key. Small rows of the rule pass the whole AIR, and
changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl
open LevelNorm (Split on eq need)
open Tele (gated gatedSplit gatedEq no)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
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

/-- All rules whose layout this development lists. -/
def listed : List LevelNorm.Member := [member, memberContext, closeNil, closeSnoc]

private def dropped (m : LevelNorm.Member) : List (String × (Air → Air)) :=
  m.zeros.zipIdx.map (fun (e, i) => (s!"constraint {i}", dropZero e)) ++
  m.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropSend it)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"range check {i}", dropSplit s)) ++
  [("provider", dropSend m.provider), ("gate of the provider", dropZero m.off),
    ("extra provider", fun a =>
      { a with interactions := a.interactions ++ [{ m.provider with count := .neg (k 1) }] })]

private def changed : List (Nat × String × (Air → Air)) :=
  [(212, "index domains from the last parameter on", swapSend
      (need 0 76 [c 354, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393])
      (need 0 76 [c 354, c 22, c 341, k 0, c 223, c 79, c 69, c 363, c 393])),
    (212, "former opened in raw mode", swapSend
      (need 0 76 [c 354, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393])
      (need 0 76 [c 354, c 22, c 341, k 1, k 1 +ₑ c 223, c 79, c 69, c 363, c 393])),
    (212, "original type opened", swapSend
      (need 0 76 [c 354, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393])
      (need 0 76 [c 32, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393])),
    (212, "first member with the shared parameters", swapZero
      (gatedEq 0 (no 392) (c 341) (c 219)) (gatedEq 0 (c 392) (c 341) (c 219))),
    (212, "indices above the parameters only", swapSend
      (need 0 64 [c 110, c 232]) (need 0 64 [c 110, c 225])),
    (212, "universes without the shift", swapSend
      (need 0 48 [c 348, c 124]) (need 0 48 [c 348, k 0])),
    (212, "motive at the wrong position", swapSend
      (need 0 8 [c 202, c 89, c 166]) (need 0 8 [c 202, k 0, c 166])),
    (212, "motive over all variables", swapSend
      (need 0 62 [c 184, c 110, c 193]) (need 0 62 [c 184, c 79, c 193])),
    (212, "recursor without the major premise", swapSend
      (need 0 62 [c 53, c 136, c 278]) (need 0 62 [c 53, c 110, c 278])),
    (212, "recursor over the parameters only", swapSend
      (need 0 62 [c 278, c 226, c 236]) (need 0 62 [c 278, c 219, c 236])),
    (212, "check of the former in place of the recursor", swapSend
      (need 0 18 [c 236, c 260, c 477]) (need 0 18 [c 32, c 260, c 477])),
    (212, "motive's sort of the other elimination", swapZero
      (eq 0 471 (c 124)) (eq 0 471 (no 124))),
    (212, "K flag without the test for one member", swapZero
      (on 0 (c 462 *ₑ c 458 -ₑ c 463)) (on 0 (c 462 -ₑ c 463))),
    (218, "product closed as a lambda", swapZero (eq 1 77 (k 6)) (eq 1 77 (k 5))),
    (218, "rest closed on the lambda bus", swapSend
      (need 1 62 [c 76, c 69, c 60]) (need 1 63 [c 76, c 69, c 60]))]

/-! ### Sample rows -/

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

/-- The only member of a block without constructors and universe parameters,
with small elimination: the type at slot 1, its recursor at slot 2, the
former's checks at rank 0, `ready` 1 and the last rank 2. -/
def sample : List (Nat × F) :=
  [(0, 1), (22, 10), (26, 1), (458, 1), (29, 1), (30, 4), (36, 2), (233, 2), (234, 6), (240, 2),
    (102, 3), (103, 1), (304, 3), (305, 2), (348, 40), (93, 3), (94, 1), (95, 40),
    (326, 2), (318, 21), (117, 21), (327, 21), (387, 1), (390, 1), (392, 1), (219, 30), (341, 28),
    (372, 2), (373, 2), (375, 1), (257, 1), (258, 1), (394, 1), (402, 1), (404, 1),
    (363, 22), (325, 22), (396, 1), (461, -1), (288, 3), (289, 2), (290, 29), (312, 29),
    (166, 31), (167, 1), (169, 23), (193, 23), (127, 27), (128, 1), (130, 24), (150, 24),
    (175, 25), (176, 2), (184, 32), (185, 6), (186, 24), (187, 25), (2, 26), (54, 4), (55, 26),
    (56, 27), (144, 1), (146, 27), (147, 1), (261, 2), (478, 1), (553, 1), (554, 1), (607, 1),
    (699, 1), (779, 1), (780, 1)]

/-- The second member of a block with two members, which shares the parameters. -/
def laterCells : List (Nat × F) :=
  [(89, 1), (90, 1), (390, 0), (391, 1), (392, 0), (341, 30), (26, 2), (458, 0), (459, 1)]

/-- Large elimination: one more universe parameter for the recursor. -/
def largeCells : List (Nat × F) := [(124, 1), (125, 1), (235, 1), (316, 1), (471, 1)]

/-- One constructor without fields in a proposition: the recursor has K. -/
def kCells : List (Nat × F) :=
  [(66, 1), (338, 1), (408, 1), (460, 1), (461, 0), (462, 1), (463, 1), (122, 1), (464, 1), (86, 1),
    (87, 1), (587, 1), (768, 1)]

private def badRows : List (String × List (Nat × F)) :=
  [("constructor slot", [(30, 5)]), ("recursor of another kind", [(234, 5)]),
    ("elimination flag that is not a bit", [(124, 2), (125, 2), (235, 2), (316, 2), (471, 2)]),
    ("entry of another slot", [(103, 2)]), ("entry with universes", [(380, 1)]),
    ("universe array of another length", [(352, 1)]), ("type constant of another slot", [(94, 2)]),
    ("type constant at another array", [(95, 41)]), ("result that is not a sort", [(326, 6)]),
    ("result of another level", [(327, 20)]), ("another level without a comparison", [(117, 20)]),
    ("first member with shared parameters", [(342, 1)]), ("later member as the first", [(89, 1), (90, 1)]),
    ("unreduced result", [(363, 20)]), ("telescope after the ready rank", [(393, 2)]),
    ("reduction after the ready rank", [(399, 2)]), ("K flag without a constructor", [(86, 1), (87, 1)]),
    ("motive that is not a variable", [(167, 0)]), ("motive with another type", [(169, 20)]),
    ("motive below the parameters", [(225, 1)]), ("major premise that is not a variable", [(128, 0)]),
    ("major premise with another type", [(130, 20)]), ("major premise below the prefix", [(232, 1)]),
    ("major premise below the indices", [(85, 1)]), ("motive without a sort", [(176, 6)]),
    ("motive with the sort of large elimination", [(471, 1)]), ("motive in another parameter", [(472, 1)]),
    ("motive's type with another major premise", [(186, 20)]),
    ("motive's type with another sort", [(187, 20)]), ("result of another motive", [(55, 20)]),
    ("result at another major premise", [(56, 20)]), ("array with another major premise", [(146, 20)]),
    ("array with two major premises", [(147, 2)]), ("recursor's type without a sort", [(261, 6)]),
    ("recursor's check at the last rank", [(477, 2)])]

/-- The setup values, which the sample rows do not read in constraints. -/
private def setup : Array F := Array.replicate 4096 0

/-- Check the candidate's inventory, the sample rows, and every control. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkMember key do throw (IO.userError "Mismatch in the member rule of AIR 212")
  unless checkClose key do throw (IO.userError "Mismatch in the closing rules of bus 62")
  unless Tele.checkInventory key && Direct.checkHelpers key && Judgment.Grouped.checkApps key &&
      Nested.HeaderRest.checkLevelParams key do
    throw (IO.userError "Helper layout mismatch")
  let reject (air : Nat) (label : String) (f : Air → Air) : IO Unit := do
    let some a := key.circuit.airs.find? (·.id == air) | throw (IO.userError s!"Missing AIR {air}")
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
    if checkInventory (edit key air f) then
      throw (IO.userError s!"Family member inventory accepted mutation of AIR {air} ({label})")
  let mut count := 0
  for m in listed do
    for (label, f) in dropped m do
      reject m.air s!"selector {m.selector}, bus {m.bus}, {label}" f
      count := count + 1
  for (air, label, f) in changed do
    reject air label f
    count := count + 1
  let some a := key.circuit.airs.find? (·.id == 212) | throw (IO.userError "Missing AIR 212")
  let samples := [("adm-family", sample), ("adm-family for a later member", sample ++ laterCells),
    ("adm-family with large elimination", sample ++ largeCells), ("adm-family with K", sample ++ kCells)]
  for (label, cells) in samples do
    unless (row a setup (frame cells)).isSome do
      throw (IO.userError s!"AIR 212 rejected the sample row of {label}")
  let bad := badRows.map (fun (label, cells) => (label, sample ++ cells)) ++
    [("K flag with two members", sample ++ kCells ++ [(26, 2), (458, 0), (459, 1)]),
      ("later member with other parameters", sample ++ laterCells ++ [(341, 28)])]
  for (label, cells) in bad do
    if (row a setup (frame cells)).isSome then
      throw (IO.userError s!"AIR 212 accepted a changed row ({label})")
  IO.println s!"Matched {listed.length} providers of the member and closing rules"
  IO.println <| s!"Rejected {count} layout mutations and {bad.length} changed rows; " ++
    s!"accepted {samples.length} sample rows"

end VLean.K.Family.Member
