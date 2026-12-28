import Proof.K.Family.Recursive
import Proof.K.CandidateSlots

/-! The recursive field rows on a concrete key, with controls. Every listed
constraint, request, range check and provider of every listed row is dropped
in turn, chosen registers are exchanged, and the inventory must reject each
changed key. A small row of each fold rule passes the whole AIR 215, and
changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl
open LevelNorm (Split on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The checks of `Checks` that are not in the history's layout. -/
def checkAll (key : OracleCircuit) : Bool :=
  checkInventory key && Nested.Occur.checkIndMember key && Nested.HeaderRest.checkLevelParams key &&
    Spine.checkInventory key && Abstraction.checkInventory key && Judgment.Stuck.checkConcat key &&
    Judgment.Quotient.checkApps key && Arrays.checkGet key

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

private def dropSplit (s : Split) : Air → Air :=
  dropZero (s.gate *ₑ (s.value -ₑ (c s.low +ₑ c s.high *ₑ k 65536)))

/-- Every part of a listed row, dropped. -/
private def dropped (m : LevelNorm.Member) : List (String × (Air → Air)) :=
  m.zeros.zipIdx.map (fun (e, i) => (s!"constraint {i}", dropZero e)) ++
  m.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropSend it)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"range check {i}", dropSplit s)) ++
  [("provider", dropSend m.provider), ("provider gate", dropZero m.off)]

/-- Changes of single registers, each with the bus whose check must fail. -/
private def changed : List (String × Nat × Nat × (Air → Air)) :=
  [("plain field may contain the block", 69, 215,
      swapSend (need 1 47 [c 18, c 4, k 0]) (need 1 47 [c 18, c 4, k 1])),
    ("argument domains may contain the block", 69, 215,
      swapSend (need 2 80 [c 20, c 27, k 0]) (need 2 80 [c 20, c 27, k 1])),
    ("erased field may keep the block in its terminal", 69, 215,
      swapSend (need 3 47 [c 146, c 18, k 0]) (need 3 47 [c 146, c 18, k 1])),
    ("argument domains tested instead of the field", 69, 215,
      swapSend (need 2 77 [c 59, c 27, c 170, c 270]) (need 2 77 [c 286, c 27, c 170, c 270])),
    ("target at another position", 69, 215,
      swapSend (need 2 58 [c 286, c 27, c 283, c 126, c 170, c 160])
        (need 2 58 [c 286, c 27, c 132, c 126, c 170, c 160])),
    ("target with other parameters", 69, 215,
      swapSend (need 2 58 [c 286, c 27, c 283, c 126, c 170, c 160])
        (need 2 58 [c 286, c 27, c 283, c 126, c 177, c 160])),
    ("hypothesis closed as a function", 69, 215,
      swapSend (need 2 62 [c 98, c 4, c 107]) (need 2 63 [c 98, c 4, c 107])),
    ("recursive call without its indices", 69, 215, swapZero (eq 2 36 (c 231)) (eq 2 36 (c 222))),
    ("argument local below the earlier locals", 69, 215,
      swapSend (need 2 64 [c 4, c 132]) (need 2 64 [c 4, k 0])),
    ("telescope with shared parameters", 69, 215,
      swapZero (on 2 (c 164)) (eq 2 164 (k 1))),
    ("reduction skipped at different indices", 69, 215,
      swapZero (on 2 ((c 50 +ₑ c 286 *ₑ k (-1)) *ₑ c 316)) (on 2 (c 50 *ₑ c 316))),
    ("recursive field missing from the list", 69, 215,
      swapZero (eq 2 259 (c 295)) (eq 2 259 (c 59))),
    ("separation tests the field's own list", 69, 215,
      swapSend ⟨164, [c 212, c 20], c 2 *ₑ c 310, 1⟩ ⟨164, [c 20, c 212], c 2 *ₑ c 310, 1⟩),
    ("prior rank not below the row", 69, 215,
      swapZero (c 2 *ₑ (k (-1) +ₑ c 304 +ₑ c 322 *ₑ k (-1) -ₑ (c 323 +ₑ c 324 *ₑ k 65536)))
        (c 2 *ₑ (c 304 +ₑ c 322 *ₑ k (-1) -ₑ (c 323 +ₑ c 324 *ₑ k 65536)))),
    ("erased field without the flag", 69, 215,
      swapSend hypsErased.provider
        { hypsErased.provider with message := hypsErased.provider.message.set 12 (k 0) }),
    ("occurrence only on the left", 47, 219,
      swapZero (on 0 (c 54 +ₑ c 57 +ₑ c 60 *ₑ k (-1) -ₑ c 35)) (on 0 (c 54 -ₑ c 35))),
    ("application at a shifted position", 58, 220,
      swapSend (need 10 8 [c 19, c 68, c 77]) (need 10 8 [c 19, c 86, c 77])),
    ("indices may contain the block", 57, 220,
      swapSend (need 9 47 [c 40, c 19, k 0]) (need 9 47 [c 40, c 19, k 1])),
    ("hypothesis closed at another depth", 62, 218, swapZero (eq 1 87 (c 41)) (eq 1 87 (c 38))),
    ("absent local compared with its type", 162, 217,
      swapSend ⟨162, [c 3, c 8], c 0 *ₑ (c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38), 1⟩
        ⟨162, [c 8, c 3], c 0 *ₑ (c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38), 1⟩),
    ("recursor of another member", 74, 212, swapZero (eq 0 289 (c 233)) (eq 0 289 (c 29))),
    ("second fold provider in the telescope rows", 69, 216, fun a =>
      { a with interactions := a.interactions ++ [⟨69, hypsNil.message, .neg (c 266), 0⟩] })]

/-- A row of the nil rule. All arrays are empty and the rank is 1. -/
def nilSample : List (Nat × F) := [(0, 1), (83, 1), (84, 1)]

/-- A row of the plain rule after one recursive field: field `123` with
domain 5 extends the arrays 7 and 9, at rank 2 over a fold of rank 1. -/
def plainSample : List (Nat × F) :=
  [(1, 1), (18, 5), (28, 1), (29, 9), (30, 5), (35, 1), (36, 7), (37, 8), (58, 10), (79, 9),
    (86, 7),
    (93, 1), (94, 1), (104, 1), (117, 1), (118, 10), (119, 5), (123, 8), (124, 1), (132, 2),
    (133, 2), (135, 1), (137, 1), (138, 1), (139, 1)]

/-- A row of the recursive rule. The opened cursor 20 differs from the
terminal 21, so the row asks for their reduction at rank 1. The telescope and
the prior fold have rank 2 and the row has rank 3. -/
def recursiveSample : List (Nat × F) :=
  [(2, 1), (11, 40), (21, 1), (35, 4), (36, 41), (37, 40), (44, 1), (45, 42), (46, 43), (50, 20),
    (59, 5), (69, 1), (70, 9), (71, 5), (76, 1), (77, 7), (78, 8), (89, 44), (90, 1), (92, 45),
    (99, 4), (100, 46), (101, 40), (107, 45), (117, 1), (118, 47), (119, 44), (124, 3), (144, 46),
    (163, 10), (184, 42), (191, 9), (198, 7), (205, 47), (212, 48), (213, 1), (231, 41), (247, 43),
    (257, 1), (258, 48), (259, 8), (277, 1), (278, 10), (279, 21), (286, 21), (295, 8), (296, 1),
    (304, 3), (305, 3), (307, 2), (309, 1), (310, 1), (311, 1), (312, 1), (313, 2), (317, -1),
    (318, 1), (319, 1), (320, 1), (322, 2)]

/-- A row of the erased rule, with the cursor equal to the terminal. -/
def erasedSample : List (Nat × F) :=
  [(3, 1), (12, 1), (32, 21), (41, 5), (51, 1), (52, 9), (53, 5), (58, 1), (59, 7), (60, 8),
    (81, 10), (102, 9), (109, 7), (127, 1), (140, 1), (141, 10), (142, 21), (146, 21), (155, 8),
    (156, 1), (164, 2), (165, 2), (167, 1), (169, 1), (170, 1), (171, 1), (172, 1), (173, 1),
    (176, 1), (182, 1)]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

private def samples : List (String × List (Nat × F) × List (String × List (Nat × F))) :=
  [("nil", nilSample,
      [("a field is left", [(26, 1)]), ("a domain is left", [(19, 1)]),
        ("a hypothesis is left", [(33, 1)]), ("a call is left", [(12, 1)]),
        ("a recursive field is left", [(71, 1)]), ("rank zero", [(83, 0), (84, 0)])]),
    ("plain", plainSample,
      [("another field", [(37, 5)]), ("the field is not a local", [(124, 3)]),
        ("another domain", [(30, 8)]), ("flag out of range", [(93, 2), (94, 2)]),
        ("separation skipped", [(138, 0)]), ("test of another term", [(119, 8)]),
        ("prior fold at the same rank", [(139, 2)])]),
    ("recursive", recursiveSample,
      [("another field", [(78, 5)]), ("the field is not in the recursive list", [(259, 5)]),
        ("telescope with parameters", [(164, 1)]), ("reduction skipped", [(318, 0)]),
        ("reduction claimed trivial", [(316, 1), (317, 0), (318, 0)]),
        ("reduction at the same rank", [(319, 3)]), ("separation of domains skipped", [(310, 0)]),
        ("separation of the terminal skipped", [(312, 0)]),
        ("terminal test of another term", [(279, 20)]),
        ("target head is not a constant", [(124, 1)]),
        ("hypothesis is not a local", [(90, 0)]), ("hypothesis has another type", [(92, 40)]),
        ("hypothesis about another term", [(101, 8)]), ("call of another head", [(36, 46)]),
        ("call is missing", [(46, 0)]), ("prior fold at the same rank", [(322, 3)])]),
    ("erased", erasedSample,
      [("another field", [(60, 5)]), ("another domain", [(53, 8)]),
        ("telescope with parameters", [(82, 1)]), ("reduction skipped", [(32, 20)]),
        ("separation of domains skipped", [(170, 0)]),
        ("separation of the terminal skipped", [(172, 0)]),
        ("prior fold at the same rank", [(182, 2)])])]

/-- Check the rows on a concrete key, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  for (bus, members) in rules do
    unless Judgment.Normal.checkBus key bus members do
      throw (IO.userError s!"Recursive field mismatch at bus {bus}")
  unless checkAll key do throw (IO.userError "Recursive field helper mismatch")
  let find (air : Nat) : IO Air := do
    let some a := key.circuit.airs.find? (·.id == air) | throw (IO.userError s!"Missing AIR {air}")
    return a
  let reject (label : String) (bus air : Nat) (members : List LevelNorm.Member) (f : Air → Air) :
      IO Unit := do
    let a ← find air
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
    if Judgment.Normal.checkBus (edit key air f) bus members then
      throw (IO.userError s!"Inventory of bus {bus} accepted mutation ({label})")
  let mut count := 0
  for (bus, members) in rules do
    for m in members do
      for (label, f) in dropped m do
        reject s!"selector {m.selector}, {label}" bus m.air members f
        count := count + 1
  for (label, bus, air, f) in changed do
    let some (_, members) := rules.find? (·.1 == bus) |
      throw (IO.userError s!"No rules at bus {bus}")
    reject label bus air members f
    if checkInventory (edit key air f) then
      throw (IO.userError s!"Recursive field inventory accepted mutation ({label})")
    count := count + 1
  let a ← find 215
  let mut bad := 0
  for (name, sample, controls) in samples do
    unless (row a params (frame sample)).isSome do
      throw (IO.userError s!"AIR 215 rejected the sample row of the {name} rule")
    for (label, cells) in controls do
      if (row a params (frame (sample ++ cells))).isSome then
        throw (IO.userError s!"AIR 215 accepted a changed row of the {name} rule ({label})")
      bad := bad + 1
  let total := (rules.map (·.2.length)).sum
  IO.println s!"Matched {total} recursive field rows on {rules.length} buses"
  IO.println <| s!"Rejected {count} layout mutations and {bad} changed rows; " ++
    s!"accepted {samples.length} sample rows"

end VLean.K.Family.Recursive
