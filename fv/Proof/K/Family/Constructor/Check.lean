import Proof.K.Family.Constructor
import Proof.K.CandidateSlots

/-! The constructor row on a concrete key, with controls. Every listed
constraint, request, range check, gate and provider of the constructor row and
of the row that provides its context is dropped in turn, some registers are
exchanged, and the inventory must reject every changed key. A sample
constructor row passes the whole AIR 212, and changed rows fail. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl
open LevelNorm (Member Split on eq need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def edit (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
    airs := key.circuit.airs.map fun a => if a.id == 212 then f a else a } }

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

/-- Drop the lookups of one limb. -/
private def dropLimb (limb : Nat) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (·.message != [c limb]) }

/-- Every part of a listed row, dropped. -/
private def dropped (m : Member) : List (String × (Air → Air)) :=
  [("provider", dropSend m.provider), ("provider gate", dropZero m.off)] ++
  m.zeros.zipIdx.map (fun (e, i) => (s!"constraint {i}", dropZero e)) ++
  m.reads.zipIdx.map (fun (it, i) => (s!"request {i}", dropSend it)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"range check {i}", dropSplit s)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"low limb {i}", dropLimb s.low)) ++
  m.splits.zipIdx.map (fun (s, i) => (s!"high limb {i}", dropLimb s.high))

/-- Changes of single registers. -/
private def changed : List (String × (Air → Air)) :=
  [("constructor read at the member's position",
      swapSend (need 1 8 [c 96, c 163, c 87]) (need 1 8 [c 96, c 148, c 87])),
    ("right-hand side read at the member's position",
      swapSend (need 1 8 [c 402, c 163, c 368]) (need 1 8 [c 402, c 148, c 368])),
    ("minor read without the member's offset",
      swapSend (need 1 8 [c 243, c 163 +ₑ c 269, c 209]) (need 1 8 [c 243, c 163, c 209])),
    ("another type at the block's levels",
      swapSend (need 1 12 [c 169, c 409, c 190]) (need 1 12 [c 2, c 409, c 190])),
    ("telescope of the uninstantiated type",
      swapSend (need 1 76 [c 190, c 31, c 279, k 1, k 0, c 127, c 120, c 352, c 453])
        (need 1 76 [c 169, c 31, c 279, k 1, k 0, c 127, c 120, c 352, c 453])),
    ("telescope that may reduce",
      swapSend (need 1 76 [c 190, c 31, c 279, k 1, k 0, c 127, c 120, c 352, c 453])
        (need 1 76 [c 190, c 31, c 279, k 0, k 0, c 127, c 120, c 352, c 453])),
    ("result of another member",
      swapSend (need 1 58 [c 352, c 31, c 148, c 409, c 279, c 266])
        (need 1 58 [c 352, c 31, c 163, c 409, c 279, c 266])),
    ("result at other parameters",
      swapSend (need 1 58 [c 352, c 31, c 148, c 409, c 279, c 266])
        (need 1 58 [c 352, c 31, c 148, c 409, c 113, c 266])),
    ("field sorts of the hypotheses",
      swapSend (need 1 66 [c 31, c 113, c 103, c 361, c 199, c 110, c 456])
        (need 1 66 [c 31, c 141, c 103, c 361, c 199, c 110, c 456])),
    ("fields not after the prefix",
      swapSend (need 1 64 [c 113, c 292]) (need 1 64 [c 113, k 0])),
    ("hypotheses not after the fields",
      swapSend (need 1 64 [c 141, c 292 +ₑ c 462]) (need 1 64 [c 141, c 292])),
    ("applied constructor without its parameters",
      swapSend (need 1 61 [c 78, c 127, c 69]) (need 1 61 [c 78, c 113, c 69])),
    ("separation tests the fields",
      swapSend ⟨164, [c 345, c 361], c 1 *ₑ c 460, 1⟩ ⟨164, [c 113, c 361], c 1 *ₑ c 460, 1⟩),
    ("motive at the parameters",
      swapSend (need 1 61 [c 250, c 361, c 11]) (need 1 61 [c 250, c 134, c 11])),
    ("minor binders without the hypotheses",
      swapSend (need 1 60 [c 113, c 141, c 218]) (need 1 60 [c 113, c 62, c 218])),
    ("minor type closed as a function",
      swapSend (need 1 62 [c 225, c 218, c 234]) (need 1 63 [c 225, c 218, c 234])),
    ("right-hand side closed as a type",
      swapSend (need 1 63 [c 393, c 377, c 368]) (need 1 62 [c 393, c 377, c 368])),
    ("right-hand side without its calls",
      swapSend (need 1 63 [c 393, c 377, c 368]) (need 1 63 [c 384, c 377, c 368])),
    ("right-hand side binds the parameters only",
      swapSend (need 1 60 [c 286, c 113, c 377]) (need 1 60 [c 279, c 113, c 377])),
    ("equation of the type constant",
      swapSend (need 1 150 [c 329, c 286, c 361, c 69, c 377, c 368, c 424])
        (need 1 150 [c 151, c 286, c 361, c 69, c 377, c 368, c 424])),
    ("equation without the constructor",
      swapSend (need 1 150 [c 329, c 286, c 361, c 69, c 377, c 368, c 424])
        (need 1 150 [c 329, c 286, c 361, c 78, c 377, c 368, c 424])),
    ("sort of the constructor's levels", swapZero (eq 1 81 (c 409)) (eq 1 81 (k 5))),
    ("entry of another constant", swapZero (eq 1 89 (c 166)) (eq 1 89 (c 38))),
    ("minor of another type", swapZero (eq 1 212 (c 234)) (eq 1 212 (c 225))),
    ("minor result about another term", swapZero (eq 1 228 (c 69)) (eq 1 228 (c 78))),
    ("parameter domains counted against the fields",
      swapZero (eq 1 276 (c 283)) (eq 1 276 (c 117))),
    ("context with the ready rank of the row",
      swapSend memberRow.provider
        { memberRow.provider with message := memberRow.message.set 20 (c 372) }),
    ("context of another member position",
      swapSend memberRow.provider
        { memberRow.provider with message := memberRow.message.set 8 (c 269) }),
    ("another provider of contexts", fun a =>
      { a with interactions := a.interactions ++ [⟨70, contextMessage, .neg (c 784), 0⟩] })]

/-- Constructor 1 of member 1, with one parameter, one recursive field and one
index. The row has rank 5 and its block is ready at rank 3. The prefix ends at
depth 3 and the field at depth 5, so the hypotheses start at depth 5. -/
def sample : List (Nat × F) :=
  [(1, 1),
    -- arrays
    (31, 7), (338, 8), (279, 9), (409, 70), (286, 10), (259, 11), (96, 13), (243, 14), (402, 15),
    (113, 16), (103, 17), (120, 18), (127, 19), (134, 20), (141, 21), (62, 22), (218, 23),
    (272, 24), (345, 25), (361, 26), (377, 27),
    -- terms
    (2, 50), (415, 49), (416, 2), (417, 4), (11, 51), (69, 52), (151, 53), (190, 54), (209, 55),
    (225, 56), (234, 57), (250, 58), (329, 59), (169, 60), (87, 61), (78, 62), (352, 63),
    (368, 64), (384, 65), (393, 66), (199, 5),
    -- the constant and its two terms
    (38, 11), (40, 3), (166, 12), (167, 5), (168, 3), (173, 5), (88, 3), (89, 12), (79, 3),
    (80, 12), (81, 70),
    -- the minor and its result
    (210, 1), (211, 6), (212, 57), (226, 4), (227, 51), (228, 52),
    -- lengths and depths
    (117, 1), (276, 1), (283, 1), (119, 5), (292, 3), (461, 1), (462, 2), (463, 2),
    (346, 1), (362, 1), (459, 1), (460, 1),
    -- small numbers
    (148, 1), (149, 1), (160, 1), (161, 1), (163, 1), (164, 1), (206, 1), (207, 1), (266, 1),
    (267, 1), (269, 2), (270, 2),
    -- ranks
    (317, 3), (318, 3), (424, 5), (425, 5), (427, 4), (447, 0), (448, 1), (449, 1),
    (444, 2), (445, 2), (468, 1), (450, 2), (451, 2), (470, 1), (453, 2), (454, 2), (474, 1),
    (456, 1), (457, 3), (472, 2), (465, 1), (466, 3), (476, 2),
    -- bookkeeping outside the listed row
    (429, 1), (430, 1), (478, 1), (565, 1), (566, 1), (622, 1)]

private def frame (cells : List (Nat × F)) : Frame :=
  let cur := cells.foldl (fun row (i, x) => row.set! i x) (Array.replicate 1024 0)
  ⟨cur, cur, #[], false, false⟩

private def badRows : List (String × List (Nat × F)) :=
  [("the constant is not a constructor", [(167, 4)]),
    ("the constructor has another universe count", [(168, 4)]),
    ("the entry is not a constant", [(88, 4)]), ("the entry has another slot", [(89, 11)]),
    ("the applied head is not a constant", [(79, 4)]),
    ("the applied head has another slot", [(80, 11)]),
    ("the applied head has other levels", [(81, 71)]),
    ("the type's type is not a sort", [(416, 3)]), ("the reduction is skipped", [(449, 0)]),
    ("the reduction is claimed trivial", [(447, 1), (448, 0), (449, 0)]),
    ("another count of parameter domains", [(276, 2)]),
    ("the minor is not a local", [(210, 0)]), ("the minor has another type", [(212, 56)]),
    ("the minor's result is not an application", [(226, 3)]),
    ("the minor's result has another motive", [(227, 58)]),
    ("the minor's result is about another term", [(228, 62)]),
    ("the separation is skipped", [(460, 0)]),
    ("the separation is claimed trivial", [(459, 0), (460, 0)]),
    ("the hypotheses start at the prefix", [(462, 0)]),
    ("the depth test is switched off", [(461, 0), (462, 0)]),
    ("the recursion bit is two", [(160, 2), (161, 2), (566, 2)]),
    ("the type is checked at the row's rank", [(444, 5)]),
    ("the sort is reached at the row's rank", [(450, 5)]),
    ("the telescope is opened at the row's rank", [(453, 5)]),
    ("the fields are folded at the row's rank", [(456, 5)]),
    ("the recursive fields are folded at the row's rank", [(465, 5)]),
    ("a premise above the ready rank", [(317, 1), (318, 1)])]

/-- Check the inventory of the key, the sample row under the given setup
values, and every control. -/
def checkConcrete (key : OracleCircuit) (params : Array F) : IO Unit := do
  let some a := key.circuit.airs[212]? | throw (IO.userError "Missing AIR 212")
  unless ctorRow.matches a do throw (IO.userError "Constructor row mismatch in AIR 212")
  unless checkContext key do throw (IO.userError "Constructor context mismatch at bus 70")
  unless checkAll key do throw (IO.userError "Constructor helper mismatch")
  let reject (label : String) (f : Air → Air) : IO Unit := do
    let altered := f a
    if altered.zeros == a.zeros && altered.interactions == a.interactions then
      throw (IO.userError s!"Mutation left AIR 212 unchanged ({label})")
    if checkInventory (edit key f) then
      throw (IO.userError s!"Constructor inventory accepted mutation ({label})")
  let mut count := 0
  for (name, m) in [("family-ctor", ctorRow), ("adm-family", memberRow)] do
    for (label, f) in dropped m do
      reject s!"{name}, {label}" f
      count := count + 1
  for (label, f) in changed do
    reject label f
    count := count + 1
  unless (row a params (frame sample)).isSome do
    throw (IO.userError "AIR 212 rejected the sample constructor row")
  for (label, cells) in badRows do
    if (row a params (frame (sample ++ cells))).isSome then
      throw (IO.userError s!"AIR 212 accepted a changed constructor row ({label})")
  IO.println "Matched the constructor row and the provider of its context"
  IO.println <| s!"Rejected {count} layout mutations and {badRows.length} changed rows; " ++
    "accepted 1 sample row"

end VLean.K.Family.Constructor
