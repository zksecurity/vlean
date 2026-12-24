import Proof.K.CandidateSlots
import Proof.K.Range.Counts

/-! Static requirements on the Shape bus (154) of the exported K circuit and
on its only provider, the grouped AIR 236 (`group-shape`).

The AIR has two members, `shape-const` under selector column 0 and
`shape-other` under selector column 1. Columns and polynomials follow
`Rule::shape` in `crates/vlean-circuit/src/rule/guard.rs`, with
`Spec::is_zero`, `Spec::and`, `Spec::eq`, `Spec::lookup` and `Spec::provide`
in `crates/vlean-circuit/src/air.rs` and the group selectors of
`crates/vlean-circuit/src/air/group.rs`.

| member | subject | head record | arguments | provider |
| --- | --- | --- | --- | --- |
| `shape-const` | 33 | 42 to 50 | 2 to 8 | register 7, count column 69 |
| `shape-other` | 9 | 18 to 26 | 2 to 8 | register 12, count column 70 |

Only the polynomials and requests that the interpretation in
`Proof.K.Shape` uses are required. -/

set_option autoImplicit false
namespace VLean.K.Shape

open Swirl
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The Shape bus. -/
def bus : Nat := 154

/-- The grouped AIR whose two members provide the Shape bus. -/
def air : Nat := 236

/-- The members of AIR 236, in group order. -/
inductive Member where
  | const
  | other
  deriving DecidableEq

def members : List Member := [.const, .other]

theorem Member.listed (m : Member) : m ∈ members := by
  cases m <;> decide

/-- `Spec::is_zero` under `gate`: the indicator `bit` vanishes unless
`value` is zero, and `inverse` witnesses that it is one when `value` is. -/
def isZero (gate : Nat) (value : Swirl.Expr) (bit inverse : Nat) : List Swirl.Expr :=
  [c gate *ₑ (value *ₑ c bit),
    c gate *ₑ (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))]

/-- A weight-one request under the member's selector. -/
def request (bus : Nat) (message : List Swirl.Expr) (gate : Nat) : Interaction :=
  ⟨bus, message, c gate, 1⟩

/-- The record of a store bus: an identifier column and its payload columns. -/
def record (bus start width gate : Nat) : Interaction :=
  request bus ((List.range' start width).map c) gate

namespace Member

/-- The selector column of the member. Every polynomial and every request
of the member is gated by it. -/
def selector : Member → Nat
  | .const => 0
  | .other => 1

/-- The count column of the member's provider register. -/
def multiplicity : Member → Nat
  | .const => 69
  | .other => 70

/-- The column of `e`, the subject of the guard. -/
def subject : Member → Nat
  | .const => 33
  | .other => 9

/-- The first column of the nine-column expression record of `head`. -/
def head : Member → Nat
  | .const => 42
  | .other => 18

/-- The first column of the seven-column array record of `args`. Its
length is the fifth column. -/
def args : Nat := 2

/-- The length column of the `args` record. -/
def length : Nat := 6

/-- `Spec::provide` on the Shape bus: the subject under a negated count. -/
def provider (m : Member) : Interaction :=
  ⟨bus, [c m.subject], .neg (c m.multiplicity), 0⟩

/-- A group forces the count of a member's provider to zero on rows where
the member is not selected. -/
def inactive (m : Member) : Swirl.Expr :=
  (k 1 -ₑ c m.selector) *ₑ c m.multiplicity

/-- The Spine request and the two records of its head and arguments. -/
def requests (m : Member) : List Interaction :=
  [request 15 [c m.subject, c m.head, c args] m.selector,
    record 3 m.head 9 m.selector,
    record 5 args 7 m.selector] ++
  match m with
  | .const => [request 147 [c 9, c 57, c 58] 0]
  | .other => []

/-- `shape-const`: the head is the constant of the slot in column 9, whose
NatOp record is in columns 57 and 58. Columns 59, 61, 63 and 65 indicate
class zero, class fifteen, two arguments and one argument. Columns 67 and
68 are the binary and unary primitive applications, which must both be
absent.

`shape-other`: columns 27, 29, 31, 33 and 35 indicate a free variable,
sort, pi, natural literal or string literal head. Columns 37 and 39
indicate a lambda head and an empty argument list, with product 41.
Exactly one of the six alternatives holds. -/
def zeros : Member → List Swirl.Expr
  | .const =>
    [c 0 *ₑ (c 43 -ₑ k 3), c 0 *ₑ (c 44 -ₑ c 9), c 0 *ₑ c 58] ++
    isZero 0 (c 57) 59 60 ++
    isZero 0 (k (-15) +ₑ c 57) 61 62 ++
    isZero 0 (k (-2) +ₑ c length) 63 64 ++
    isZero 0 (k (-1) +ₑ c length) 65 66 ++
    [c 0 *ₑ ((k 1 +ₑ c 59 *ₑ k (-1) +ₑ c 61 *ₑ k (-1)) *ₑ c 63 -ₑ c 67),
      c 0 *ₑ (c 61 *ₑ c 65 -ₑ c 68),
      c 0 *ₑ (c 67 +ₑ c 68)]
  | .other =>
    isZero 1 (k (-1) +ₑ c 19) 27 28 ++
    isZero 1 (k (-2) +ₑ c 19) 29 30 ++
    isZero 1 (k (-6) +ₑ c 19) 31 32 ++
    isZero 1 (k (-9) +ₑ c 19) 33 34 ++
    isZero 1 (k (-10) +ₑ c 19) 35 36 ++
    isZero 1 (k (-5) +ₑ c 19) 37 38 ++
    isZero 1 (c length) 39 40 ++
    [c 1 *ₑ (c 37 *ₑ c 39 -ₑ c 41),
      c 1 *ₑ (c 27 +ₑ c 29 +ₑ c 31 +ₑ c 33 +ₑ c 35 +ₑ c 41 -ₑ k 1)]

/-- The member's polynomials, its requests and the gate of its provider
are present in the AIR. -/
def layout (m : Member) (a : Air) : Bool :=
  m.zeros.all a.zeros.contains &&
  m.requests.all (fun it => decide (it ∈ a.interactions)) &&
  a.zeros.contains m.inactive

end Member

/-- An interaction on the Shape bus is a weight-one request with a bit
count, or the provider of a member of AIR 236. -/
def checkInteraction (a : Air) (it : Interaction) : Bool :=
  if it.weight == 1 then Range.requestCountBit a.zeros it.count
  else a.id == air && members.any fun m => decide (it = m.provider)

/-- Check each interaction on the Shape bus of every AIR, and the layout
of both members of AIR 236 at its index. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.all fun it => it.bus != bus || checkInteraction a it) &&
  (key.circuit.airs[air]?).any fun a => members.all fun m => m.layout a

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/-- Controls on the same fixture. The check fails once a member loses its
provider gate, a head tag, the NatOp flag, an indicator polynomial, the
exclusion of a primitive application or the alternative count, once a
member loses its Spine, head, array or NatOp request, once a request on
the bus has an unconstrained count, once a provider appears on another
AIR, and once AIR 236 is moved. -/
def checkMutations (key : OracleCircuit) : Bool :=
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  let dropZero (e : Swirl.Expr) : OracleCircuit :=
    edit air fun a => { a with zeros := a.zeros.erase e }
  let dropRead (it : Interaction) : OracleCircuit :=
    edit air fun a => { a with interactions := a.interactions.erase it }
  !checkInventory (dropZero Member.const.inactive) &&
  !checkInventory (dropZero Member.other.inactive) &&
  !checkInventory (dropZero (c 0 *ₑ (c 43 -ₑ k 3))) &&
  !checkInventory (dropZero (c 0 *ₑ c 58)) &&
  !checkInventory (dropZero (c 0 *ₑ ((k (-15) +ₑ c 57) *ₑ c 61))) &&
  !checkInventory (dropZero (c 0 *ₑ (c 67 +ₑ c 68))) &&
  !checkInventory (dropZero (c 1 *ₑ ((k (-5) +ₑ c 19) *ₑ c 37))) &&
  !checkInventory (dropZero
    (c 1 *ₑ (c 27 +ₑ c 29 +ₑ c 31 +ₑ c 33 +ₑ c 35 +ₑ c 41 -ₑ k 1))) &&
  !checkInventory (dropRead (request 15 [c 33, c 42, c 2] 0)) &&
  !checkInventory (dropRead (request 15 [c 9, c 18, c 2] 1)) &&
  !checkInventory (dropRead (record 3 42 9 0)) &&
  !checkInventory (dropRead (record 3 18 9 1)) &&
  !checkInventory (dropRead (record 5 2 7 1)) &&
  !checkInventory (dropRead (request 147 [c 9, c 57, c 58] 0)) &&
  !checkInventory (edit 173 fun a => { a with
    interactions := a.interactions.map fun it =>
      if it.bus == bus then { it with count := c 1 } else it }) &&
  !checkInventory (edit 173 fun a => { a with
    interactions := Member.const.provider :: a.interactions }) &&
  !checkInventory (edit air fun a => { a with id := 237 })

#guard Generated.candidateCircuit.any checkMutations

/-- The two alternatives of an interaction on the Shape bus. -/
theorem interaction_of_inventory {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (registered : it ∈ a.interactions) (onBus : it.bus = bus) :
    Range.requestCountBit a.zeros it.count = true ∨
      (a.id = air ∧ ∃ m : Member, it = m.provider) := by
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem
  have hi := List.all_eq_true.mp ha it registered
  simp only [onBus, bne_self_eq_false, Bool.false_or, checkInteraction] at hi
  by_cases request : it.weight = 1
  · exact .inl (by simpa [request] using hi)
  · simp only [beq_eq_false_iff_ne.mpr request, Bool.false_eq_true, ite_false,
      Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hi
    obtain ⟨id, m, _, provider⟩ := hi
    exact .inr ⟨id, m, provider⟩

/-- The layout of a member in the AIR at index 236. -/
theorem member_of_inventory {key : OracleCircuit} {a : Air} (m : Member)
    (checked : checkInventory key = true) (airAt : key.circuit.airs[air]? = some a) :
    (∀ e ∈ m.zeros, e ∈ a.zeros) ∧ (∀ it ∈ m.requests, it ∈ a.interactions) ∧
      m.inactive ∈ a.zeros := by
  have layout := (Bool.and_eq_true_iff.mp checked).2
  simp only [airAt, Option.any_some] at layout
  have ok := List.all_eq_true.mp layout m m.listed
  simp only [Member.layout, Bool.and_eq_true] at ok
  exact ⟨fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp ok.1.1 e he),
    fun it hit => of_decide_eq_true (List.all_eq_true.mp ok.1.2 it hit),
    List.contains_iff_mem.mp ok.2⟩

end VLean.K.Shape
