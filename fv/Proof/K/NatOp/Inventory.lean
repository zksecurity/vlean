import Proof.K.Shape.Inventory

/-! Static requirements on the NatOp bus (147) of the exported K circuit and
on its only provider, register 33 of the slot store, AIR 11.

Columns and polynomials follow `nat_primitive_class` and `slot_air` in
`crates/vlean-circuit/src/store.rs`, with `Spec::is_zero`, `Spec::and`,
`Spec::digest_equal` and `Spec::provide` in `crates/vlean-circuit/src/air.rs`.
The pinned addresses are `vlean_hash::reserved::nat_primitive_addresses`, in
class order from 1. The exported key holds them as setup parameters, and
the AIR refers to the negated limb of each.

| value | columns |
| --- | --- |
| valid flag, identifier | 0, 1 |
| kind | 7 |
| address | 22 to 29 |
| indicator of the first limb of pin `i` and its inverse | 181 + 2i, 182 + 2i |
| selected candidate | 211 |
| gate, indicator and inverse of limb `l` | 211 + 3l, 212 + 3l, 213 + 3l |
| pinned address | 235 |
| class | 236 |
| indicators of kinds 6, 9 and 10 and their inverses | 237 to 242 |
| eliminator flag | 243 |
| provider count | 244 |

Only the polynomials that the interpretation in `Proof.K.NatOp` uses are
required. -/

set_option autoImplicit false
namespace VLean.K.NatOp

open Swirl
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "prm" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The NatOp bus. -/
def bus : Nat := 147

/-- The slot store, whose rows provide the NatOp bus. -/
def air : Nat := 11

/-- The provider register of the slot store on the NatOp bus. -/
def register : Nat := 33

/-- The parameter slot of the first limb of each pinned address, in class
order from 1: the fourteen binary functions `Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.pow`, `Nat.beq`, `Nat.ble`,
`Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft` and `Nat.shiftRight`,
then `Nat.succ`. Limb `l` of a pin is at slot `2 * l` after the first, and
its negation is at the following slot. -/
def pinSlots : List Nat :=
  [944, 1040, 1072, 1104, 1136, 1168, 1200, 1008, 976, 1232, 1264, 1296, 1328, 1360, 592]

/-- The parameter slot of the first limb of the pin of class `i + 1`. -/
def pin (i : Nat) : Nat := pinSlots.getD i 0

/-- The indicator column of the first limb of the pin of class `i + 1`. Its
inverse is the next column. -/
def pick (i : Nat) : Nat := 181 + 2 * i

/-- A left-nested sum, in the association of the exported polynomials. -/
def sum (init : Swirl.Expr) (terms : List Swirl.Expr) : Swirl.Expr :=
  terms.foldl (· +ₑ ·) init

/-- The first limb of the address minus the first limb of the pin of class
`i + 1`. -/
def firstLimb (i : Nat) : Swirl.Expr := prm (pin i + 1) +ₑ c 22

/-- The number of selected pins. -/
def picks : Swirl.Expr :=
  sum (c (pick 0)) ((List.range 14).map fun i => c (pick (i + 1)))

/-- Limb `l` of the address minus limb `l` of the selected candidate. -/
def difference (l : Nat) : Swirl.Expr :=
  sum (c (22 + l)) ((List.range 15).map fun i => c (pick i) *ₑ prm (pin i + 1 + 2 * l))

/-- The class of the selected candidate. -/
def weighted : Swirl.Expr :=
  sum (c (pick 0)) ((List.range 14).map fun i => c (pick (i + 1)) *ₑ k (ofNat (i + 2)))

/-- The number of eliminator kinds that the kind column equals. -/
def eliminators : Swirl.Expr := sum (c 237) [c 239, c 241]

/-- The gate column of limb `l` of the comparison with the candidate. The
indicator of the limb and its inverse are the next two columns. The gate
of limb 0 is column 211, and the gate after limb 7 is column 235. -/
def gate (l : Nat) : Nat := 211 + 3 * l

/-- `Spec::digest_equal` on limb `l`: the indicator of an equal limb under
the gate of the earlier limbs, and the gate of the next limb. -/
def limb (l : Nat) : List Swirl.Expr :=
  Shape.isZero (gate l) (difference l) (gate l + 1) (gate l + 2) ++
  [c (gate l) *ₑ c (gate l + 1) -ₑ c (gate (l + 1))]

/-- The polynomials of `nat_primitive_class`. Column 211 is the valid flag
times the number of selected pins. Column 235 indicates that all eight
limbs of the address equal the selected candidate, and the class in column
236 is the class of the candidate under that indicator. The eliminator flag
in column 243 is the valid flag times the number of matching kinds. -/
def zeros : List Swirl.Expr :=
  (List.range 15).flatMap (fun i => Shape.isZero 0 (firstLimb i) (pick i) (pick i + 1)) ++
  [c 0 *ₑ picks -ₑ c (gate 0)] ++
  (List.range 8).flatMap limb ++
  [c (gate 8) *ₑ weighted -ₑ c 236] ++
  Shape.isZero 0 (k (-6) +ₑ c 7) 237 238 ++
  Shape.isZero 0 (k (-9) +ₑ c 7) 239 240 ++
  Shape.isZero 0 (k (-10) +ₑ c 7) 241 242 ++
  [c 0 *ₑ eliminators -ₑ c 243]

/-- `Spec::provide` on the NatOp bus: the identifier, the class and the
eliminator flag under a negated count. -/
def provider : Interaction :=
  ⟨bus, [c 1, c 236, c 243], .neg (c 244), 0⟩

/-- `Spec::provide` forces the count to zero outside valid rows. -/
def inactive : Swirl.Expr :=
  (k 1 +ₑ c 0 *ₑ k (-1)) *ₑ c 244

/-- The provider register, its gate and the polynomials of the class and
of the eliminator flag are present in the AIR. -/
def layout (a : Air) : Bool :=
  a.id == air && decide (a.interactions[register]? = some provider) &&
  a.zeros.contains inactive && zeros.all a.zeros.contains

/-- An interaction on the NatOp bus is a weight-one request with a bit
count, or register 33 of AIR 11 with its exact message and signed count. -/
def checkInteraction (a : Air) (index : Nat) (it : Interaction) : Bool :=
  if it.weight == 1 then Range.requestCountBit a.zeros it.count
  else a.id == air && index == register && decide (it = provider)

/-- Check each interaction on the NatOp bus of every AIR, and the layout
of AIR 11 at its index. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.zipIdx.all fun (it, index) =>
      it.bus != bus || checkInteraction a index it) &&
  (key.circuit.airs[air]?).any layout

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/-- Controls on the same fixture. The check fails once the provider loses
its gate, once a first-limb test, the candidate count, a limb comparison,
the gate of a later limb, the class, a kind test or the flag is removed,
once a pin is read from another parameter, once the provider moves to
another register or appears on another AIR, once a request on the bus has
an unconstrained count, and once AIR 11 is moved. -/
def checkMutations (key : OracleCircuit) : Bool :=
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  let dropZero (e : Swirl.Expr) : OracleCircuit :=
    edit air fun a => { a with zeros := a.zeros.erase e }
  let rec swap (old new : Nat) : Swirl.Expr → Swirl.Expr
    | .param i => .param (if i == old then new else i)
    | .add a b => .add (swap old new a) (swap old new b)
    | .sub a b => .sub (swap old new a) (swap old new b)
    | .mul a b => .mul (swap old new a) (swap old new b)
    | .neg a => .neg (swap old new a)
    | e => e
  !checkInventory (dropZero inactive) &&
  !checkInventory (dropZero (c 0 *ₑ (firstLimb 0 *ₑ c 181))) &&
  !checkInventory (dropZero
    (c 0 *ₑ (firstLimb 14 *ₑ c 210 -ₑ (k 1 +ₑ c 209 *ₑ k (-1))))) &&
  !checkInventory (dropZero (c 0 *ₑ picks -ₑ c 211)) &&
  !checkInventory (dropZero (c 211 *ₑ (difference 0 *ₑ c 212))) &&
  !checkInventory (dropZero
    (c 232 *ₑ (difference 7 *ₑ c 234 -ₑ (k 1 +ₑ c 233 *ₑ k (-1))))) &&
  !checkInventory (dropZero (c 220 *ₑ c 221 -ₑ c 223)) &&
  !checkInventory (dropZero (c 232 *ₑ c 233 -ₑ c 235)) &&
  !checkInventory (dropZero (c 235 *ₑ weighted -ₑ c 236)) &&
  !checkInventory (dropZero (c 0 *ₑ ((k (-6) +ₑ c 7) *ₑ c 237))) &&
  !checkInventory (dropZero
    (c 0 *ₑ ((k (-10) +ₑ c 7) *ₑ c 242 -ₑ (k 1 +ₑ c 241 *ₑ k (-1))))) &&
  !checkInventory (dropZero (c 0 *ₑ eliminators -ₑ c 243)) &&
  !checkInventory (edit air fun a => { a with zeros := a.zeros.map (swap 945 947) }) &&
  !checkInventory (edit air fun a => { a with zeros := a.zeros.map (swap 607 605) }) &&
  !checkInventory (edit air fun a => { a with
    interactions := a.interactions.take 32 ++ a.interactions.drop 33 }) &&
  !checkInventory (edit air fun a => { a with
    interactions := a.interactions.map fun it =>
      if it.bus == bus then { it with message := [c 1, c 236, c 237] } else it }) &&
  !checkInventory (edit 12 fun a => { a with interactions := provider :: a.interactions }) &&
  !checkInventory (edit Shape.air fun a => { a with
    interactions := a.interactions.map fun it =>
      if it.bus == bus then { it with count := c 57 } else it }) &&
  !checkInventory (edit air fun a => { a with id := 12 })

#guard Generated.candidateCircuit.any checkMutations

/-- The two alternatives of an interaction on the NatOp bus. -/
theorem interaction_of_inventory {key : OracleCircuit} {a : Air} {i : Nat} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (atRegister : a.interactions[i]? = some it) (onBus : it.bus = bus) :
    Range.requestCountBit a.zeros it.count = true ∨
      (a.id = air ∧ i = register ∧ it = provider) := by
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem
  have hi := List.all_eq_true.mp ha (it, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atRegister)
  simp only [onBus, bne_self_eq_false, Bool.false_or, checkInteraction] at hi
  by_cases request : it.weight = 1
  · exact .inl (by simpa [request] using hi)
  · simp only [beq_eq_false_iff_ne.mpr request, Bool.false_eq_true, ite_false,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    exact .inr ⟨hi.1.1, hi.1.2, hi.2⟩

/-- The layout of the AIR at index 11. -/
theorem layout_of_inventory {key : OracleCircuit} {a : Air}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[air]? = some a) :
    a.interactions[register]? = some provider ∧ inactive ∈ a.zeros ∧
      ∀ e ∈ zeros, e ∈ a.zeros := by
  have ok := (Bool.and_eq_true_iff.mp checked).2
  simp only [airAt, Option.any_some, layout, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at ok
  exact ⟨ok.1.1.2, ok.1.2, fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 e he)⟩

end VLean.K.NatOp
