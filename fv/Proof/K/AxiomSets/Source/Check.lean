import Proof.K.AxiomSets.Source.Rows

/-! The inventory of declaration rows on the decoded candidate, with negative
controls. Each control takes away one part of the link between the Slot
record, its AXSET field, the store read and the hashed limbs. The edited AIR
is checked alone, and a key that contains it is then rejected as well. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Source
open Swirl ExportCore Slot

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def edit (a : Air) (old : Interaction → Bool) (f : Interaction → List Interaction) : Air :=
  { a with interactions := a.interactions.flatMap fun it => if old it then f it else [it] }

private def setAt (i : Nat) (e : Swirl.Expr) (it : Interaction) : List Interaction :=
  [{ it with message := it.message.set i e }]

private def isSlot (a : Air) (route : Route) (it : Interaction) : Bool := tiesSlot a route it

private def isSet (a : Air) (route : Route) (it : Interaction) : Bool :=
  it.bus == 34 && a.interactions.any fun slot =>
    slot.bus == 7 && tiesSlot a route slot && readsSet a route slot it

/-- The equations between the digest read and the hashed limbs. There are
none if both use the same columns. -/
private def equations (a : Air) (route : Route) : List Swirl.Expr :=
  (a.interactions.filter (isSet a route)).flatMap fun it =>
    (List.zip (it.message.drop 3) (limbs route).exprs).flatMap fun (x, y) =>
      if x == y then [] else
        [.mul (c route.gateCol) (.sub x y), .mul (c route.gateCol) (.sub y x)].filter a.zeros.contains

/-- For one route: the Slot request deleted, without its selector, at another
slot or with another AXSET field, the set read deleted, without its selector,
of another set or with one limb changed, and each equation deleted. The new
AXSET field is not zero: AIRs 213 and 214 also read the reserved empty set and
equate it with the digest of the slot, so zero would still be a sound field. -/
def mutations (a : Air) (route : Route) : List Air :=
  [edit a (isSlot a route) fun _ => [],
    edit a (isSlot a route) fun it => [{ it with count := k 0 }],
    edit a (isSlot a route) (setAt 0 (k 0)),
    edit a (isSlot a route) (setAt 6 (c route.occurrence)),
    edit a (isSet a route) fun _ => [],
    edit a (isSet a route) fun it => [{ it with count := k 0 }],
    edit a (isSet a route) (setAt 0 (k 0))] ++
  (List.range 8).map (fun i => edit a (isSet a route) (setAt (3 + i) (k 0))) ++
  (equations a route).map fun e => { a with zeros := a.zeros.filter (· != e) }

private def only (key : OracleCircuit) (a : Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := [a] } }

/-- Each route has its AIR in the key, and each control on it is rejected. -/
def checkMutations (key : OracleCircuit) : Bool :=
  checkInventory key && declarations.all fun route =>
    key.circuit.airs.any (·.id == route.air) &&
      key.circuit.airs.all fun a => a.id != route.air ||
        checkInventory (only key a) &&
          (mutations a route).all fun b => !checkInventory (only key b)

/-- The number of rejected controls. -/
def controls (key : OracleCircuit) : Nat :=
  (declarations.map fun route => (key.circuit.airs.map fun a =>
    if a.id == route.air then (mutations a route).length else 0).sum).sum

/-- An edited AIR rejects every key that contains it. -/
theorem rejected_of_only {key other : OracleCircuit} {a : Air} (member : a ∈ key.circuit.airs)
    (bad : checkInventory (only other a) = false) : checkInventory key = false := by
  by_contra good
  have all := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false good) a member
  simp only [checkInventory, only, List.all_cons, List.all_nil, Bool.and_true] at bad
  exact Bool.false_ne_true (bad.symm.trans all)

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMutations

/-- Fifteen controls for each of the 35 routes, and eight equations for each
of the 11 imports and the four quotient parts. -/
example : declarations.length = 35 := by decide
#guard Generated.candidateCircuit.any fun key => controls key == 35 * 15 + 15 * 8

end VLean.K.AxiomSets.Source
