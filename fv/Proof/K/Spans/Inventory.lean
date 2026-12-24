import Proof.K.Stores.Inventory

/-! The AIR 207 constraints used to interpret K's AdmissionSpan bus. -/

set_option autoImplicit false
namespace VLean.K.Spans
open Swirl

local notation "c" => Swirl.Expr.cur

def provider : Interaction :=
  ⟨59, [c 4, c 3, c 1, c 2], .neg (c 23), 0⟩

def stagedBit : Expr :=
  .mul (c 0) (.mul (c 4) (.add (.lit (-1)) (c 4)))

def stagedProduct : Expr :=
  .sub (.mul (c 0) (c 4)) (c 5)

def pointGate : Expr :=
  .add (c 0) (.mul (c 5) (.lit (-1)))

def nextLive : Expr :=
  .mul .transition (.sub (c 6) (.next 0))

def positiveDifference : Expr :=
  .add (.lit (-1)) (c 1)

def strictDifference (left right : Expr) : Expr :=
  .add (.add (.lit (-1)) right) (.mul left (.lit (-1)))

def rowConstraints : List Expr :=
  [Stores.off 23, Stores.off 6, nextLive, stagedBit, stagedProduct,
    .mul pointGate (.sub (c 1) (c 2)), .mul pointGate (c 3)]

/-- The provider gate, the live-prefix and point/staged constraints, and all
five authenticated splits used by the span proof. -/
def shapeMatches (a : Air) : Bool :=
  a.id == 207 && decide (provider ∈ a.interactions) &&
  (rowConstraints.all fun expr => decide (expr ∈ a.zeros)) &&
  Range.splitMatches a (c 0) (c 1) (c 7) (c 8) &&
  Range.splitMatches a (c 0) (c 2) (c 9) (c 10) &&
  Range.splitMatches a (c 0) positiveDifference (c 11) (c 12) &&
  Range.splitMatches a (c 5) (strictDifference (c 1) (c 2)) (c 13) (c 14) &&
  Range.splitMatches a (c 6) (strictDifference (c 2) (.next 1)) (c 21) (c 22)

/-- Check the AdmissionSpan provider at AIR 207 and require every other
bus 59 interaction to have a checked Boolean count. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs[207]?).any shapeMatches &&
  key.circuit.airs.all (fun a => a.interactions.all fun it =>
    it.bus != 59 || Range.requestCountBit a.zeros it.count || (a.id == 207 && it == provider))

theorem shape_of_inventory {key : OracleCircuit} {a : Air}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[207]? = some a) :
    shapeMatches a = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  simpa only [airAt, Option.any_some] using checked.1

theorem route_of_inventory {key : OracleCircuit} {a : Air} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (registered : it ∈ a.interactions) (bus : it.bus = 59) :
    Range.requestCountBit a.zeros it.count = true ∨ (a.id = 207 ∧ it = provider) := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  have route := List.all_eq_true.mp (List.all_eq_true.mp checked.2 a airMem)
    it registered
  simpa only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] using route

end VLean.K.Spans
