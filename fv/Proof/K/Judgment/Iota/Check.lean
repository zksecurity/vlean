import Proof.K.CandidateSlots
import Proof.K.Judgment.Iota.Layout
import Proof.K.Judgment.Stuck.Inventory

/-! The layouts of AIRs 166, 167 and 168 on the decoded production key,
with a negative control for every rank gap between a row and its metadata
requests. The rows interpret RecData, CtorData, RecK, CtorOf and RecItem
only below their own rank, so each gap has to be checked in the circuit. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl
local notation "c" => Swirl.Expr.cur

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

/-- Remove the range check on the low limb of the gap above `child`. -/
private def dropGap (key : OracleCircuit) (id child : Nat) : OracleCircuit :=
  edit key id fun a => { a with
    interactions := a.interactions.filter fun it => !(it.bus == 0 && it.message == [c (child+1)]) }

/-- The row and the first column of each metadata rank it reads. -/
def metadataRanks : List (Nat × Nat) :=
  [ordinaryCols, succCols, kCols].flatMap (fun m => [(m.air, m.recRank), (m.air, m.ctorRank)]) ++
    [(168, 341)]

/-- Normal's partial recursor and the three recursor cases of Stuck
also consume declaration data. Remove the low limb of each gap separately. -/
def checkRankControls (key : OracleCircuit) : Bool :=
  (metadataRanks.all fun (air, child) => !checkInventory (dropGap key air child)) &&
  !Normal.checkInventory (dropGap key 237 74) &&
  ([203,224,258,279,284,155,169].all fun child =>
    !Stuck.checkInventory (dropGap key 234 child))

#guard metadataRanks = [(166, 255), (166, 269), (167, 264), (167, 278), (168, 315), (168, 318), (168, 341)]
#guard Generated.candidateCircuit.any fun key =>
  checkInventory key && Normal.checkInventory key && Stuck.checkInventory key && checkRankControls key

end VLean.K.Judgment.Iota
