import Proof.K.AxiomSets.Union

set_option autoImplicit false
namespace VLean.K.AxiomSets.Union

open Swirl LevelMax

local notation "c" => Swirl.Expr.cur

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def dropZero (key : OracleCircuit) (id : Nat) (e : Swirl.Expr) : OracleCircuit :=
  edit key id fun a => { a with zeros := a.zeros.erase e }

private def dropRequest (key : OracleCircuit) (id : Nat) (i : Interaction) : OracleCircuit :=
  edit key id fun a => { a with interactions := a.interactions.erase i }

/-- Negative controls on the decoded candidate. Every mutation changes a
constraint or register used by the proof. -/
def checkMutations (key : OracleCircuit) : Bool :=
  let emptyLimb := (comparisonZeros 5 0 0).headD (.lit 0)
  let destinationLimb := (comparisonZeros 277 1 7).headD (.lit 0)
  let wrongMember := edit key 20 fun a => { a with
    interactions := a.interactions.map fun i =>
      if i == memberRead 3 31 then { i with message := c 2 :: words 11 } else i }
  let wrongCount := edit key 20 fun a => { a with
    interactions := a.interactions.map fun i =>
      if i == previousSubset then { i with message := [c 1, c 2, c 3, c 4, c 5] } else i }
  let foreignProvider := edit key 19 fun a => { a with
    interactions := memberRow.provider 36 :: a.interactions }
  !checkRequests (dropZero key 19 emptyLimb) &&
  !checkRequests (dropZero key 19 destinationLimb) &&
  !checkRequests (dropZero key 19 (requiresOpen 141)) &&
  !checkRequests (dropRequest key 19 (recordRead (c 1) 175)) &&
  !checkRequests (dropRequest key 19 (subsetRead 277 (c 4) (c 1) (.lit 0) (.lit 0))) &&
  !checkRequests (dropRequest key 19 (subsetRead 413 (c 1) (c 2) (c 3) (c 4))) &&
  !checkRequests (dropZero key 20 choiceSum) &&
  !checkRequests (dropZero key 20 (choiceFlag 0)) &&
  !checkRequests (dropZero key 20 (choiceGate 2)) &&
  !checkRequests (dropRequest key 20 subsetPrefix) &&
  !checkRequests wrongMember &&
  !checkRequests wrongCount &&
  !checkRequests foreignProvider &&
  !checkPrefixOrder (dropZero key 17 (.mul .transition (.sub (c 3) (.next 0)))) &&
  !checkPrefixOrder (dropZero key 17 (.sub (.mul (c 3) (c 8)) (c 10))) &&
  !checkPrefixOrder (dropRequest key 17 ⟨0, [c 11], c 10, 1⟩)

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMutations

#print axioms empty_signed_of_run
#print axioms prefix_reads_agree
#print axioms member_of_request
#print axioms member_of_opening
#print axioms subset_step
#print axioms subset_prefix
#print axioms subset_of_request
#print axioms subset_below_of_request
#print axioms positive_subset_below_of_request
#print axioms union_of_request
#print axioms union_exact_of_request

end VLean.K.AxiomSets.Union
