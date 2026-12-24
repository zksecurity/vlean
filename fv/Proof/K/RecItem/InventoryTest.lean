import Proof.K.RecItem

/-! Check the exact bus 82 and bus 40 registers in the generated production circuit. -/

namespace VLean.K.RecItem

set_option maxRecDepth 8192 in
#guard Generated.candidateCircuit.any fun key =>
  checkInventory key &&
  (key.circuit.airs.flatMap (fun a =>
    a.interactions.filter fun i => i.bus == 82 && i.weight == 0)).length == 7 &&
  (key.circuit.airs.flatMap (fun a =>
    a.interactions.filter fun i => i.bus == 40)).length == 3

#print axioms opens_of_requests
#print axioms imported_of_link
#print axioms LocalPlan.opens
#print axioms LocalPlan.reads
#print axioms LocalPlan.chain_owner
#print axioms LocalPlan.chain_position
#print axioms LocalRow.binds_operands
#print axioms source_of_request
#print axioms readsRecItem

end VLean.K.RecItem
