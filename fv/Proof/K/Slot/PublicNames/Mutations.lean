import Proof.K.Slot.PublicNames.Layout

/-! Reject changes to the decoded candidate that remove a dependency of the
proof or add an alternate route on the public-name bus. -/

set_option autoImplicit false
namespace VLean.K.Slot.PublicNames

open Swirl AxiomSets

private def rejects (key : OracleCircuit) (index : Nat) (changeAir : Air → Air) : Bool :=
    (key.circuit.airs[index]?).any fun a =>
      !checkInventory { key with circuit := { key.circuit with
        airs := key.circuit.airs.set index (changeAir a) } }

private def deleteZero (z : Swirl.Expr) (a : Air) : Air :=
  { a with zeros := a.zeros.filter (· != z) }

def checkMutations (key : OracleCircuit) : Bool :=
  rejects key 11 (deleteZero (.mul (.cur 38) (.sub kindGap (.add (.cur 41) (.mul (.cur 42) (.lit 65536)))))) &&
  rejects key 11 (fun a => { a with interactions := a.interactions.map fun i =>
    if i == provideName then { i with count := publicGate } else i }) &&
  rejects key 12 (deleteZero (Stores.off 10)) &&
  rejects key 12 (deleteZero nextGate) &&
  rejects key 12 (deleteZero (rebase (searching 8))) &&
  rejects key 12 (fun a => { a with interactions := a.interactions.filter (fun i =>
    i != range16 (.cur 13) (.cur 14)) }) &&
  rejects key 12 (fun a => { a with interactions := a.interactions.filter (· != takeName) }) &&
  rejects key 13 (fun a => { a with interactions := takeName :: a.interactions })

end VLean.K.Slot.PublicNames
