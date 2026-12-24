import Proof.K.Family.Assembly.Premises
import Proof.K.CandidateSlots

/-! The checks that the assembly of a staged block adds to the judgment
inventory, on the candidate circuit. They hold together on one key. -/

/-- Run with `lake env lean --run Proof/K/Family/Assembly/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  for (name, matched) in [
      ("staged block", VLean.K.Family.Seal.checkInventory key),
      ("member rule", VLean.K.Family.Member.checkInventory key),
      ("recursor at the prefix", VLean.K.Family.Decoded.checkApplied key),
      ("constructor rule and helpers", VLean.K.Family.Constructor.checkAll key),
      ("visible fields", VLean.K.Family.Visibility.checkInventory key)] do
    unless matched do
      throw (IO.userError s!"K staged assembly inventory mismatch: {name}")
  IO.println "Matched the inventories of the staged family assembly"
