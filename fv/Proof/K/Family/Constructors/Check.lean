import Proof.K.Family.Constructors.Mutations

/-- Run with `lake env lean --run Proof/K/Family/Constructors/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  for (name, matched) in [
      ("direct rows", VLean.K.Family.Constructors.checkInventory key),
      ("constructor names", VLean.K.Family.Constructors.Names.checkInventory key),
      ("opening operators", VLean.K.Family.Constructors.checkOpening key),
      ("spans", VLean.K.Spans.checkInventory key),
      ("slots", VLean.K.Slot.checkInventory key),
      ("level predicates", VLean.K.Levels.Predicates.checkInventory key),
      ("level parameters", VLean.K.Nested.HeaderRest.checkLevelParams key),
      ("applications", VLean.K.Judgment.Quotient.checkApps key),
      ("array reversal", VLean.K.Nested.ArrayOps.checkReverse key)] do
    unless matched do
      throw (IO.userError s!"K direct constructor inventory mismatch: {name}")
  let some tried := VLean.K.Family.Constructors.checkMutations key
    | throw (IO.userError "A mutation of the direct constructor rows was accepted")
  IO.println s!"Matched {(VLean.K.Family.Constructors.allBuses.map (·.2.length)).sum} direct constructor \
    rows on {VLean.K.Family.Constructors.allBuses.length} buses in candidateCircuit and rejected \
    {tried} mutations"
