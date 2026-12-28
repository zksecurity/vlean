import Proof.K.Family.Constructors.Mutations

namespace VLean.K.Family.Constructors

def checkConcrete (key : Swirl.OracleCircuit) : IO Unit := do
  for (name, matched) in [
      ("direct rows", checkInventory key),
      ("constructor names", Names.checkInventory key),
      ("opening operators", checkOpening key),
      ("spans", VLean.K.Spans.checkInventory key),
      ("slots", VLean.K.Slot.checkInventory key),
      ("level predicates", VLean.K.Levels.Predicates.checkInventory key),
      ("level parameters", VLean.K.Nested.HeaderRest.checkLevelParams key),
      ("applications", VLean.K.Judgment.Quotient.checkApps key),
      ("array reversal", VLean.K.Nested.ArrayOps.checkReverse key)] do
    unless matched do
      throw (IO.userError s!"K direct constructor inventory mismatch: {name}")
  let some tried := checkMutations key
    | throw (IO.userError "A mutation of the direct constructor rows was accepted")
  IO.println s!"Matched {(allBuses.map (·.2.length)).sum} direct constructor \
    rows on {allBuses.length} buses in candidateCircuit and rejected \
    {tried} mutations"

end VLean.K.Family.Constructors
