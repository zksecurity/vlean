/- Run with `lake env lean --run Proof/K/Range/Check.lean`. -/
import Proof.K.Range

set_option autoImplicit false

open VLean VLean.K VLean.Swirl

def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate slot decoding failed")
  unless Range.providersMatch key do
    throw (IO.userError "K range provider AIR inventory changed")
  unless Range.routingMatches key do
    throw (IO.userError "K range requester count check failed")
  unless Range.highSplitsMatch key do
    throw (IO.userError "K range12 requester is missing its split")
  unless Exports.checkInventory key do
    throw (IO.userError "K export-node AIR inventory check failed")
  let some a := key.circuit.airs[5]?
    | throw (IO.userError "K export-node AIR missing")
  let diff : Expr := .add (.add (.lit (-1)) (.cur 2)) (.mul (.cur 3) (.lit (-1)))
  unless Range.splitMatches a (.cur 0) (.cur 3) (.cur 8) (.cur 9) &&
      Range.splitMatches a (.cur 0) (.cur 2) (.cur 6) (.cur 7) &&
      Range.splitMatches a (.cur 0) diff (.cur 12) (.cur 13) &&
      Range.strictDifferenceMatches diff (.cur 3) (.cur 2) do
    throw (IO.userError "K export-node strict comparison changed")
  IO.println "Matched K AIRs 0 and 1, every range requester count, every range12 split, and the AIR 5 strict comparison"

#print axioms Range.provider_row_index
#print axioms Range.provider_table
#print axioms Range.providers_of_match
#print axioms Range.requestCountBit_sound
#print axioms Range.unit_lookup
#print axioms Range.lookupBounds_of_checked
#print axioms Range.recombine28
#print axioms Range.lt28
#print axioms Range.high_split_of_inventory
#print axioms Range.strictDifferenceMatches_sound
#print axioms Range.split_of_checked
#print axioms Range.strict_of_checked_difference
#print axioms Range.strict_of_checked
#print axioms Range.exportNode_left_lt_count
