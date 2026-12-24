import Proof.K.Nested.Levels

set_option autoImplicit false
open VLean.K

/-- Check the layout against the generated production key. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate circuit failed layout or compression count checks")
  unless Stores.checkInventory key && Levels.checkAir key && Arrays.checkInventory key do
    throw (IO.userError "K level or array store inventory mismatch")
  unless Nested.Levels.checkInventory key do
    throw (IO.userError "K ClNeq, LConcat or NpLvNeqA inventory mismatch")
  IO.println "Matched 7 ClNeq, 2 LConcat and 4 NpLvNeqA providers in AIR 241"

#print axioms Nested.Levels.clNeq_of_request
#print axioms Nested.Levels.lConcat_of_request
#print axioms Nested.Levels.npLvNeqA_of_request
