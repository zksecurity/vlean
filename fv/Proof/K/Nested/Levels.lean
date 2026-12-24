import Proof.K.Nested.Levels.LvNeqA

/-! Interpretation of ClNeq (217), LConcat (221), and NpLvNeqA (218) from
`docs/nested-public/level.md`. The proofs use the authenticated level and
level-array stores of the same checked K batch as the unit request. -/

set_option autoImplicit false
namespace VLean.K.Nested.Levels

/-- All three unranked buses have their documented providers and row checks. -/
def checkInventory (key : Swirl.OracleCircuit) : Bool :=
  checkClNeq key && checkLConcat key && checkNpLvNeqA key

end VLean.K.Nested.Levels
