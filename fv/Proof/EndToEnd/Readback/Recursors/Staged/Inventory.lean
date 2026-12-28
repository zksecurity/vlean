import Proof.K.Slot.FamilyIds

/-! The seal of a staged block starts the chain of its member digests with a
header that holds the number of its members, column 23. The other registers
of the seal and its member rows are in the inventories of their folders. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl K
open LevelNorm (Member)
open Nested.Publication (headerCall)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The compression of the header `[52, universes, params, members]`. The
chain of the seal starts from its output at column 109. -/
def headerRow : Member :=
  Slot.FamilyIds.rule 213 4 [] [headerCall 4 [k 52, c 88, c 57, c 23, k 0, k 0, k 0, k 0] 109] []

def checkHeader (key : OracleCircuit) : Bool :=
  (key.circuit.airs[headerRow.air]?).any (Nested.Header.contains headerRow)

/-- The checks of the exported key behind the link of a staged member. -/
structure StagedKey (key : OracleCircuit) : Prop where
  header : checkHeader key = true
  sealed : Family.Seal.checkInventory key = true
  published : Slot.FamilyIds.checkInventory key = true

end VLean.EndToEnd.Recursors
