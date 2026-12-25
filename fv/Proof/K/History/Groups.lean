import Proof.K.History.Groups.Table

/-! The source-group table of a batch. A block type request carries the bound
root over a structural root and an interface root, so all requests with one key
open the same two roots. This is the consistency that the table needs, and no
condition on the requests of the batch remains. -/
set_option autoImplicit false
namespace VLean.K.History.Groups
open Swirl J0 Core.Admission Core.Families Core.Families.Nested
open K.Nested.Formation.SourceGroup

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {b : Batch key params log}

theorem groups_of_bound (layout : Layout key) (setup : Setup params log)
    (view : Nested.View.checkInventory key = true) (prefixes : checkInventory key = true)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (old : Admitted ids log ds Γ) (ev : Evidence ids log ds) :
    ∃ roots, b.GroupsAt ids ds Γ roots :=
  groups_of_consistent layout setup view prefixes interfaces arities old ev
    (consistent_of_bound setup.good)

end VLean.K.History.Groups
