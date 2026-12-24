import Proof.K.Slot.PublicNames.Routing

/-! Public slot names identify slots within one checked production K batch.
The name is the eight-limb digest in the slot payload after its seven scalar
fields. Kinds 0–3 are axiom, definition, theorem and opaque. -/

set_option autoImplicit false
namespace VLean.K.Slot.PublicNames

open Swirl Expressions

/-- Two public reads in the same batch with the same name digest have the
same slot ID, regardless of the declaration kinds. -/
theorem public_reads_same_id {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {id other : F} {fields otherFields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (left : PublicRead traces id fields) (right : PublicRead traces other otherFields)
    (same : (fields.drop 7).take 8 = (otherFields.drop 7).take 8) :
    id = other := by
  have rightName := right.occurs batch checked
  rw [← same] at rightName
  exact occurrences_same_id batch checked (left.occurs batch checked) rightName

/-- Two unit slot-bus requests for point declarations with equal name
digest limbs use the same slot ID. -/
theorem point_requests_same_id {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {id other : F} {fields otherFields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (left : ((7, id :: fields), (1 : F)) ∈ events)
    (right : ((7, other :: otherFields), (1 : F)) ∈ events)
    (leftKind : fields.headD 0 ∈ ([0, 1, 2, 3] : List F))
    (rightKind : otherFields.headD 0 ∈ ([0, 1, 2, 3] : List F))
    (same : (fields.drop 7).take 8 = (otherFields.drop 7).take 8) :
    id = other :=
  public_reads_same_id batch checked
    (point_read_public batch checked left leftKind)
    (point_read_public batch checked right rightKind) same

#print axioms point_store_row_public
#print axioms point_read_public
#print axioms public_reads_same_id
#print axioms point_requests_same_id

end VLean.K.Slot.PublicNames
