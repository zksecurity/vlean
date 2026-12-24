import Proof.K.Slot.BoundOpening

/-! The definition INFO commits to the arity, type digest and value digest
on the same import row. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl J0 ExportCore
open private initial_logged from Proof.K.Slot.Interface
open private row_logged from Proof.K.Point.Opening

/-- The complete tag-65 INFO preimage of a definition. -/
def ValueOpening (log : Log) (info : Digest) (arity : F) (ty value : Digest) : Prop :=
  Absorb log zero [Point.header 65 arity, ty, value] info

theorem ValueOpening.typeOpening {log : Log} {info ty value : Digest} {arity : F}
    (opening : ValueOpening log info arity ty value) : TypeOpening log info arity ty :=
  ⟨65, List.replicate 6 0, [ty, value], opening, by rfl⟩

namespace Interface

private def definitionPlan : Plan := (plan 51).get (by decide)

def checkValueOpening (a : Air) : Bool :=
  definitionPlan.check a

theorem value_opening {a : Air} {r : Frame} {params : Array F} {events out : List Event}
    {log : Log} (checked : checkValueOpening a = true) (compress : UnitCompressLogged log events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) :
    ValueOpening log (Point.digest r 50) (cell r.cur 25) (Point.digest r 26) (Point.digest r 68) := by
  simp only [checkValueOpening, Plan.check, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at checked
  obtain ⟨⟨⟨⟨⟨⟨width, initial⟩, _⟩, typed⟩, value⟩, _⟩, tied⟩ := checked
  have send (it : Interaction) (mem : it ∈ a.interactions) := included _ (L.row_emit accepted mem)
  have first := initial_logged width compress live (send _ initial)
  have ty := row_logged 108 26 compress live (send _ typed)
  have val := row_logged 116 68 compress live (send _ (value.resolve_left (by decide)))
  have eq := Address.tied_sound (row_total accepted).1
    (show total params r (.cur 0) = 1 from live) tied
  change ((Limbs.row 124).exprs.map (total params r)) =
    ((Limbs.row 50).exprs.map (total params r)) at eq
  have aligned : Point.digest r 124 = Point.digest r 50 := by
    simpa only [Point.digest, Limbs.exprs, List.map_map, Function.comp_def, total] using eq
  rw [← aligned]
  exact .step first (.step ty (.step val .done))

end Interface
end VLean.K.Slot
