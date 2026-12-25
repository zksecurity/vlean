import Proof.K.AxiomSets.Replay

/-! A theorem row reads the record of its own slot, whose set is the
exported one. The slot of the theorem is thus always below its own bound.
A slice that contains every slot below the bound cannot forget an
installed proof of the theorem. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core.Admission
open Core.Families (Context)
open History (Assignment)
open History.Locality (Transfer)
open ExportCore (Route ActiveRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : Assignment} {bound : List J0.Digest} {keep : Nat → Prop} {Γ Δ : Context}
  {route : Route} {a : Air} {r : Frame} {out : List Event}

/-- A kept slot that is fresh in the target is fresh in the source. -/
theorem fresh_of_kept (base : Transfer keep Γ Δ) {i : Nat} (kept : keep i) (fresh : Fresh Δ i) :
    Fresh Γ i :=
  fun n t q typed => fresh n t q (base.agree.constType i n t q kept typed)

theorem theorem_within (layout : History.Layout key) (checks : Checks key)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out b.events)
    (selected : route.air = 203) (opening : Opens log bound (route.entry params r).axiomSet)
    (sorted : bound.Pairwise (· < ·)) (name : ConLeche.Name) :
    Within b ids bound ((b.reading ids).point route.air r name).index := by
  have req := row.theorem_admission_requests layout.points.theoremRow member selected
  obtain ⟨len, opened, read⟩ := point_read checks.reads member row (by simp [selected])
  rw [selected] at read ⊢
  exact ⟨cell r.cur 30, cell r.cur 31, cell r.cur 36, ⟨_, _, _, _, _, _, req.slot⟩, rfl,
    len, opened, _, bound, read, opening, sorted, fun _ h => h⟩

/-- With every slot below the bound kept, as in `point_support`, a fresh
target slot already implies a fresh source slot. To replace an installed
proof, the slice has to leave out the slot of the theorem. -/
theorem fresh_of_within (layout : History.Layout key) (checks : Checks key)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out b.events)
    (selected : route.air = 203) (opening : Opens log bound (route.entry params r).axiomSet)
    (sorted : bound.Pairwise (· < ·)) (name : ConLeche.Name) (inside : ∀ i, Within b ids bound i → keep i)
    (base : Transfer keep Γ Δ)
    (fresh : Fresh Δ ((b.reading ids).point route.air r name).index) :
    Fresh Γ ((b.reading ids).point route.air r name).index :=
  fresh_of_kept base
    (inside _ (theorem_within layout checks member row selected opening sorted name)) fresh

end VLean.K.AxiomSets
