import Proof.K.History.Evidence.RuleHistory
import Proof.K.History.Tables

/-! Connect the absolute digest of the local item to the declaration
via the contribution of the very same row to the public interface. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions ExportCore Core.Admission TermAdmission
open Core.Families (Context)
open Family.RuleFields (giver_gives givers_plans Giver)
open RecItem (Opens LocalPlan localPlans LocalItem)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {i j count : F} {digest address hash : Digest}
  {rhs : VLean.Expr} (b : Batch key params log) (layout : Layout key)
  (setup : Setup params log) (checks : Family.Common.Checks key)
  (ok : Admitted ids log ds Γ) (rows : RuleHistory key params log ids ds)
include layout setup checks ok rows

theorem rule_of_plan {p : LocalPlan} {a : Air} {r : Frame} {out : List Event}
    (listed : p ∈ localPlans) (mem : a ∈ key.circuit.airs) (air : a.id = p.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ b.events)
    (live : cell r.cur p.gate = 1) (checked : p.check a = true)
    (slot : cell r.cur p.recursor = i) (index : total params r p.index = j)
    (hashed : rowDigest r p.digest = digest)
    (opens : Opens log count address hash digest)
    (expr : Expressions.Reads log (Judgment.references log ids.slot) hash rhs)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.recItem ((b.localReader ids).slot i) j.val count.val (ids.slot address) rhs := by
  obtain ⟨_, replay⟩ := setup.replay
  have store := b.store ids layout setup
  obtain ⟨ctor, body⟩ := p.reads b.evaluated store.external store.slots listed checked
    accepted included live
  have provider := p.opens replay b.logged checked accepted included live
  rw [hashed] at provider
  obtain ⟨rfl, rfl, rfl⟩ := opens.unique setup.good provider
  rw [expr.unique body]
  change Γ.2.recItem _ _ _ ((Judgment.references log ids.slot).slot _) _
  rw [ctor]
  rw [← givers_plans] at listed
  obtain ⟨g, among, rfl⟩ := List.mem_map.mp listed
  have given := giver_gives among b.evaluated checks.relative.rules checks.relative.sealed
    layout.privacy mem air accepted included live
  simp only [Giver.message, List.map_cons, List.map_nil, total, slot, index] at given
  exact b.rule_of_history layout setup checks ok rows given typed

theorem local_item (item : LocalItem key params b.w.traces b.events log i j digest)
    (opens : Opens log count address hash digest)
    (expr : Expressions.Reads log (Judgment.references log ids.slot) hash rhs)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.recItem ((b.localReader ids).slot i) j.val count.val (ids.slot address) rhs := by
  obtain ⟨p, a, r, out, h⟩ := item
  exact b.rule_of_plan layout setup checks ok rows h.plan h.air h.airId h.accepted h.included
    h.live h.checked h.slot h.position h.digestEq opens expr typed

end VLean.K.History.Batch
