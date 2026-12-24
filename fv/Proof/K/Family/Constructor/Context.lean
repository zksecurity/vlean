import Proof.K.Family.Constructor.Inventory
import Proof.K.Family.Recursive.Target

/-! The context of a constructor row. Its request on bus 70 is answered by the
`adm-family` row of one member, which fixes the member at the row's position,
its motive, the type and recursor constants at the block's levels, the index
count and the elimination flag.

The index count comes from the actual context request. The universe count
comes from the recursor slot record. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl Core Core.Families Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Family.Recursive (Keyed Describes CountsUniverses describes_of_row target)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {b : Block}

/-- The provider of the context has the fields of the `FamilyTarget` provider. -/
theorem target_of_context (live : Active params events memberRow r) :
    Active params events target r :=
  ⟨live.live, live.zero, live.send, live.bound⟩

/-- The context request of a constructor row describes a member of the block. -/
theorem describes_of_context (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) (checked : checkInventory key = true)
    (get : Arrays.checkGet key = true) (levelAir : Levels.checkAir key = true)
    (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (live : Active params events ctorRow r)
    (keyed : Keyed d traces b (cell r.cur 31) (cell r.cur 338) (cell r.cur 409))
    (counted : CountsUniverses d events b)
    (indices : ∀ m, b.members[(cell r.cur 148).val]? = some m →
      (cell r.cur 266).val = m.numIndices) :
    ∃ m, Describes d traces b m (cell r.cur 259) (cell r.cur 148) (cell r.cur 151) (cell r.cur 250)
      (cell r.cur 329) (cell r.cur 206) (cell r.cur 266) := by
  obtain ⟨m, among, q, provider, payload⟩ := provider_of_request store.batch
    (checkInventory_context checked) (by decide)
    (live.request (bus := 70) (message := contextMessage) (by decide))
  rw [List.mem_singleton] at among
  subst among
  simp only [memberRow, contextMessage, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at payload
  obtain ⟨block, recs, ps, levels, pre, motives, _, _, i, _, _, _, _, ind, motive, _, recursor, _,
    large, _, _, _, nidx, _⟩ := payload
  rw [← block, ← recs, ← levels] at keyed
  rw [← i, ← nidx] at indices
  rw [← motives, ← i, ← ind, ← motive, ← recursor, ← large, ← nidx]
  exact describes_of_row store reader get levelAir levelParams (target_of_context provider) keyed
    counted indices

end VLean.K.Family.Constructor
