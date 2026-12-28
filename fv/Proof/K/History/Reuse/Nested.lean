import Proof.K.History.Reuse.Nested.Links
import Proof.K.History.Reuse.Nested.Slots

/-! The coordinates and the slots needed to reuse a nested block, from its
checked header row, its recovered tables and static checks of the key. The
block is not assumed to be in the history, and its typing is not used. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions
open Nested Nested.Formation
open Family.Parent (ParentChecks)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

theorem nested_reuse (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
    (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
    (names : NameChecks key) (spans : Spans.checkInventory key = true) :
    Reuse.Links ids log (b.nestedBlock ids H r) ∧ Reuse.Slots b ids (b.nestedBlock ids H r) :=
  ⟨b.nested_reuse_links ids layout setup checks row base names,
    b.nested_reuse_slots ids layout setup row base checks.publication spans⟩

end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.nested_reuse
