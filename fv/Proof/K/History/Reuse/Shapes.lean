import Proof.K.History.Reuse.Block
import Proof.Families.MutualCounts

/-! The facts retained to decide whether to reuse a package. The original
batch supplies a slot for each entry, even an entry never exported on its own. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {b : Batch key params log} {p : PublicBlock} {B : Core.Families.Block}

theorem Shape.ordinary (ev : BlockEvidence ids log B) (fields : FamilyFields ids log B)
    (links : Links ids log ⟨B, []⟩) (rules : FamilyRules b ids B) :
    Shape ids log ⟨B, []⟩ := by
  have pre : (PublicBlock.mk B []).recPrefix = B.recPrefix := by
    simp [PublicBlock.recPrefix, PublicBlock.recursors, Block.recPrefix, Block.constructorCount,
      List.map_map, Function.comp_def]
  refine ⟨ev, fields.toMemberFields, links, ?_, ?_⟩
  · intro r hr
    rw [pre]
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((List.mem_append.mp hr).resolve_right (by simp))
    exact ⟨m.isK, fields.recursor m hm⟩
  · intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((List.mem_append.mp hr).resolve_right (by simp))
    exact (rules m hm).size

theorem Shape.nested (ev : NestedEvidence ids log p) (fields : NestedFields ids log p)
    (links : Links ids log p) (rules : NestedRules b ids p) : Shape ids log p :=
  ⟨ev.original, fields.toMemberFields, links, fun r hr => ⟨false, fields.recursor r hr⟩,
    fun r hr => (rules r hr).size⟩

structure Placed (b : Batch key params log) (ids : Assignment) (p : PublicBlock) : Prop where
  shape : Shape ids log p
  slots : Slots b ids p

def Attached (key : OracleCircuit) (params : Array F) (log : Log) (ids : Assignment) :
    Declaration → Prop
  | .family B => ∃ b : Batch key params log, Placed b ids ⟨B, []⟩
  | .nested p => ∃ b : Batch key params log, Placed b ids p
  | _ => True

def Placements (key : OracleCircuit) (params : Array F) (log : Log) (ids : Assignment)
    (ds : List Declaration) : Prop := ∀ d ∈ ds, Attached key params log ids d

theorem Placements.add (prior : Placements key params log ids ds) {d : Declaration}
    (here : Attached key params log ids d) : Placements key params log ids (d :: ds) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact here
  · exact prior _ earlier

theorem Placed.transport {other : Assignment} (same : ids.slot = other.slot)
    (h : Placed b ids p) : Placed b other p := by
  cases ids; cases other
  dsimp only at same
  cases same
  have s := h.shape
  exact ⟨⟨⟨s.block.rooted, s.block.pairs, fun e he => s.block.counts e he⟩,
    ⟨s.members.former, s.members.ctor⟩, ⟨s.links.original, s.links.auxiliary⟩,
    s.prefix_, s.counts⟩, ⟨h.slots.entries, h.slots.auxiliary⟩⟩

theorem Placements.transport {other : Assignment} (same : ids.slot = other.slot)
    (prior : Placements key params log ids ds) : Placements key params log other ds := by
  intro d mem
  have h := prior d mem
  cases d with
  | point | quotient => trivial
  | family | nested =>
    obtain ⟨b, rows⟩ := h
    exact ⟨b, rows.transport same⟩

end VLean.K.History.Reuse
