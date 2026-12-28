import Proof.K.History.Evidence.Direct
import Proof.K.History.Evidence.Fields
import Proof.K.History.Evidence.DirectFields.Header
import Proof.K.History.Evidence.DirectFields.Recursor

/-! The interface fields of the blocks of AIR 213 and AIR 214.

The addresses of a decoded block of the empty rule or of a direct rule open to
interfaces with the counts and the flags of the block (`FamilyFields`). The
facts come from the rows that declare the entries: the row of the empty rule, the
header row of a direct block, and one row of the constructor loop for each
constructor. They do not depend on the multiplicities of the messages on buses
81, 83, 84 and 85, and the block need not be in the history. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Core Core.Families Expressions
open Family.DataFields (Describes)
open Family.DirectBatch (DirectBlock)
open Family.RecData (Provider)

local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment}

/-- The fields of a block do not depend on its names. -/
theorem fields_named {B : Block} {f : Nat → ConLeche.Name} (h : FamilyFields ids log B) :
    FamilyFields ids log (nameBlock f B) where
  former := by
    intro m mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    have own := h.former x inside
    rw [← List.length_map (nameConstructor f)] at own
    exact own
  ctor := by
    intro m mem y at_
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨z, listed, rfl⟩ := List.mem_map.mp at_
    exact h.ctor x inside z listed
  recursor := by
    intro m mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    have same : (nameBlock f B).recPrefix = B.recPrefix := by
      have lengths := congrArg (fun es : List Core.Families.Entry => es.length) (entries_named (f := f) (b := B))
      simp only [Block.entries, Block.formers, Block.recursors, nameBlock, List.length_append, List.length_map,
        List.length_zipIdx] at lengths
      simp only [Block.recPrefix, nameBlock, List.length_map]
      omega
    rw [same]
    exact h.recursor x inside

section
variable (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
include layout setup checks

/-- The fields of the block of an active row of the empty rule. -/
theorem empty_fields (recursors : Family.RecFields.Checks key) {name : Digest → ConLeche.Name}
    (y : Batch.Package b) (own : Family.Empty.IsRoute y.route) :
    FamilyFields ids log (b.emptyBlock ids name y.frame) := by
  have airId : y.air.id = 213 := y.active.airId.trans own.1
  have live : cell y.frame.cur 0 = 1 := own.2 ▸ y.active.live
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m mem
    cases List.mem_singleton.mp mem
    have found := Family.DataFields.local_describes b layout setup checks.members
      (s := Family.DataFields.locals[2]) (List.getElem_mem _) y.member airId y.active.accepted
      y.active.included live
    refine ⟨0, 0, 0, 0, ?_, rfl, rfl, rfl, rfl⟩
    change Describes log (ids.address (ids.slot _)) 84 _
    rw [ids.address_slot]
    exact found
  · intro m mem c at_
    cases List.mem_singleton.mp mem
    cases at_
  · intro m mem
    cases List.mem_singleton.mp mem
    obtain ⟨info, exposes, header⟩ := b.declared_header layout setup recursors (p := .empty) (by decide)
      y.member airId y.active.accepted y.active.included live
    refine ⟨info, ?_, 0, 0, 1, 0, 0, header, rfl, rfl, rfl, rfl⟩
    change Slot.FamilyIds.Exposes log (ids.address (ids.slot _)) info
    rw [ids.address_slot]
    exact exposes

/-- The fields of the block of a direct rule, in a positive sort or in `Prop`. -/
theorem direct_fields (recursors : Family.RecFields.Checks key) {K : Family.Constructors.Key} {last first : F}
    (x : DirectBlock b ids K last first) {nameOf : List F → ConLeche.Name} :
    FamilyFields ids log (x.block nameOf) := by
  obtain ⟨t, j, a, r, head⟩ := head_row layout setup checks.rules x
  obtain ⟨out, accepted, included⟩ := head.place.checked b.evaluated.evaluation
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
  have airId : a.id = 213 := (HeightLimit.covers_at cover head.place.1).1
  have mem := List.mem_of_getElem? head.place.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m inside
    cases List.mem_singleton.mp inside
    have found : Describes log (Address.read b.w.traces (cell r.cur 8)) 84
        [0, 0, cell r.cur 36, cell r.cur (204 + t.early)] := by
      cases t
      · exact Family.DataFields.local_describes b layout setup checks.members
          (s := Family.DataFields.locals[3]) (List.getElem_mem _) mem airId accepted included head.live
      · exact Family.DataFields.local_describes b layout setup checks.members
          (s := Family.DataFields.locals[4]) (List.getElem_mem _) mem airId accepted included head.live
    rw [head.former] at found
    refine ⟨0, 0, cell r.cur 36, _, ?_, rfl, rfl, ?_, head.recursive⟩
    · change Describes log (ids.address (ids.slot _)) 84 _
      rw [ids.address_slot]
      exact found
    · exact head.count.trans (List.length_map _).symm
  · intro m inside c at_
    cases List.mem_singleton.mp inside
    obtain ⟨y, listed, rfl⟩ := List.mem_map.mp at_
    obtain ⟨z, ⟨s, source, bus, a, r, out, mem, airId, accepted, included, live, slot, nf, values, count⟩,
      same, fields⟩ := head.supplied y listed
    have found := Family.DataFields.local_describes b layout setup checks.members source mem airId accepted
      included live
    rw [bus, slot, values] at found
    refine ⟨0, nf, ?_, rfl, count.trans fields⟩
    change Describes log (ids.address ((b.localReader ids).slot y.slot)) 85 _
    rw [← same]
    change Describes log (ids.address (ids.slot _)) 85 _
    rw [ids.address_slot]
    exact found
  · intro m inside
    cases List.mem_singleton.mp inside
    have found : ∃ info, Slot.FamilyIds.Exposes log (Address.read b.w.traces (cell r.cur 48)) info ∧
        Family.RecData.RecHeader log info 0 0 1 (cell r.cur 36) (total params r t.kFlag) := by
      cases t
      · exact (b.declaration_exposed layout setup recursors (p := .positive) (by decide) head.place head.live).1
      · exact (b.declaration_exposed layout setup recursors (p := .prop) (by decide) head.place head.live).1
    obtain ⟨info, exposes, header⟩ := found
    rw [head.recursor] at exposes
    refine ⟨info, ?_, 0, 0, 1, cell r.cur 36, _, header, rfl, ?_, rfl, head.isK⟩
    · change Slot.FamilyIds.Exposes log (ids.address (ids.slot _)) info
      rw [ids.address_slot]
      exact exposes
    · rw [head.count]
      simp [DirectBlock.block, Family.Constructors.block, Family.Constructors.member, Block.recPrefix,
        Block.constructors]

/-- **The fields of a decoded block of AIR 213 or 214.** The interfaces at its
addresses have the counts and the flags of the block. This holds for every
decoded block of the batch, before or after the block is admitted, and for
every multiplicity of its data messages. The inventory `_data` of the two data
buses is not used: the block comes from local rows, and `local_describes` needs
no inventory of the other providers. -/
theorem Decoded.fields (_data : Family.DataFields.checkInventory key = true)
    (recursors : Family.RecFields.Checks key) (s : Decoded b ids) : FamilyFields ids log s.block := by
  cases s with
  | empty y own => exact fields_named (empty_fields layout setup checks recursors y own)
  | direct x => exact fields_named (direct_fields layout setup checks recursors x)

end
end VLean.K.History.Direct

#print axioms VLean.K.History.Direct.loop_rows
#print axioms VLean.K.History.Direct.head_row
#print axioms VLean.K.History.Batch.declared_header
#print axioms VLean.K.History.Direct.empty_fields
#print axioms VLean.K.History.Direct.direct_fields
#print axioms VLean.K.History.Direct.Decoded.fields
