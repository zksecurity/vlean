import Proof.K.History.Reuse.Source.Records

/-! The block of a local source row of AIR 212, 213, 214 or 242. The batch
declares one block that contains the slot of the row, at exactly the rank that
the row sends. The block need not be in the history, and nothing is assumed
about its judgments. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission
open Core.Families.Nested (PublicBlock)

variable {key : OracleCircuit} {params : Array F} {log : Log}

/-- A declared block that contains a slot has the rank of each record of this
slot: the records of one slot agree, and the slots of a batch are distinct. -/
theorem Reuse.DeclaredBlock.rank_unique {b : Batch key params log} {ids : Assignment}
    (layout : Layout key) (setup : Setup params log) (checks : Batch.PackageChecks key)
    {n : F} {p : PublicBlock} (declared : Reuse.DeclaredBlock b ids n p)
    {i kind u ty v hv ax rank : F} {tail : List F}
    (read : ((7, i :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ b.events)
    (inside : ∃ c ∈ p.constants, c.index = (b.localReader ids).slot i) : n = rank := by
  obtain ⟨c, mem, index⟩ := inside
  obtain ⟨_, _, _, _, _, _, _, _, sent, slot⟩ := declared.rank layout setup checks c mem
  have injective := b.local_injective ids layout setup checks.nested.identity
    (b.familyIds layout setup checks.nested.identity.names checks.interfaces)
  obtain rfl := injective (slot.trans index)
  have same := Slot.PointNames.slot_agrees b.evaluated sent read
  simp only [List.cons.injEq] at same
  exact same.2.2.2.2.2.2.1

namespace Batch

/-- **The block of a source row.** -/
theorem block_of_source (b : Batch key params log) (ids : Assignment) (layout : Layout key)
    (setup : Setup params log) (checks : Batch.PackageChecks key)
    {i kind u ty v hv ax rank : F} {tail : List F} {route : ExportCore.Route} {a : Air} {r : Frame}
    {out : List Event}
    (read : ((7, i :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ b.events)
    (src : Slot.SourceRow key params b.events 26 i [rank] route a r out)
    (air : route.air ∈ [212, 213, 214, 242]) :
    ∃ p : PublicBlock, (∃ c ∈ p.constants, c.index = (b.localReader ids).slot i) ∧
      Reuse.DeclaredBlock b ids rank p := by
  suffices found : ∃ (n : F) (p : PublicBlock),
      (∃ c ∈ p.constants, c.index = (b.localReader ids).slot i) ∧ Reuse.DeclaredBlock b ids n p by
    obtain ⟨n, p, inside, declared⟩ := found
    obtain rfl := declared.rank_unique layout setup checks read inside
    exact ⟨p, inside, declared⟩
  obtain ⟨_, replay⟩ := setup.replay
  have index : (b.localReader ids).slot i = ids.slot (route.entry params r).address :=
    congrArg ids.slot (src.address b.evaluated replay)
  rw [index]
  have here : ((7, cell r.cur route.occurrence :: kind :: u :: ty :: (v :: hv :: ax :: rank :: tail)),
      (1 : F)) ∈ b.events := by rw [src.slot]; exact read
  let x : Package b := ⟨route, a, r, out, kind, u, ty, _, src.member, src.active,
    List.mem_cons_of_mem _ air, here⟩
  have need : x.Needed rank.val := .source rfl (by
    change Slot.SourceRow key params b.events 26 (cell r.cur route.occurrence) [rank] route a r out
    rw [src.slot]; exact src)
  have ordinary {B : Core.Families.Block} (entry : ∃ e ∈ B.entries, e.constant.index = ids.slot x.address) :
      ∃ c ∈ (⟨B, []⟩ : PublicBlock).constants, c.index = ids.slot (route.entry params r).address := by
    obtain ⟨e, mem, same⟩ := entry
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem mem), same⟩
  have direct : route.air = 213 ∨ route.air = 214 → ∃ (n : F) (p : PublicBlock),
      (∃ c ∈ p.constants, c.index = ids.slot (route.entry params r).address) ∧
        Reuse.DeclaredBlock b ids n p := by
    intro air
    obtain ⟨s, serves⟩ := Direct.block_of_package layout setup checks.direct
      (b.familyIds layout setup checks.nested.identity.names checks.interfaces) ids x air
    exact ⟨_, _, ordinary (entry_of_family (serves.seen need (List.mem_singleton_self _))), .direct s⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at air
  rcases air with air | air | air | air
  · have located : LocationChecks key := ⟨checks.staged.assembly.seal_, checks.staged.names⟩
    obtain ⟨_, _, row, _, declared⟩ := b.declared_of_package ids layout setup located x air
    obtain ⟨_, sealed⟩ := b.family_block ids layout setup located row
    exact ⟨_, _, ordinary (entry_of_family (declared sealed (List.mem_singleton_self _))),
      .staged row sealed⟩
  · exact direct (.inl air)
  · exact direct (.inr air)
  · obtain ⟨_, _, _, _, row, base, _, _, _, declared⟩ :=
      b.nested_publication ids layout setup checks.nested.certificate.formation checks.nested.publication
        x.member x.active air x.read
    refine ⟨_, _, ?_, .nested row base⟩
    rcases entry_of_nested (declared (List.mem_singleton_self _)) with ⟨e, mem, same⟩ | ⟨e, mem, same⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem mem), same⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem mem), same⟩

end Batch
end VLean.K.History

#print axioms VLean.K.History.Reuse.DeclaredBlock.rank_unique
#print axioms VLean.K.History.Batch.block_of_source
