import Proof.K.History.Installation

/-! Every package of the grouped rows lies in one recorded block.

The four families of grouped rows decode their blocks in different ways. The
type of an exported member needs only that some block of the batch has the
shape and the slots of a package, and that this block declares the export. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl J0 Expressions Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
open Reuse (Placed Presents)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (layout : Layout key) (setup : Setup params log) (checks : Batch.PackageChecks key)
  (ids : Assignment)
include layout setup checks

/-- A direct or empty block has the shape and the slots of a package. -/
theorem direct_placed (s : Direct.Decoded b ids) : Placed b ids ⟨s.block, []⟩ := by
  have e := s.evidence layout setup checks.directEvidence
  have f := s.fields layout setup checks.directEvidence checks.dataFields checks.recFields
  have t := s.rules layout setup checks.directEvidence checks.contributions
    (b.countsRules layout setup checks.recFields checks.contributions)
  obtain ⟨ls, slots⟩ := Reuse.direct_reuse layout setup checks.directEvidence s
  exact ⟨.ordinary e f ls t, slots⟩

/-- A needed package of a grouped row is declared by a block of its batch. -/
theorem package_placed (x : Batch.Package b) (air : x.route.air ∈ [212, 213, 214, 242]) {n : Nat}
    (need : x.Needed n) :
    ∃ (p : PublicBlock) (d : Declaration), Presents p d ∧ Placed b ids p ∧ x.Seen ids [d] := by
  have families : b.FamilyIds :=
    b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have counts : b.CountsRules := b.countsRules layout setup checks.recFields checks.contributions
  have single (kind : x.route.air = 213 ∨ x.route.air = 214) :
      ∃ (p : PublicBlock) (d : Declaration), Presents p d ∧ Placed b ids p ∧ x.Seen ids [d] := by
    obtain ⟨s, serves⟩ := Direct.block_of_package layout setup checks.direct families ids x kind
    exact ⟨_, _, .ordinary rfl, direct_placed b layout setup checks ids s,
      serves.seen need (List.mem_singleton_self _)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at air
  rcases air with staged | direct | ctor | nested
  · have location : Batch.LocationChecks key :=
      ⟨checks.staged.assembly.seal_, checks.staged.names⟩
    obtain ⟨_, _, row, _, declared⟩ := b.declared_of_package ids layout setup location x staged
    obtain ⟨_, sealed⟩ := b.family_block ids layout setup location row
    have e := b.staged_evidence ids layout setup checks.evidence row sealed
    have f := b.staged_fields ids layout setup checks.evidence checks.dataFields checks.recFields row sealed
    have t := b.sealed_rules ids layout checks.interfaces.sealed checks.contributions counts sealed
    obtain ⟨ls, slots⟩ := Reuse.staged_reuse layout setup checks.evidence row sealed
    exact ⟨_, _, .ordinary rfl, ⟨.ordinary e f ls t, slots⟩,
      declared sealed (List.mem_singleton_self _)⟩
  · exact single (.inl direct)
  · exact single (.inr ctor)
  · obtain ⟨_, _, _, _, row, base, _, _, _, declared⟩ := b.nested_publication ids layout setup
      checks.nested.certificate.formation checks.nested.publication x.member x.active nested x.read
    have e := b.nested_evidence ids layout setup checks.parents row base checks.interfaces
      checks.nested.arities
    have f := b.nested_fields ids layout setup checks.parents row base checks.interfaces
      checks.nested.arities checks.dataFields checks.recFields checks.nested.certificate.formation.gates
      checks.nested.certificate.formation.members.members
    have t := b.nested_rules ids layout setup checks.parents row base checks.interfaces
      checks.contributions counts
    obtain ⟨ls, slots⟩ := b.nested_reuse ids layout setup checks.parents row base checks.recursorNames
      checks.nested.members.spans
    exact ⟨_, _, .nested, ⟨.nested e f ls t, slots⟩, declared (List.mem_singleton_self _)⟩

end VLean.K.History.Stage
