import Proof.EndToEnd.Readback.Match.Block.Coordinates

/-! The kind of the record of each member of an inspected block.

The parser filters the submitted records by kind before it numbers them. So
the role of a member determines the constructor of its record. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche (ConstantInfo)
open BlockMembers
open private rawRecursor from Proof.EndToEnd.Encoder.Declaration

variable {records : List ConstantInfo} {params : Nat} {b : BlockShape} {m : Member}

theorem inspectBlock_former_kind (run : inspectBlock records params = some b)
    (mem : m ∈ b.formers) : ∃ cv caps, m.record = .indInfo cv caps := by
  obtain ⟨_, _, _, formers, _⟩ := inspect_eq run
  have among := List.mem_map_of_mem (f := Member.record) mem
  rw [formers, map_former_record] at among
  have kind := (List.mem_filter.mp among).2
  cases eq : m.record <;> simp [eq] at kind ⊢

theorem inspectBlock_constructor_kind (run : inspectBlock records params = some b)
    {cs : List Member} (group : cs ∈ b.constructors) (mem : m ∈ cs) :
    ∃ cv numParams numFields parent, m.record = .ctorInfo cv numParams numFields parent := by
  obtain ⟨_, _, _, _, constructors, _⟩ := inspect_eq run
  rw [constructors] at group
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp group
  have among := List.mem_map_of_mem (f := Member.record) mem
  rw [map_ctor_record] at among
  have kind := (List.mem_filter.mp (List.mem_filter.mp among).1).2
  cases eq : m.record <;> simp [eq] at kind ⊢

theorem inspectBlock_recursor_kind (run : inspectBlock records params = some b)
    (mem : m ∈ b.recursors) :
    ∃ cv major pre k rules, m.record = .recInfo cv major pre k rules := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, originals, extra, recursors⟩ := inspect_eq run
  rw [recursors] at mem
  have among : m.record ∈ recRecords records := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, step⟩ := mem_of_mapM originals mem
      exact (rawRecursor_spec step).1
    · obtain ⟨_, _, step⟩ := mem_of_mapM extra mem
      exact (rawRecursor_spec step).1
  have kind := (List.mem_filter.mp among).2
  cases eq : m.record <;> simp [eq] at kind ⊢

end VLean.EndToEnd.Encoder

#print axioms VLean.EndToEnd.Encoder.inspectBlock_former_kind
#print axioms VLean.EndToEnd.Encoder.inspectBlock_constructor_kind
#print axioms VLean.EndToEnd.Encoder.inspectBlock_recursor_kind
