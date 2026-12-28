import Proof.EndToEnd.Readback.Match.Data

/-! The block of the history that owns the address of a block member.

A member address opens with tag 54. A point address never has this tag, and a
quotient address has tag 56. So a typed slot of a member address belongs to a
family or to a nested block. The retained placements give the batch that
published this block. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Swirl J0 Core.Admission TermAdmission
open Core.Families (Constant Context)
open Core.Families.Nested (PublicBlock)
open K.Expressions (blocks_of_absorb)
open K.History (Assignment Admitted Batch Retains)
open K.History.Reuse (Placed Presents UnderRoot)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {kept : List Declaration} {Γ : Context} {bound z : J0.Digest}

/-- A typed slot whose address opens as a block member holds a constant of a
declared family or nested block. -/
theorem presents_of_opening (good : ¬Bad log) (ok : Admitted ids log kept Γ)
    (under : UnderRoot log bound z) (typed : HasType Γ (ids.slot z)) :
    ∃ (p : PublicBlock) (d : Declaration), d ∈ kept ∧ Presents p d ∧
      ∃ c ∈ p.constants, ids.slot z = c.index := by
  obtain ⟨_, _, _, opened⟩ := under
  obtain ⟨_, listed⟩ := (typeInHistory ok.reaches _).mp typed
  obtain ⟨d, mem, owns⟩ := List.mem_flatMap.mp listed
  have recorded := ok.recorded.bound mem
  cases d with
  | point p =>
    obtain ⟨address, binding⟩ := recorded
    obtain rfl := ids.distinct ((Prod.mk.inj (List.mem_singleton.mp owns)).1.trans binding.index)
    exact (binding.point_only good ⟨_, _, List.mem_cons_self, opened⟩).elim
  | quotient q =>
    obtain ⟨address, at_, _, _, path⟩ := show K.Point.PackageMember log
      (K.Judgment.references log ids.slot) q.index 56 _ from recorded
    obtain rfl := ids.distinct ((Prod.mk.inj (List.mem_singleton.mp owns)).1.trans at_)
    have head := (List.cons.inj ((blocks_of_absorb good path).symm.trans
      (blocks_of_absorb good opened))).1
    exact absurd (List.cons.inj head).1 (by decide)
  | family B =>
    obtain ⟨e, inside, eq⟩ := List.mem_map.mp owns
    exact ⟨⟨B, []⟩, _, mem, .ordinary rfl, e.constant,
      List.mem_append_left _ (List.mem_map_of_mem inside), (Prod.mk.inj eq).1.symm⟩
  | nested p =>
    obtain ⟨c, inside, eq⟩ := List.mem_map.mp owns
    exact ⟨p, _, mem, .nested, c, inside, (Prod.mk.inj eq).1.symm⟩

/-- The same block with the batch that published it. The constant has the given
address. -/
theorem placed_of_opening (good : ¬Bad log) (retain : Retains key params ids log)
    (ok : Admitted ids log kept Γ) (under : UnderRoot log bound z)
    (typed : HasType Γ (ids.slot z)) :
    ∃ (p : PublicBlock) (d : Declaration) (b : Batch key params log), d ∈ kept ∧ Presents p d ∧
      Placed b ids p ∧ ∃ c ∈ p.constants, ids.address c.index = z := by
  obtain ⟨p, d, mem, here, c, inside, same⟩ := presents_of_opening good ok under typed
  obtain ⟨b, placed⟩ := placed_of_presents ok retain here mem
  exact ⟨p, d, b, mem, here, placed, c, inside,
    ids.distinct ((placed.slots.addressed c inside).trans same.symm)⟩

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.presents_of_opening
#print axioms VLean.EndToEnd.Match.placed_of_opening
