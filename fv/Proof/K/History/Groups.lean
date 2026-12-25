import Proof.K.History.Groups.Table

/-! The exact condition on the requests for the source-group table to
exist. In the converse direction no property of unobserved slots is used. -/
set_option autoImplicit false
namespace VLean.K.History.Groups
open Swirl J0 Core.Admission Core.Families Core.Families.Nested
open K.Nested.Formation.SourceGroup

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {b : Batch key params log} {k root x : Digest}
  {u np count i id : F}

private theorem from_table (read : Observed b k root x u np count i id) (good : ¬Bad log)
    {g : SourceGroup} {s y : Digest} (known : Rooted log ids.slot g s y)
    (answer : Answers b ids g u np count i id) : root = s ∧ x = y := by
  obtain ⟨_,_,_,m,pos,eq⟩ := answer
  obtain ⟨_, a, _, who, address⟩ := known.members pos
  have same : a = Address.read b.w.traces id := ids.distinct (address.symm.trans eq)
  subst a
  exact ⟨(read.address.eq good who).1, (read.address.eq good who).2.1⟩

theorem consistent_of_groups (good : ¬Bad log) (ev : Evidence ids log ds)
    {roots : Digest → SourceGroup} (table : b.GroupsAt ids ds Γ roots) :
    Consistent b ids Γ := by
  intro k s y u np n i id t z u' np' n' j id' left right same
  have l := table.blocks left.width left.request
  have r := table.blocks right.width right.request
  rcases same with rfl|typed
  · obtain ⟨_,_,_,_,hi,li⟩ := l
    obtain ⟨_,_,_,_,hj,rj⟩ := r
    cases Option.some.inj (hi.symm.trans hj)
    have addr : Address.read b.w.traces id = Address.read b.w.traces id' :=
      ids.distinct (li.symm.trans rj)
    have who := right.address
    rw [← addr] at who
    exact ⟨(left.address.eq good who).1, (left.address.eq good who).2.1⟩
  · obtain ⟨_,_,known⟩ := ev.rooted (table.prior left.width left.request typed)
    obtain ⟨rfl,rfl⟩ := from_table left good known l
    obtain ⟨rfl,rfl⟩ := from_table right good known r
    exact ⟨rfl,rfl⟩

theorem groups_iff (layout : Layout key) (setup : Setup params log)
    (view : Nested.View.checkInventory key = true) (prefixes : checkInventory key = true)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (old : Admitted ids log ds Γ) (ev : Evidence ids log ds) :
    (∃ roots, b.GroupsAt ids ds Γ roots) ↔ Consistent b ids Γ :=
  ⟨fun ⟨_, table⟩ => consistent_of_groups setup.good ev table,
    groups_of_consistent layout setup view prefixes interfaces arities old ev⟩

end VLean.K.History.Groups
