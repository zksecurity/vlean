import Proof.K.Nested.Formation.Sources
import Proof.Families.MutualPropExample

/-! The hypotheses of `sources_selected` hold together at an admitted mutual
block. The list holds both formers, and a unit type request at a typed slot
satisfies the condition on requests. No slot of an empty history satisfies it. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Sources
open Swirl Expressions Core Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Core.Families.Example.MutualProp (block memberA admitted)

theorem selected_satisfiable (d : Decoders) (traces : List (Option Trace)) :
    ∃ (before : Context) (ds : List Declaration) (src : Sources before (sourceGroups ds))
      (d' : Decoders) (events : List Event),
      Admits ds before ∧ Covers src ∧ RequestsTyped events d' before 0 0 ∧
      SourcesSelected events d' traces 0 0 src ∧
      ((240, [0, 0, 0, 0, 0, 0]), (1 : F)) ∈ events ∧
      ∃ g ∈ sourceGroups ds, g.members.length = 2 ∧ ∀ m ∈ g.members, SourceEntry.former g m ∈ src.entries := by
  obtain ⟨src, cover⟩ := sources_of_admits admitted
  let d' : Decoders := { d with slot := fun _ => memberA.former.index }
  have typed : RequestsTyped [((240, [0, 0, 0, 0, 0, 0]), (1 : F))] d'
      (published Core.Families.Example.MutualProp.historyRoles Core.Admission.empty block) 0 0 := by
    intro i u ty _
    exact ⟨_, _, 0, .inr ⟨⟨memberA.former, .former 0, 0⟩, List.mem_cons_self .., rfl, rfl, rfl⟩⟩
  exact ⟨_, _, src, d', _, admitted, cover, typed, selected_of_covers cover typed,
    List.mem_singleton_self _, SourceGroup.ofBlock block, List.mem_singleton_self _, rfl,
    fun m member => cover.former admitted (List.mem_singleton_self _) member⟩

/-- The condition on requests cannot be dropped: no source list of the empty
history answers a type request. -/
theorem selection_needs_types (d : Decoders)
    (src : Sources Core.Admission.empty (sourceGroups [])) :
    ¬View.SourceSelection [((240, [0, 0, 0, 0, 0, 0]), (1 : F))] d 0 0 src := by
  intro selection
  obtain ⟨e, mem, _⟩ := selection.covered (List.mem_singleton_self _)
  obtain ⟨_, no⟩ := valid_typed (src.valid e mem)
  exact no

end VLean.K.Nested.Formation.Sources
