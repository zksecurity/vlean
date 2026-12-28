import Proof.EndToEnd.Selection
import Proof.EndToEnd.Selection.FamilyTransfer.Stages

/-! The finite source table of a nested block, restricted to the slots typed
in the selected context. An entry reads public facts at its own slot, and at
the family of a constructor. The selection keeps or omits a family together
with its constructors, so the restricted table is still complete. A source
group is retained when one of its families is. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Core Core.Admission TermAdmission
open Core.Families (Context)
open Core.Families.Nested (SourceGroup SourceMember)
open Core.Families.Nested.PublicCheck (Sources SourceEntry)
open K.History.Projection (Owns)

variable {ds prior kept : List Declaration} {Γ Ξ Δ : Context}

/-- The declaration of a source group owns each of its families. -/
theorem group_owner {g : SourceGroup} (mem : g ∈ sourceGroups prior) :
    ∃ d ∈ prior, (∀ {later}, d ∈ later → g ∈ sourceGroups later) ∧
      ∀ m ∈ g.members, Owns d m.former.index := by
  obtain ⟨d, member, eq⟩ := List.mem_filterMap.mp mem
  refine ⟨d, member, fun h => List.mem_filterMap.mpr ⟨d, h, eq⟩, fun m hm => ?_⟩
  cases d with
  | point | quotient => cases eq
  | family b =>
    cases eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨e, he, same⟩ := K.History.Closure.formerEntry hx
    exact K.History.Projection.owns_family.mpr ⟨e, he, congrArg (·.index) same⟩
  | nested p =>
    cases eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨e, he, same⟩ := K.History.Closure.formerEntry hx
    exact K.History.Projection.owns_nested.mpr
      ⟨_, List.mem_append_left _ (List.mem_map_of_mem he), congrArg (·.index) same⟩

/-- A group of the prefix with a selected family is a group of the selection. -/
theorem group_selected (full : Admits ds Ξ) (selected : Selection ds kept Δ)
    (inc : List.IsSuffix prior ds) {g : SourceGroup} {m : SourceMember}
    (mem : g ∈ sourceGroups prior) (member : m ∈ g.members) (typed : HasType Δ m.former.index) :
    g ∈ sourceGroups kept := by
  obtain ⟨d, earlier, group, owns⟩ := group_owner mem
  obtain ⟨d', retained, replay⟩ := selected.projection.retained full selected.admitted typed
    (inc.subset earlier) (owns m member)
  cases replay with
  | same => exact group retained
  | proof =>
    obtain ⟨_, only, eq⟩ := List.mem_filterMap.mp (group (List.mem_singleton_self _))
    obtain rfl := List.mem_singleton.mp only
    cases eq

/-- An entry of the table at a selected slot is valid in the selected context. -/
theorem source_valid (old : Admits prior Γ) (full : Admits ds Ξ) (selected : Selection ds kept Δ)
    (inc : List.IsSuffix prior ds) {e : SourceEntry} (valid : e.valid Γ (sourceGroups prior))
    (typed : HasType Δ e.index) : e.valid Δ (sourceGroups kept) := by
  have S := FamilyTransfer.shared old full (fun _ mem => inc.subset mem)
    selected.projection selected.admitted
  obtain ⟨⟨q, type⟩, closed, rest⟩ := valid
  have both : HasType Γ e.index ∧ HasType Δ e.index := ⟨⟨_, _, _, type⟩, typed⟩
  refine ⟨⟨q, S.agree.constType _ _ _ _ both type⟩, closed, ?_⟩
  cases e with
  | typeOnly => trivial
  | former g m =>
    obtain ⟨group, member, data⟩ := rest
    exact ⟨group_selected full selected inc group member typed, member,
      S.agree.indData _ _ _ _ _ both data⟩
  | ctor g m c j nf =>
    obtain ⟨group, member, get, parent, r, data⟩ := rest
    have family := (S.parents _ _ _ parent).mp typed
    exact ⟨group_selected full selected inc group member family, member, get,
      S.agree.ctorOf _ _ _ both ⟨(S.ctorOf _ _ _ parent).2, family⟩ parent,
      r, S.agree.ctorData _ _ _ _ both data⟩
  | «alias» i target u =>
    obtain ⟨kind, op, elim, r, type, value⟩ := rest
    exact ⟨(S.agree.kind _ both).trans kind, (S.agree.natOpClass _ both).trans op,
      (S.agree.eliminator _ both).trans elim, r, S.agree.constType _ _ _ _ both type,
      S.agree.constValue _ _ _ both value⟩
  | definition i arity type body =>
    obtain ⟨syn, kind, op, elim, r, type, value⟩ := rest
    exact ⟨syn, (S.agree.kind _ both).trans kind, (S.agree.natOpClass _ both).trans op,
      (S.agree.eliminator _ both).trans elim, r, S.agree.constType _ _ _ _ both type,
      S.agree.constValue _ _ _ both value⟩

open Classical in
/-- **The entries of a source table at selected slots form a source table of
the selected history.** -/
theorem transfer_sources (old : Admits prior Γ) (full : Admits ds Ξ)
    (selected : Selection ds kept Δ) (inc : List.IsSuffix prior ds)
    (src : Core.Families.Nested.PublicCheck.Sources Γ (sourceGroups prior)) :
    ∃ dst : Core.Families.Nested.PublicCheck.Sources Δ (sourceGroups kept),
      dst.entries = src.entries.filter (fun e => decide (HasType Δ e.index)) := by
  refine ⟨⟨_, src.distinct.sublist (List.filter_sublist.map _), ?_, ?_⟩, rfl⟩
  · intro e he
    obtain ⟨mem, typed⟩ := List.mem_filter.mp he
    exact source_valid old full selected inc (src.valid e mem) (of_decide_eq_true typed)
  · intro e he g m eq j c get
    obtain ⟨mem, typed⟩ := List.mem_filter.mp he
    obtain ⟨nf, ctor⟩ := src.complete e mem g m eq j c get
    obtain ⟨_, _, _, _, _, parent, _⟩ := src.valid _ ctor
    subst eq
    have S := FamilyTransfer.shared old full (fun _ mem => inc.subset mem)
      selected.projection selected.admitted
    exact ⟨nf, List.mem_filter.mpr
      ⟨ctor, decide_eq_true ((S.parents _ _ _ parent).mpr (of_decide_eq_true typed))⟩⟩

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.transfer_sources
