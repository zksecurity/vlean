import Proof.EndToEnd.Selection.Nested.Sources
import Proof.EndToEnd.Selection.Support
import Proof.CoreSoundness.LocalTerms
import Proof.K.History.Public

/-! The auxiliary recursors of a nested block over the selected context. The
major premise of an auxiliary recursor is an application of an outside former,
and the selection pays for the terms of the block. So the declaration of that
former is retained, together with its constructors and its source group. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Core Core.Admission TermAdmission
open Core.Families (Context Roles)
open Core.Families.Nested (SourceGroup SourceMember PublicBlock)
open Core.Families.Nested.PublicCheck (RelaxedWitness RelaxedCertificate)
open CoreSoundness.Locality (Kept spineKept)
open K.History.Projection (Owns typed_iff)

variable {ds prior kept : List Declaration} {Γ Ξ Δ after : Context} {roles : Roles}
  {ann : Nat → Option Nat} {p : PublicBlock}
  {src : Core.Families.Nested.PublicCheck.Sources Γ (sourceGroups prior)}
  {w : RelaxedWitness}

private theorem tail_kept {P : Nat → Prop} {e t : Expr} {n : Nat} (tail : PiTail e n t)
    (h : Kept P e) : Kept P t := by
  induction tail with
  | pi_tail_nil => exact h
  | pi_tail_step _ _ _ _ _ ih => exact ih h.2

/-- One declaration owns a family of a source group and its constructors. -/
private theorem member_owner {g : SourceGroup} {m : SourceMember} (mem : g ∈ sourceGroups prior)
    (member : m ∈ g.members) :
    ∃ d ∈ prior, Owns d m.former.index ∧ ∀ k ∈ m.ctors, Owns d k.index := by
  obtain ⟨d, earlier, eq⟩ := List.mem_filterMap.mp mem
  refine ⟨d, earlier, ?_⟩
  cases d with
  | point | quotient => cases eq
  | family b =>
    cases eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨e, he, same⟩ := K.History.Closure.formerEntry hx
    refine ⟨K.History.Projection.owns_family.mpr ⟨e, he, congrArg (·.index) same⟩, fun k hk => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    obtain ⟨e, he, same⟩ := K.History.Closure.ctorEntry hx hc
    exact K.History.Projection.owns_family.mpr ⟨e, he, congrArg (·.index) same⟩
  | nested q =>
    cases eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    obtain ⟨e, he, same⟩ := K.History.Closure.formerEntry hx
    refine ⟨K.History.Projection.owns_nested.mpr
      ⟨_, List.mem_append_left _ (List.mem_map_of_mem he), congrArg (·.index) same⟩, fun k hk => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    obtain ⟨e, he, same⟩ := K.History.Closure.ctorEntry hx hc
    exact K.History.Projection.owns_nested.mpr
      ⟨_, List.mem_append_left _ (List.mem_map_of_mem he), congrArg (·.index) same⟩

/-- **The auxiliary recursors of the block eliminate families of the selected
history.** This is the field `auxRules` of the certificate. -/
theorem transfer_auxRules (old : Admits prior Γ) (full : Admits ds Ξ) (selected : Selection ds kept Δ)
    (inc : List.IsSuffix prior ds)
    (cert : RelaxedCertificate roles ann (sourceGroups prior) Γ p src w after)
    (terms : BlockTerms (HasType Δ) p) :
    ∀ a ∈ p.auxiliary, ∃ g ∈ sourceGroups kept, ∃ m ∈ g.members, ∃ dom body us args,
      PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
      Spine dom (.const m.former.index us) args ∧
      m.former.index ∉ p.original.members.map (·.former.index) ∧
      a.rules.map (·.ctor) = m.ctors.map (·.index) ∧
      ∀ (j : Nat) row k, a.rules[j]? = some row → m.ctors[j]? = some k →
        ∃ q, Δ.2.ctorData k.index g.numParams row.numFields q := by
  intro a ha
  obtain ⟨g, group, m, member, dom, body, us, args, tail, spine, outside, ctors, data⟩ :=
    cert.auxRules a ha
  obtain ⟨d, earlier, former, owned⟩ := member_owner group member
  have within : Scope (HasType Δ) p m.former.index :=
    (spineKept spine (tail_kept tail
      (terms.types _ (List.mem_append_right _ (List.mem_map_of_mem ha)))).1).1
  -- A constant of the block is fresh in the prefix, which types the former.
  have typed : HasType Δ m.former.index := by
    refine within.resolve_right ?_
    rintro ⟨c, hc, same⟩
    obtain ⟨n, t, q, type⟩ := (typed_iff old _).mpr ⟨d, earlier, former⟩
    exact (cert.fresh.2 c hc).2 n t q (same ▸ type)
  obtain ⟨d', retained, replay⟩ := selected.projection.retained full selected.admitted typed
    (inc.subset earlier) former
  have S := FamilyTransfer.shared old full (fun _ mem => inc.subset mem)
    selected.projection selected.admitted
  refine ⟨g, group_selected full selected inc group member typed, m, member, dom, body, us, args,
    tail, spine, outside, ctors, fun j row k hr hk => ?_⟩
  obtain ⟨q, fact⟩ := data j row k hr hk
  have ctor := owned k (List.mem_of_getElem? hk)
  exact ⟨q, S.agree.ctorData _ _ _ _ ⟨(typed_iff old _).mpr ⟨d, earlier, ctor⟩,
    (typed_iff selected.admitted _).mpr ⟨d', retained, (replay.owns _).mp ctor⟩⟩ fact⟩

/-- The field `fresh` of the certificate over the selected context. A selected
history has no private slot. -/
theorem transfer_fresh (selected : Selection ds kept Δ)
    (cert : RelaxedCertificate roles ann (sourceGroups prior) Γ p src w after)
    (fresh : ∀ c ∈ p.constants, Fresh Δ c.index) :
    (p.constants.map (·.index)).Nodup ∧ ∀ c ∈ p.constants,
      Δ.1.slotPrivate c.index = false ∧ ∀ u t q, ¬Δ.1.constType c.index u t q :=
  ⟨cert.fresh.1, fun c hc =>
    ⟨(K.History.public_history selected.admitted).1 _, fun u t q => fresh c hc u t q⟩⟩

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.transfer_auxRules
#print axioms VLean.EndToEnd.Selection.transfer_fresh
