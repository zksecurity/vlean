import Proof.Families.NestedPublicContextFold

/-! The universe count observed by projection and recursor rules equals the
arity in every published type, including generated auxiliary recursors. -/

set_option autoImplicit false
namespace VLean.K.History
open Core Core.Admission Core.Families Core.Families.Nested
open FamilySoundness.NestedPublicContextFold

def ArityAgrees (Γ : Context) : Prop :=
  ∀ {i u t rank}, Γ.1.constType i u t rank → Γ.2.universeCount i = u

private theorem publish_arity {Γ : Context} (ok : ArityAgrees Γ) {i : Nat}
    (fresh : Fresh Γ i) (n type value kind primitive eager elim pin quot) :
    ArityAgrees (publish Γ i n type value kind primitive eager elim pin quot) := by
  intro j u t rank typed
  rcases typed with old | ⟨rfl, rfl, rfl⟩
  · have ne : j ≠ i := by rintro rfl; exact fresh _ _ _ old
    simpa only [publish, ite_eq_right ne] using ok old
  · simp [publish]

private theorem family_arity {Γ : Context} (ok : ArityAgrees Γ) {b : Block}
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (unique : (b.entries.map (·.constant.index)).Nodup) (roles : Roles) :
    ArityAgrees (published roles Γ b) := by
  intro i u t rank typed
  rcases typed with old | ⟨e, mem, rfl, rfl, rfl⟩
  · have miss : b.entries.find? (fun e => e.constant.index == i) = none := by
      apply List.find?_eq_none.mpr
      intro e mem hit
      exact fresh e mem _ _ _ ((beq_iff_eq.mp hit).symm ▸ old)
    simpa only [published, withTypes, miss, Option.map_none, Option.getD_none] using ok old
  · have hit := find_of_nodup (fun e : Core.Families.Entry => e.constant.index) unique mem
    simp only [published, withTypes, hit, Option.map_some, Option.getD_some]

private theorem aux_arity {Γ : Context} (ok : ArityAgrees Γ) (p : PublicBlock)
    (fresh : ∀ a ∈ p.auxiliary, Fresh Γ a.constant.index)
    (unique : (p.auxiliary.map (·.constant.index)).Nodup) :
    ArityAgrees (p.auxTypes Γ true) := by
  intro i u t rank typed
  rcases typed with old | ⟨-, a, mem, rfl, rfl, rfl⟩
  · have miss : p.auxiliary.find? (fun e => e.constant.index == i) = none := by
      apply List.find?_eq_none.mpr
      intro e mem hit
      exact fresh e mem _ _ _ ((beq_iff_eq.mp hit).symm ▸ old)
    simpa only [PublicBlock.auxTypes, miss, Option.map_none, Option.getD_none] using ok old
  · have hit := find_of_nodup (fun e : RecursorRecord => e.constant.index) unique mem
    simp only [PublicBlock.auxTypes, hit, Option.map_some, Option.getD_some]

theorem arity_of_admits {ds : List Declaration} {Γ : Context} (history : Admits ds Γ) :
    ArityAgrees Γ := by
  induction history with
  | empty => intro i u t rank h; contradiction
  | point _ _ step ih =>
    cases step with
    | admit fresh => exact publish_arity ih fresh _ _ _ _ _ _ _ _ _
  | @quotient _ _ _ d _ _ step ih =>
    cases step with
    | admit fresh =>
      cases h : d.part <;> simp only [publishQuotient, h] <;>
        exact publish_arity ih fresh _ _ _ _ _ _ _ _ _
  | family _ fresh _ _ step ih =>
    obtain ⟨rfl, nd⟩ := familyStep_published step
    exact family_arity ih fresh nd _
  | @nested prior before after p src w _ _ _ step ih =>
    have pub := step.publication
    subst pub
    have nd : (p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index)).Nodup := by
      simpa only [PublicBlock.constants, List.map_append, List.map_map, Function.comp_def] using step.fresh.1
    obtain ⟨original, auxiliary, disjoint⟩ := List.nodup_append.mp nd
    have first : ∀ e ∈ p.original.entries, Fresh before e.constant.index :=
      fun e mem => (step.fresh.2 e.constant (List.mem_append_left _ (List.mem_map_of_mem mem))).2
    let roles := Reserved.roles (canonical prior)
    have second : ∀ a ∈ p.auxiliary, Fresh (published roles before p.original) a.constant.index := by
      intro a mem u t rank ty
      rcases ty with old | ⟨e, orig, eq, -⟩
      · exact (step.fresh.2 a.constant
          (List.mem_append_right _ (List.mem_map_of_mem mem))).2 u t rank old
      · exact disjoint _ (List.mem_map.mpr ⟨e, orig, eq⟩) _ (List.mem_map_of_mem mem) rfl
    have ok : ArityAgrees (p.auxTypes (published roles before p.original) true) :=
      aux_arity (family_arity ih first original roles) p second auxiliary
    intro i u t rank typed
    exact ok typed

end VLean.K.History
