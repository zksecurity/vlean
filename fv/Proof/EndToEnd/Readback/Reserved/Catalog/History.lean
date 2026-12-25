import Proof.EndToEnd.Readback.Reserved.Catalog.Scope

/-! Propagate the checks on the reserved dependencies along any history
with the recorded bindings and local slots. No condition on unrelated
declarations is required. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K K.History Core.Admission Core.Families TermAdmission
open Core.Families.Nested (PublicBlock)
open K.History.Batch (TypedPoint)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

structure Policy (key : OracleCircuit) (params : Array F) (log : J0.Log) (ids : Assignment) : Prop where
  point : ∀ {ds Γ q d}, Admitted ids log ds Γ → Covered ds →
    K.Point.Binding log (Judgment.references log ids.slot) d q → ids.name q.index = q.name →
    TypedPoint Γ q → q.name ∈ scope → q.name ∉ Reserved.protectedNames →
    Reserved.pointMatches (canonical ds) q = true
  family : ∀ {ds Γ B roles ann after} {b : K.History.Batch key params log},
    Admitted ids log ds Γ → Covered ds → FamilyStep roles ann Γ B after →
    Reuse.Placed b ids ⟨B, []⟩ → (∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name) →
    ∀ e ∈ B.entries, e.constant.name ∈ scope → e.constant.name ∉ Reserved.protectedNames →
      Reserved.blockMatches (canonical ds) B = true
  nested : ∀ {b : K.History.Batch key params log} {p : PublicBlock},
    Reuse.Placed b ids p → p.auxiliary ≠ [] → ∀ x ∈ p.constants,
    ids.name x.index = x.name → x.name ∉ Reserved.protectedNames → x.name ∉ scope

theorem earlier {d : Declaration} {after : Context} (retain : Retains key params ids log)
    (ok : Admitted ids log (d :: ds) after) (prev : Admits ds Γ) : Admitted ids log ds Γ := by
  obtain ⟨ev, fields, rules, placed⟩ := (retain _ _).mp ok.invariant
  refine ⟨prev, ⟨fun mem => ok.recorded.named (List.mem_append_right _ mem),
    fun mem => ok.recorded.bound (.tail _ mem)⟩, (retain _ _).mpr ?_⟩
  exact ⟨⟨fun mem => ev.ordinary (.tail _ mem), fun mem => ev.nested (.tail _ mem)⟩,
    ⟨fun mem => fields.ordinary (.tail _ mem), fun mem => fields.nested (.tail _ mem)⟩,
    fun x mem => rules x (.tail _ mem), fun x mem => placed x (.tail _ mem)⟩

private theorem current {d : Declaration} {i : Nat} {n : ConLeche.Name}
    (mem : (i,n) ∈ d.constants) (nd : (d.constants.map Prod.fst).Nodup)
    (match_ : (match d with
      | .point p => Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) p
      | .quotient _ => true
      | .family b => Reserved.blockMatches (canonical ds) b
      | .nested _ => false) = true) :
    canonical (d :: ds) i = some n := by
  cases d <;> simp only [canonical,lookupOfMem nd mem,match_,ite_true]

theorem Policy.covered (policy : Policy key params log ids) (retain : Retains key params ids log)
    (ok : Admitted ids log ds Γ) : Covered ds := by
  suffices ∀ {ds Γ}, Admits ds Γ → Admitted ids log ds Γ → Covered ds from
    fun _ _ mem inn => this ok.reaches ok mem inn
  intro ds Γ history
  induction history with
  | empty => intro _ _ _ mem; contradiction
  | @point prior before after p prev _ step ih =>
    intro final i name hit inside
    have old := earlier retain final prev
    rcases List.mem_append.mp hit with now|past
    · apply current now (by simp [Declaration.constants])
      have eq : name = p.name := congrArg Prod.snd (List.mem_singleton.mp now)
      have named : ids.name p.index = p.name := final.recorded.named
        (List.mem_append_left _ (List.mem_singleton.mpr rfl))
      obtain ⟨d, bound⟩ := final.recorded.bound (List.mem_cons_self (a := Declaration.point p))
      by_cases prot : p.name ∈ Reserved.protectedNames
      · cases step with
        | admit _ auth => exact auth prot
      · cases step with
        | admit fresh auth cl u form body prop =>
          have typed := TypedPoint.of_step (auth := fun q => q.name ∈ Reserved.protectedNames →
            Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) q = true)
            (PointStep.admit fresh auth cl u form body prop)
          have matched := policy.point old (ih old) bound named typed (eq ▸ inside) prot
          exact Bool.or_eq_true_iff.mpr (.inl matched)
    · exact canonicalSuffix final.reaches (List.suffix_cons _ _) (ih old past inside)
  | @quotient prior before after q prev _ step ih =>
    intro final i name hit inside
    rcases List.mem_append.mp hit with now|past
    · exact current now (by simp [Declaration.constants]) rfl
    · exact canonicalSuffix final.reaches (List.suffix_cons _ _)
        (ih (earlier retain final prev) past inside)
  | @family prior before after B prev fresh _ auth step ih =>
    intro final i name hit inside
    have old := earlier retain final prev
    rcases List.mem_append.mp hit with now|past
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp now
      have keyEq : name = e.constant.name := (congrArg Prod.snd eq).symm
      have match_ : Reserved.blockMatches (canonical prior) B = true := by
        by_cases prot : e.constant.name ∈ Reserved.protectedNames
        · exact auth e he prot
        obtain ⟨b, placed⟩ := final.placements retain (.family B) List.mem_cons_self
        have labels : ∀ e ∈ B.entries, ids.name e.constant.index = e.constant.name :=
          fun e he => final.recorded.named (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        exact policy.family old (ih old) step placed labels e he (keyEq ▸ inside) prot
      apply current now _ match_
      simp only [Declaration.constants, List.map_map, Function.comp_def]
      cases step <;> assumption
    · exact canonicalSuffix final.reaches (List.suffix_cons _ _) (ih old past inside)
  | @nested prior before after p src w prev _ unprot step ih =>
    intro final i name hit inside
    rcases List.mem_append.mp hit with now|past
    · obtain ⟨b, placed⟩ := final.placements retain (.nested p) List.mem_cons_self
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp now
      have label : ids.name x.index = x.name :=
        final.recorded.named (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
      have keyEq : name = x.name := (congrArg Prod.snd eq).symm
      exact (policy.nested placed step.nested x hx label (unprot x hx) (keyEq ▸ inside)).elim
    · exact canonicalSuffix final.reaches (List.suffix_cons _ _)
        (ih (earlier retain final prev) past inside)

end VLean.EndToEnd.ReservedNames.Catalog
