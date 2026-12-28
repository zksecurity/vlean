import Proof.K.History.Batch
import Proof.K.Slot.Kind.Point

/-! A definition or theorem used in the equality rules must be marked
as such on the slot bus, even in a batch that does not read its type. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Families Core.Admission
open FamilySoundness.NestedPublicContextFold

private def Ordinary (env : Environment) (ds : List Declaration) : Prop :=
  ∀ i, env.isDefOrThm i = true →
    ∃ p, Declaration.point p ∈ ds ∧ p.index = i ∧
      (p.value.kind = .definition ∨ p.value.kind = .theoremSlot)

private theorem Ordinary.extend {env : Environment} {ds : List Declaration}
    (h : Ordinary env ds) (d : Declaration) : Ordinary env (d :: ds) := by
  intro i visible
  obtain ⟨p, mem, rest⟩ := h i visible
  exact ⟨p, List.mem_cons_of_mem _ mem, rest⟩

private theorem published_ordinary {Γ : Context} {ds : List Declaration} (h : Ordinary Γ.1 ds)
    (b : Block) (roles : Roles) : Ordinary (published roles Γ b).1 ds := by
  intro i visible
  simp only [Environment.isDefOrThm, published, withTypes] at visible
  cases eq : b.entries.find? (fun e => e.constant.index == i) with
  | none => rw [eq] at visible; exact h i visible
  | some e =>
    rw [eq] at visible
    simp only [Option.map_some, Option.getD_some, Core.Families.Entry.kind] at visible
    cases pos : e.position <;> simp [pos] at visible

private theorem ordinary : ∀ {ds Γ}, Admits ds Γ → Ordinary Γ.1 ds
  | _, _, .empty => by intro i; simp [Core.Admission.empty, Environment.isDefOrThm]
  | _, _, @Admits.point _ _ _ d previous _ step => by
    cases step
    intro i visible
    simp only [Environment.isDefOrThm, publishPoint, publish] at visible
    by_cases same : i = d.index
    · rw [ite_eq_left same] at visible
      refine ⟨d, List.mem_cons_self, same.symm, ?_⟩
      cases eq : d.value.kind <;> simp [eq] at visible ⊢
    · rw [ite_eq_right same] at visible
      exact (ordinary previous).extend _ i visible
  | _, _, @Admits.quotient _ _ _ d previous _ step => by
    cases step
    intro i visible
    cases h : d.part <;> by_cases same : i = d.index <;>
      simp only [Environment.isDefOrThm, publishQuotient, h, publish, same, ite_true, ite_false,
        Bool.false_eq_true] at visible <;> exact (ordinary previous).extend _ i visible
  | _, _, .family previous _ _ _ step => by
    obtain ⟨rfl, _⟩ := familyStep_published step
    exact (published_ordinary (ordinary previous) _ _).extend _
  | _, _, @Admits.nested _ _ _ p _ _ previous _ _ step => by
    have pub := step.publication
    subst pub
    intro i visible
    simp only [Environment.isDefOrThm, Nested.PublicBlock.published, Nested.PublicBlock.auxTypes] at visible
    cases eq : p.auxiliary.find? (fun e => e.constant.index == i) <;>
      simp only [eq, Option.map_some, Option.getD_some, Bool.false_eq_true] at visible
    exact (published_ordinary (ordinary previous) _ _).extend _ i visible

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

theorem Admitted.definition_or_theorem (ok : Admitted ids log ds Γ)
    (good : ¬J0.Bad log) {d : J0.Digest} (visible : Γ.1.isDefOrThm (ids.slot d) = true) :
    Slot.Kind.tag log d = 49 ∨ Slot.Kind.tag log d = 50 := by
  obtain ⟨p, mem, index, kind⟩ := ordinary ok.reaches _ visible
  obtain ⟨address, binding⟩ := ok.recorded.bound mem
  have eq : d = address := ids.distinct (index.symm.trans binding.index)
  obtain ⟨_, _, _, _, opened, _⟩ := binding.fields
  rw [eq, Slot.Kind.tag, Expressions.blocks_of_absorb good opened]
  change Point.tag p.value = 49 ∨ Point.tag p.value = 50
  cases h : p.value <;> simp [h, PointValue.kind, Point.tag] at kind ⊢

theorem Batch.slotKinds (b : Batch key params log) (layout : Layout key)
    (setup : Setup params log) (ok : Admitted ids log ds Γ)
    (imports : Slot.Kind.checkImports key = true)
    (grouped : ExportCore.checkBlockAddresses key = true) :
    Judgment.Equality.SlotKinds Γ.1 (b.localReader ids) b.events := by
  intro id kind tail sent visible
  obtain ⟨_, replay⟩ := setup.replay
  have tag := ok.definition_or_theorem setup.good (d := Address.read b.w.traces id) visible
  have eq := Slot.Kind.point_kind b.evaluated layout.points layout.judgments.declarations imports
    grouped layout.addresses replay b.logged setup.good b.producers sent (by simp; tauto)
  rcases tag with h | h
  · exact .inl (add_right_cancel (b := (48 : F)) (eq.symm.trans h))
  · exact .inr (add_right_cancel (b := (48 : F)) (eq.symm.trans h))

end VLean.K.History
