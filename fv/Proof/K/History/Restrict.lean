import Proof.K.History.Schedule

/-! Address evidence for a dependency subhistory. Restricting the
declarations preserves the recorded labels and bindings even if a point
was reused across several batches. This does not assume that deleting
an arbitrary declaration preserves admission. -/

set_option autoImplicit false
namespace VLean.K
open Core.Admission TermAdmission
open Core.Families (Context)
open private ownerAt from Proof.TermAdmission.HistoryNames

variable {log : J0.Log} {ds kept : List Declaration} {Γ : Context}
  {name : Nat → ConLeche.Name} {refs : Expressions.References}

theorem Point.Recorded.restrict (h : Point.Recorded log refs name ds)
    (admitted : Admits ds Γ) (inc : kept ⊆ ds) : Point.Recorded log refs name kept := by
  have lift {i n} (mem : (i, n) ∈ historyEntries kept) : (i, n) ∈ historyEntries ds := by
    obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp mem
    exact List.mem_flatMap.mpr ⟨d, inc member, owns⟩
  refine ⟨fun mem => h.named (lift mem), ?_⟩
  intro i n mem
  obtain ⟨a, index, proof⟩ := h.origin (lift mem)
  refine ⟨a, index, proof.imp_left ?_⟩
  obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp mem
  rintro ⟨q, published, same, binding⟩
  have qOwns : (i, q.name) ∈ (Declaration.point q).constants :=
    List.mem_singleton.mpr (Prod.ext same.symm rfl)
  have both := Option.some.inj ((ownerAt admitted (inc member) owns).symm.trans
    (ownerAt admitted published qOwns))
  exact ⟨q, (Prod.mk.inj both).2 ▸ member, same, binding⟩

theorem History.Admitted.retains {ids : History.Assignment} {Δ : Context} {i : Nat}
    (h : History.Admitted ids log ds Γ)
    (inc : kept ⊆ ds) (admits : Admits kept Δ) (used : ¬Fresh Γ i)
    (keeps : ∀ d ∈ ds, ∀ n, (i, n) ∈ d.constants → d ∈ kept) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name kept ∧ ¬Fresh Δ i := by
  refine ⟨h.recorded.restrict h.reaches inc, ?_⟩
  have old : ∃ n, (i, n) ∈ historyEntries ds := by
    apply (typeInHistory h.reaches i).mp
    by_contra absent
    exact used fun n ty rank has => absent ⟨n, ty, rank, has⟩
  obtain ⟨n, mem⟩ := old
  obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp mem
  have remaining : (i, n) ∈ historyEntries kept :=
    List.mem_flatMap.mpr ⟨d, keeps d member n owns, owns⟩
  obtain ⟨arity, ty, rank, has⟩ := (typeInHistory admits i).mpr ⟨n, remaining⟩
  exact fun fresh => fresh _ _ _ has

end VLean.K
