import Proof.K.History.Schedule

/-! A theorem can be proved twice with different dependencies. The
permission check can select the proof belonging to the opened entry
even if an earlier batch first introduced the same theorem with another
proof. The replacement history needs its own admission derivation. -/

set_option autoImplicit false
namespace VLean.K
open Core.Admission TermAdmission
open Core.Families (Context)
open private ownerAt from Proof.TermAdmission.HistoryNames

/-- Only the hidden proof of a theorem may differ. In particular this
does not allow a different body for an opaque declaration. -/
inductive Replay : Declaration → Declaration → Prop
  | same (d : Declaration) : Replay d d
  | proof {i name arity type left right} :
      Replay (.point ⟨i, name, arity, type, .theoremDecl left⟩)
        (.point ⟨i, name, arity, type, .theoremDecl right⟩)

def Projection (ds kept : List Declaration) : Prop :=
  ∀ d ∈ kept, ∃ source ∈ ds, Replay source d

variable {log : J0.Log} {ds kept : List Declaration} {Γ : Context}
  {name : Nat → ConLeche.Name} {refs : Expressions.References}

theorem Replay.constants {source d : Declaration} (h : Replay source d) :
    source.constants = d.constants := by cases h <;> rfl

theorem Projection.of_subset (inc : kept ⊆ ds) : Projection ds kept :=
  fun d mem => ⟨d, inc mem, .same d⟩

theorem Projection.entries (h : Projection ds kept) : historyEntries kept ⊆ historyEntries ds := by
  intro entry mem
  obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp mem
  obtain ⟨source, earlier, replay⟩ := h d member
  exact List.mem_flatMap.mpr ⟨source, earlier, replay.constants.symm ▸ owns⟩

theorem Replay.binding {q : Core.Admission.Point} {address : J0.Digest} {d : Declaration}
    (h : Replay (.point q) d) (binding : Point.Binding log refs address q) :
    ∃ q', d = .point q' ∧ q'.index = q.index ∧ Point.Binding log refs address q' := by
  cases h with
  | same => exact ⟨_, rfl, rfl, binding⟩
  | proof => exact ⟨_, rfl, rfl, ⟨binding.index, binding.fields⟩⟩

theorem Point.Recorded.project (h : Point.Recorded log refs name ds)
    (admitted : Admits ds Γ) (inc : Projection ds kept) : Point.Recorded log refs name kept := by
  refine ⟨fun mem => h.named (inc.entries mem), ?_⟩
  intro i n mem
  obtain ⟨a, index, proof⟩ := h.origin (inc.entries mem)
  refine ⟨a, index, proof.imp_left ?_⟩
  obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp mem
  obtain ⟨source, prior, replay⟩ := inc d member
  rw [← replay.constants] at owns
  rintro ⟨q, published, same, binding⟩
  have qOwns : (i, q.name) ∈ (Declaration.point q).constants :=
    List.mem_singleton.mpr (Prod.ext same.symm rfl)
  have both := Option.some.inj ((ownerAt admitted prior owns).symm.trans (ownerAt admitted published qOwns))
  have eq := (Prod.mk.inj both).2
  subst source
  obtain ⟨q', rfl, ix, bq⟩ := replay.binding binding
  exact ⟨q', member, ix.trans same, bq⟩

theorem History.Admitted.project {ids : History.Assignment} {Δ : Context} {i : Nat}
    (h : History.Admitted ids log ds Γ)
    (inc : Projection ds kept) (admits : Admits kept Δ) (used : ¬Fresh Γ i)
    (keeps : ∀ d ∈ ds, ∀ n, (i, n) ∈ d.constants → ∃ d' ∈ kept, Replay d d') :
    Point.Recorded log (Judgment.references log ids.slot) ids.name kept ∧ ¬Fresh Δ i := by
  refine ⟨h.recorded.project h.reaches inc, ?_⟩
  have old : ∃ n, (i, n) ∈ historyEntries ds := by
    apply (typeInHistory h.reaches i).mp
    by_contra absent
    exact used fun n ty rank has => absent ⟨n, ty, rank, has⟩
  obtain ⟨n, mem⟩ := old
  obtain ⟨d, member, owns⟩ := List.mem_flatMap.mp mem
  obtain ⟨d', keptMem, replay⟩ := keeps d member n owns
  have remaining : (i, n) ∈ historyEntries kept :=
    List.mem_flatMap.mpr ⟨d', keptMem, replay.constants ▸ owns⟩
  obtain ⟨arity, ty, rank, has⟩ := (typeInHistory admits i).mpr ⟨n, remaining⟩
  exact fun fresh => fresh _ _ _ has

end VLean.K
