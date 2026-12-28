import Proof.EndToEnd.Selection.Inputs
import Proof.K.History.Reuse.Source

/-! A reused family is replayed from its first admission, even when a
later batch offers the same slot. We can return to the original row and
its imports. For completed batches we also know which declarations their
empty axiom-set reads made available to this selection. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection

open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds base later kept more : List Declaration} {d : Declaration}
  {Γ Δ Θ : Context} {b : Batch key params log} {bound : List J0.Digest}

def Introduced (b : Batch key params log) (ids : Assignment) (ds kept : List Declaration)
    (d : Declaration) : Prop :=
  Batch.Backing key params log b.events ∧ ∃ prior Γ, List.IsSuffix prior ds ∧
    Admitted ids log prior Γ ∧ Inputs ids log prior kept b.events ∧ b.Origin ids prior Γ d

theorem Introduced.extend (from_ : Introduced b ids ds kept d)
    (inc : List.IsSuffix ds later) (sub : List.IsSuffix kept more) :
    Introduced b ids later more d := by
  obtain ⟨backed, prior, Γ, before, valid, inputs, row⟩ := from_
  exact ⟨backed,prior,Γ,before.trans inc,valid,inputs.extend (List.suffix_refl _) sub,row⟩

theorem introduced (trace : b.Trace ids base ds)
    (backed : Batch.Backing key params log b.events) (inputs : Inputs ids log base kept b.events)
    (mem : d ∈ ds) : d ∈ base ∨ Introduced b ids ds kept d := by
  induction trace with
  | start => exact .inl mem
  | @step prior Γ x prev ok row ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr ⟨backed,prior,Γ,List.suffix_cons _ _,ok,
        inputs.extend prev.grows (List.suffix_refl _),row⟩
    · exact (ih old).imp_right fun h => h.extend (List.suffix_cons _ _) (List.suffix_refl _)

def Archive (key : OracleCircuit) (params : Array F) (log : J0.Log) (ids : Assignment)
    (bound : List J0.Digest) (ds kept : List Declaration) (Δ : Context) : Prop :=
  ∀ d ∈ ds, ∃ b : Batch key params log, Introduced b ids ds kept d ∧ Available b ids bound Δ (2^28)

def Sources (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest)
    (ds kept : List Declaration) (Δ : Context) : Prop :=
  ∀ d ∈ ds, ∃ src : Batch key params log,
    Introduced src ids ds kept d ∧ (src = b ∨ Available src ids bound Δ (2^28))

theorem Archive.sources (old : Archive key params log ids bound base kept Δ)
    (backed : Batch.Backing key params log b.events) (inputs : Inputs ids log base kept b.events)
    (trace : b.Trace ids base ds) : Sources b ids bound ds kept Δ := by
  intro d mem
  rcases introduced trace backed inputs mem with earlier | current
  · obtain ⟨src, intro_, past⟩ := old d earlier
    exact ⟨src, intro_.extend trace.grows (List.suffix_refl _), .inr past⟩
  · exact ⟨b, current, .inl rfl⟩

theorem Sources.extend (src : Sources b ids bound ds kept Δ) (small : Admits kept Δ)
    (larger : Admits more Θ) (sub : List.IsSuffix kept more) : Sources b ids bound ds more Θ := by
  intro d mem
  obtain ⟨producer, origin, cases_⟩ := src d mem
  exact ⟨producer,origin.extend (List.suffix_refl _) sub,
    cases_.imp_right fun h => Available.extend h small larger sub⟩

theorem Sources.complete (src : Sources b ids bound ds kept Δ)
    (all : Available b ids bound Δ (2^28)) : Archive key params log ids bound ds kept Δ := by
  intro d mem
  obtain ⟨producer,origin,here | past⟩ := src d mem
  · exact ⟨b,here ▸ origin,all⟩
  · exact ⟨producer,origin,past⟩

end VLean.EndToEnd.Selection
