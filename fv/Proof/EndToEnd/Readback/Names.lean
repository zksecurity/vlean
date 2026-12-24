import Proof.EndToEnd.Readback.Domain
import Proof.EndToEnd.Readback.Unique
import Proof.K.History.Schedule

/-! Internal slots can be named before the consumer is interpreted.
Only the target and the names of its dependencies have to be exposed.
Extend that finite correspondence to a renaming of the entire model,
fixing equality and the constants used by the literal interpretation. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf unpack)
open Encoder (addressName)
open K.History (Assignment)
open TermAdmission.PublicRename

private theorem extend_names {α β : Type} (src dst : α → β) (fixed : β → Prop)
    (dom : Set α) (finite : dom.Finite) (inj : Function.Injective src)
    (unique : Set.InjOn dst dom)
    (locked : ∀ i ∈ dom, fixed (src i) ∨ fixed (dst i) → src i = dst i) :
    ∃ rename : Equiv.Perm β, (∀ x, fixed x → rename x = x) ∧ ∀ i ∈ dom, rename (src i) = dst i := by
  classical
  induction dom, finite using Set.Finite.induction_on with
  | empty => exact ⟨Equiv.refl _, fun _ _ => rfl, fun _ mem => False.elim mem⟩
  | @insert a s fresh _ ih =>
    have inc : s ⊆ insert a s := Set.subset_insert _ _
    obtain ⟨ρ, keep, agrees⟩ := ih (unique.mono inc) (fun i hi => locked i (inc hi))
    have top := locked a (Set.mem_insert _ _)
    by_cases same : ρ (src a) = dst a
    · refine ⟨ρ, keep, ?_⟩
      rintro i (rfl | mem)
      · exact same
      · exact agrees i mem
    refine ⟨ρ.trans (Equiv.swap (ρ (src a)) (dst a)), ?_, ?_⟩
    · intro x hx
      rw [Equiv.trans_apply, keep x hx]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro eq
        have h : x = src a := ρ.injective ((keep x hx).trans eq)
        rw [h] at hx
        exact same ((keep _ hx).trans (top (.inl hx)))
      · rintro rfl
        have e := top (.inr hx)
        exact same ((congrArg ρ e).trans (keep _ hx))
    · rintro i (rfl | mem)
      · exact Equiv.swap_apply_left _ _
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
      · exact agrees i mem
      · intro eq
        exact fresh (inj (ρ.injective eq) ▸ mem)
      · intro eq
        have e := unique (inc mem) (Set.mem_insert _ _) ((agrees i mem).symm.trans eq)
        exact fresh (e ▸ mem)

def fixedNames : List ConLeche.Name :=
  [ConLeche.eqName, ConLeche.natZeroName, ConLeche.natSuccName, ConLeche.stringOfListName,
    ConLeche.listNilName, ConLeche.listConsName, ConLeche.charName, ConLeche.charOfNatName]

def visible (log : J0.Log) (c : Claim) (e : K.Entry) : Set J0.Digest :=
  {d | d = e.address ∨ ContextAddress log c d}

def FixedAgreement (ids : Assignment) (log : J0.Log) (c : Claim) (e : K.Entry) : Prop :=
  ∀ d ∈ visible log c e, ids.name (ids.slot d) ∈ fixedNames ∨ addressName log d ∈ fixedNames →
    ids.name (ids.slot d) = addressName log d

variable {p : Equiv.Perm Block} {seen : Finset Block} {c : Claim} {e : K.Entry}
  {ids : Assignment}

theorem visible_finite (statement : StatementOpening p seen c e) :
    (visible (logOf p seen) c e).Finite := by
  refine (Set.finite_range unpack).subset ?_
  rintro d (rfl | context)
  · obtain ⟨_, _, _, _, address, _, _, _, _, eq, _⟩ := statement
    exact ⟨address, eq.symm⟩
  · obtain ⟨_, _, _, ds, _, _, _, _, _, _, a, _, _, _, _, rfl⟩ := context
    exact ⟨(ds[a.digest]?.getD zero), rfl⟩

theorem visible_injective (statement : StatementOpening p seen c e) (good : ¬J0.Bad (logOf p seen)) :
    Set.InjOn (addressName (logOf p seen)) (visible (logOf p seen) c e) := by
  obtain ⟨_, _, _, _, _, _, _, _, run, eq, _⟩ := statement
  have named := (congrArg (addressName (logOf p seen)) eq).trans (run.target_name good)
  rintro d (rfl | hd) f (rfl | hf) same
  · rfl
  · exact (hf.ne_target good (same.symm.trans named)).elim
  · exact (hd.ne_target good (same.trans named)).elim
  · exact hd.unique hf good same

theorem renaming_of_visible (statement : StatementOpening p seen c e) (good : ¬J0.Bad (logOf p seen))
    (locked : FixedAgreement ids (logOf p seen) c e) :
    ∃ ρ : Equiv.Perm ConLeche.Name, ρ ConLeche.eqName = ConLeche.eqName ∧ LitFixed ρ ∧
      ρ (ids.name (ids.slot e.address)) = addressName (logOf p seen) e.address ∧
      ∀ ds, K.Point.Recorded (logOf p seen) (K.Judgment.references (logOf p seen) ids.slot)
        ids.name ds → SharedNames (logOf p seen) c ids.slot ds ρ := by
  obtain ⟨ρ, fixed, agrees⟩ := extend_names (ids.name ∘ ids.slot) (addressName (logOf p seen))
    (· ∈ fixedNames) _ (visible_finite statement) (ids.labels.comp ids.distinct)
    (visible_injective statement good) locked
  refine ⟨ρ, fixed _ (by decide), ?_, agrees _ (.inl rfl), ?_⟩
  · constructor <;> apply fixed <;> decide
  · intro ds ok d n member context
    rw [← ok.named member]
    exact agrees d (.inr context)

end VLean.EndToEnd
