import Proof.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness

/-- Adding the block's records and installing projection tables preserves
lookups of older records and of indices with no published type. The latter
includes lookups that already find a declaration in an auxiliary environment. -/
theorem publishedLookups {Γ : Context} {b : Block} {roles : Roles}
    {E F : ConLeche.Env} {records : List ConLeche.ConstantInfo} {n : Names}
    (names : Function.Injective n.constant) (extension : F.consts = records ++ E.consts)
    (owners : ∀ ci ∈ records, ∃ e ∈ b.entries, ci.name = n.constant e.constant.index)
    (fresh : ∀ ci ∈ records, E.find? ci.name = none) :
    (∀ k ci, E.find? k = some ci → F.find? k = some ci) ∧
    ∀ i, Fresh (published roles Γ b) i → Fresh Γ i ∧ F.find? (n.constant i) = E.find? (n.constant i) := by
  have keep (k : ConLeche.Name) (absent : ∀ ci ∈ records, ci.name ≠ k) : F.find? k = E.find? k := by
    have miss : records.find? (fun ci => ci.name == k) = none :=
      List.find?_eq_none.mpr fun ci h eq => absent ci h (beq_iff_eq.mp eq)
    simp only [ConLeche.Env.find?,extension,List.find?_append,miss,Option.none_or]
  constructor
  · intro k ci found
    apply Eq.trans (keep k ?_) found
    rintro item hi rfl
    rw [fresh item hi] at found
    contradiction
  · intro i vacant
    refine ⟨fun u t q typed => vacant u t q (.inl typed),keep _ ?_⟩
    intro ci mem eq
    obtain ⟨e,he,hn⟩ := owners ci mem
    exact vacant e.universes e.constant.type 0 (.inr ⟨e,he,names (hn.symm.trans eq),rfl,rfl⟩)

end VLean.Core.Families
