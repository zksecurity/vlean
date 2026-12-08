import Proof.TermAdmission.NestedInstalledAgreements
import Proof.TermAdmission.Ownership
import Proof.Families.NestedRelaxedMetadata

/-!
# Constructor and family levels agree along an admitted history

`CtorArity Γ` says every constructor link of `Γ` relates two types published at the same universe arity. The
installation proofs read it at the prefix context. Along an admitted history it holds because each step
publishes it:

* a point or a quotient member publishes one slot (`ctorArity_publish`), and the old links stay;
* a family block publishes its constructors and formers at the block's universe count
  (`ctorArity_family`);
* a nested block publishes the same for its original block, and keeps the old links
  (`ctorArity_of_publication`: only the publication equation is read, not the compilation's constructor
  heads, so the stale `NestedLegacyPublication` is not needed).

`ctorArity_admits` is the induction over `Admits` and `ctorArity_relaxed` the case of a raw
`RelaxedCertificate` (whose publication is the public one, hidden list empty), so a later raw nested
induction swaps only that case.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.NestedAgreements
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness

/-- **A nested block's publication keeps constructor arities**: the old links and the block's own. -/
theorem ctorArity_of_publication {roles : Roles} {before : Context} {hidden : List Nat}
    {p : PublicBlock} {after : Context}
    (publication : after = p.published (markPrivate before hidden) roles) (old : CtorArity before) :
    CtorArity after := by
  rw [publication]
  intro k c' j h
  rcases (FamilySoundness.NestedPublicLookups.published_ctorOf p (markPrivate before hidden) roles
    k c' j).mp h with h | ⟨m,hm,d,hd,rfl,rfl⟩
  · obtain ⟨m,t₁,t₂,q₁,q₂,h₁,h₂⟩ := old k c' j h
    exact ⟨m,t₁,t₂,q₁,q₂,
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate before hidden) roles
        _ _ _ _).mpr (.inl h₁),
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate before hidden) roles
        _ _ _ _).mpr (.inl h₂)⟩
  · obtain ⟨⟨e₁,he₁,i₁,u₁,t₁⟩,⟨e₂,he₂,i₂,u₂,t₂⟩⟩ := block_ctorArity p.original hm (List.mem_of_getElem? hd)
    exact ⟨p.original.numUniverses,_,_,0,0,
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate before hidden) roles
        _ _ _ _).mpr (.inr (.inl ⟨e₁,he₁,i₁,u₁,t₁⟩)),
      (FamilySoundness.NestedPublicLookups.published_constType p (markPrivate before hidden) roles
        _ _ _ _).mpr (.inr (.inl ⟨e₂,he₂,i₂,u₂,t₂⟩))⟩

/-- **The raw relaxed certificate's step keeps constructor arities.** -/
theorem ctorArity_relaxed {roles : Roles} {annotations : Nat → Option Nat} {groups : List SourceGroup}
    {before after : Context} {p : PublicBlock} {src : PublicCheck.Sources before groups}
    {w : PublicCheck.RelaxedWitness}
    (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
    (old : CtorArity before) : CtorArity after :=
  ctorArity_of_publication (hidden := []) (by rw [markPrivate_nil]; exact cert.publication) old

/-- **Every admitted history has constructor arities.** -/
theorem ctorArity_admits {xs : List Declaration} {Γ : Context} (h : Admits xs Γ) : CtorArity Γ := by
  induction h with
  | empty => intro k c j h; exact h.elim
  | point _ _ step ih =>
    cases step
    exact ctorArity_publish ih _ _ _ _ _ _ _ _ _ _
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    rcases d with ⟨i,k,e,q,ctor⟩
    cases k <;> exact ctorArity_publish ih _ _ _ _ _ _ _ _ _ _
  | family _ _ _ _ step ih =>
    rw [familyResult step]
    exact ctorArity_family ih _ _
  | nested _ _ _ _ _ step ih =>
    exact ctorArity_of_publication step.publication ih

end VLean.TermAdmission.NestedAgreements
