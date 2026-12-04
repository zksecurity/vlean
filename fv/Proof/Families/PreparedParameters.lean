import Proof.Families.ConstructorFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The fixed point's parameters are precisely the checked binders of the
-- former, even if the opening reduced its head or stripped its annotations.
theorem preparedParameters {b : Block} {ann : Nat → Option Nat} {Γ : Context}
    {t shifted z : Expr} {xs pd : List Expr} {w : Level} (closed : Closed b.numUniverses t)
    (formed : ∃ u, HasSort Γ t u) (shift : LInst t (universes b.numUniverses b.large.toNat) shifted)
    (op : Opens ann Γ false 0 shifted xs pd z) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (φ : ConLeche.Name → Nat) :
    let ψ := restrictLv (familyFormals b.numUniverses) φ
    TeleEq (teleS m.M φ xs.length (preparedFormer b n t xs w))
      (parameterTele m.M ψ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ xs) := by
  intro ψ
  let ns := declarationNames n b.recFormals
  let ns₀ := declarationNames n (familyFormals b.numUniverses)
  let original := term ns₀ id t
  let bs := binderDomains ns emptyWorld xs
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  have ft := formedShift closed formed shift n m ag ψ
  unfold teleS preparedFormer
  rw [formalTerm_tele]
  split
  next h =>
    obtain ⟨len,u,ht⟩ := visibleSpine ns₀ t h
    obtain ⟨v,hv⟩ := TermAdmission.shiftedFormer ht shift
    have raw := TermAdmission.syntacticOpening ⟨len,v,hv⟩ op
    have withSuffix : Opens ann Γ true 0 shifted (xs ++ []) pd z := by simpa using raw
    have cmp := sharedTele withSuffix m g ft (op.sharedLocals m g ft)
    rw [← translatedShift b n id shift]
    exact cmp
  next =>
    have ok : CloseOk ConLeche.closeTelescope 0 bs (.sort (level ns w)) := by
      apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
      intro k a mem
      have fr := op.domainFrames m g emptyWorld ft.scope ft.frame k a mem
      exact ⟨fr.1,fr.2.1⟩
    have lhs := (evalTele_closeTelescope (M := m.M) (φ := ψ) (σ := ConLeche.σ₀) ConLeche.ρ₀ bs ok).1
    have rhs := sharedAtFormer (M := m.M) (φ := ψ) (σ := ConLeche.σ₀) (n := ns) (w := emptyWorld) op
    have count : bs.length = xs.length := op.binderCount ns emptyWorld
    let T (k : Nat) := evalTele m.M ψ ConLeche.σ₀ k ConLeche.ρ₀
      (ConLeche.closeTelescope bs 0 (.sort (level ns w)))
    have reindex {x y : Nat} (e : x = y) : HEq (T x) (T y) := e ▸ HEq.rfl
    have same := (reindex count.symm).trans ((heq_of_eq lhs).trans rhs.symm)
    exact eq_of_heq same ▸ TeleEq.refl _

end VLean.Core.Families
