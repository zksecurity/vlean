import Proof.Families.FormerDomainBounds
import Proof.Families.PreparedParameters
import ConLeche.Model.Inductives.GenRunRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetTheory.Tower

private theorem domainsTake (n : Names) (w : World) {ann Γ raw t xs ds z shared}
    (op : Opens ann Γ raw shared t xs ds z) (k : Nat) :
    (binderDomains n w xs).take k = binderDomains n w (xs.take k) := by
  induction op generalizing k w with
  | nil => simp [binderDomains]
  | pi _ _ _ _ _ _ _ _ _ ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binderDomains,List.take_succ_cons,ih]

/-- Normalizing the full former does not change the parameter prefix read
by the constructor, even when the remaining binders are dependent indices. -/
theorem indexedPreparedParameters {b : Block} {ann : Nat → Option Nat} {Γ : Context}
    {t shifted z : Expr} {params indices ds : List Expr} {w : Level} (closed : Closed b.numUniverses t)
    (formed : ∃ u, HasSort Γ t u) (shift : LInst t (universes b.numUniverses b.large.toNat) shifted)
    (op : Opens ann Γ false 0 shifted (params ++ indices) ds z) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) (φ : ConLeche.Name → Nat) :
    let ψ := restrictLv (familyFormals b.numUniverses) φ
    TeleEq (teleS m.M φ params.length (preparedFormer b n t (params ++ indices) w))
      (parameterTele m.M ψ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ params) := by
  intro ψ
  let ns := declarationNames n b.recFormals
  let ns₀ := declarationNames n (familyFormals b.numUniverses)
  let original := term ns₀ id t
  let bs := binderDomains ns emptyWorld (params ++ indices)
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  have ft := formedShift closed formed shift n m ag ψ
  have shared := (op.sharedLocals m g ft).take params.length
  rw [List.take_append_length] at shared
  unfold teleS preparedFormer
  rw [formalTerm_tele]
  split
  next h =>
    obtain ⟨len,u,ht⟩ := visibleSpine ns₀ t h
    obtain ⟨v,hv⟩ := TermAdmission.shiftedFormer ht shift
    have raw := TermAdmission.syntacticOpening ⟨len,v,hv⟩ op
    rw [← translatedShift b n id shift]
    exact sharedTele raw m g ft shared
  next =>
    have ok : CloseOk ConLeche.closeTelescope 0 bs (.sort (level ns w)) := by
      apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
      intro k a mem
      have fr := op.domainFrames m g emptyWorld ft.scope ft.frame k a mem
      exact ⟨fr.1,fr.2.1⟩
    obtain ⟨last,hp⟩ := op.takePrefix params.length
    rw [List.take_append_length] at hp
    have pcount : (binderDomains ns emptyWorld params).length = params.length := hp.binderCount _ _
    have pdoms : bs.take params.length = binderDomains ns emptyWorld params := by
      change (binderDomains ns emptyWorld (params ++ indices)).take params.length = _
      rw [domainsTake ns emptyWorld op,List.take_append_length]
    have splitBs : bs.take params.length ++ bs.drop params.length = bs := List.take_append_drop ..
    have hood := evalTele_closeTelescope_prefix (M := m.M) (φ := ψ) (σ := ConLeche.σ₀) ConLeche.ρ₀
      (bs := bs.take params.length) (cs := bs.drop params.length) (by rwa [splitBs])
    rw [splitBs,pdoms] at hood
    change TeleEq (evalTele m.M ψ ConLeche.σ₀ params.length ConLeche.ρ₀
      (ConLeche.closeTelescope bs 0 (.sort (level ns w)))) _
    have same := (heq_of_eq hood).trans (sharedAtFormer (M := m.M) (φ := ψ) (σ := ConLeche.σ₀)
      (n := ns) (w := emptyWorld) hp).symm
    have reindex {k l} (eq : k = l) : HEq
        (evalTele m.M ψ ConLeche.σ₀ k ConLeche.ρ₀ (ConLeche.closeTelescope bs 0 (.sort (level ns w))))
        (evalTele m.M ψ ConLeche.σ₀ l ConLeche.ρ₀ (ConLeche.closeTelescope bs 0 (.sort (level ns w)))) := eq ▸ HEq.rfl
    exact eq_of_heq ((reindex pcount.symm).trans same) ▸ TeleEq.refl _

end VLean.Core.Families
