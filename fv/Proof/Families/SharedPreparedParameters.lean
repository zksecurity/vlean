import Proof.Families.IndexedParameters
import Proof.Families.SharedFormerNormalization

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetTheory.Tower

theorem BinderContext.count {n : Names} {w : World} {xs : List Expr} (h : BinderContext n w xs) :
    (binderDomains n w xs).length = xs.length := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d X => simp [binderDomains,ih h.2.2]

/-- `sharedAtFormer` read from the static binder context instead of a
fresh opening. -/
theorem BinderContext.sharedAtFormer {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {n : Names}
    {w : World} {σ : Nat → V} {xs : List Expr} (h : BinderContext n w xs) :
    HEq (parameterTele M φ n w σ xs) (openTele M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs)) := by
  induction xs generalizing w σ with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d X =>
      apply heq_cons (h.2.2.count).symm
      exact fun v => ih (w := w.bind d) (σ := setF σ w.depth v) h.2.2

/-- `sharedAtFormer` for an opening with any shared prefix. -/
theorem OpensWith.sharedAtFormerShared {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {n : Names}
    {w : World} {σ : Nat → V} {ann : Nat → Option Nat} {Γ : Context} {raw : Bool} {shared : Nat}
    {t z : Expr} {xs ds : List Expr} (h : Opens ann Γ raw shared t xs ds z) :
    HEq (parameterTele M φ n w σ xs) (openTele M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs)) := by
  induction h generalizing w σ with
  | nil => rfl
  | @pi t A X B body z d shared xs ds _ _ _ _ _ _ _ _ tail ih =>
    apply heq_cons (tail.binderCount n (w.bind d)).symm
    exact fun v => ih (w := w.bind d) (σ := setF σ w.depth v)

private theorem domainsTakeShared (n : Names) (w : World) {ann Γ raw t xs ds z shared}
    (op : Opens ann Γ raw shared t xs ds z) (k : Nat) :
    (binderDomains n w xs).take k = binderDomains n w (xs.take k) := by
  induction op generalizing k w with
  | nil => simp [binderDomains]
  | pi _ _ _ _ _ _ _ _ _ ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binderDomains,List.take_succ_cons,ih]

/-- `indexedPreparedParameters` for an opening with a shared prefix. The
prefix's static context and the parameters' local formation at the
restricted level assignment come from the opening that introduced them. -/
theorem indexedPreparedParametersShared {b : Block} {ann : Nat → Option Nat} {Γ : Context}
    {t shifted z : Expr} {params indices ds : List Expr} {w : Level} {shared : Nat}
    (closed : Closed b.numUniverses t)
    (formed : ∃ u, HasSort Γ t u) (shift : LInst t (universes b.numUniverses b.large.toNat) shifted)
    (op : Opens ann Γ false shared shifted (params ++ indices) ds z) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) (φ : ConLeche.Name → Nat)
    (context : BinderContext (declarationNames n b.recFormals) emptyWorld ((params ++ indices).take shared))
    (locals : SharedLocals m.M (restrictLv (familyFormals b.numUniverses) φ)
      (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ params) :
    let ψ := restrictLv (familyFormals b.numUniverses) φ
    TeleEq (teleS m.M φ params.length (preparedFormer b n t (params ++ indices) w))
      (parameterTele m.M ψ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ params) := by
  intro ψ
  let ns := declarationNames n b.recFormals
  let ns₀ := declarationNames n (familyFormals b.numUniverses)
  let bs := binderDomains ns emptyWorld (params ++ indices)
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  have ft := formedShift closed formed shift n m ag ψ
  have whole := op.sharedBinderContext m g emptyWorld ft.scope ft.frame context
  unfold teleS preparedFormer
  rw [formalTerm_tele]
  split
  next h =>
    obtain ⟨len,u,ht⟩ := visibleSpine ns₀ t h
    obtain ⟨v,hv⟩ := TermAdmission.shiftedFormer ht shift
    have raw := TermAdmission.syntacticOpening ⟨len,v,hv⟩ op
    rw [← translatedShift b n id shift]
    exact sharedTele raw m g ft locals
  next =>
    have ok : CloseOk ConLeche.closeTelescope 0 bs (.sort (level ns w)) := by
      apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
      intro k a mem
      have fr := whole.domainFrames k a mem
      exact ⟨fr.1,fr.2.1⟩
    have hp := whole.take params.length
    rw [List.take_append_length] at hp
    have pcount : (binderDomains ns emptyWorld params).length = params.length := hp.count
    have pdoms : bs.take params.length = binderDomains ns emptyWorld params := by
      change (binderDomains ns emptyWorld (params ++ indices)).take params.length = _
      rw [domainsTakeShared ns emptyWorld op,List.take_append_length]
    have splitBs : bs.take params.length ++ bs.drop params.length = bs := List.take_append_drop ..
    have hood := evalTele_closeTelescope_prefix (M := m.M) (φ := ψ) (σ := ConLeche.σ₀) ConLeche.ρ₀
      (bs := bs.take params.length) (cs := bs.drop params.length) (by rwa [splitBs])
    rw [splitBs,pdoms] at hood
    change TeleEq (evalTele m.M ψ ConLeche.σ₀ params.length ConLeche.ρ₀
      (ConLeche.closeTelescope bs 0 (.sort (level ns w)))) _
    have same := (heq_of_eq hood).trans (hp.sharedAtFormer (M := m.M) (φ := ψ) (σ := ConLeche.σ₀)).symm
    have reindex {k l} (eq : k = l) : HEq
        (evalTele m.M ψ ConLeche.σ₀ k ConLeche.ρ₀ (ConLeche.closeTelescope bs 0 (.sort (level ns w))))
        (evalTele m.M ψ ConLeche.σ₀ l ConLeche.ρ₀ (ConLeche.closeTelescope bs 0 (.sort (level ns w)))) := eq ▸ HEq.rfl
    exact eq_of_heq ((reindex pcount.symm).trans same) ▸ TeleEq.refl _

end VLean.Core.Families
