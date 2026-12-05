import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.BaseInduction
import Spec.CoreExamples.QuotientExamples
import Spec.CoreSoundness.Agreements.Quotient
import ConLeche.Model.BasisQuot
import ConLeche.Model.Fold
import ConLeche.Model.Capstone
set_option autoImplicit false
namespace VLean.CoreSoundness.QuotientWitness
open VLean.Core VLean.Core.Examples ConLeche.Model

private def names : Names :=
  ⟨fun c => match c with | 0 => ConLeche.quotIndName | 1 => ConLeche.quotMkName | _ => ConLeche.quotName,
    fun i => .num .anonymous i⟩

private def target :=
  (((eqEnv₃ ConLeche.Env.empty).consC ConLeche.quotA).consC ConLeche.quotMkA).consC ConLeche.quotIndA

private theorem modeled (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) := by
  obtain ⟨_,m,_,_⟩ := declBasisEq consTransport (EnvModel.empty (V := V))
    (env₃ := eqEnv₃ ConLeche.Env.empty) ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨q,_,_⟩ := declQuot consTransport (k := .type) m rfl rfl
  obtain ⟨mk,_,_⟩ := declQuot consTransport (k := .ctor) q rfl rfl
  obtain ⟨ind,_,_⟩ := declQuot consTransport (k := .ind) mk rfl rfl
  exact ⟨ind⟩

private theorem agrees : EnvironmentAgreement quotEnv names target := by
  constructor
  · intro c p t k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ addr; cases addr
  · intro _ _ _ _ address; cases address
  · intro _ _ _ address; cases address
  · rintro _ _ _ _ ⟨address,_⟩; cases address
  · intro _ _ _ address; cases address
  · rintro c n p t ⟨lt,rfl,rfl,rfl⟩
    change c < 2 at lt
    have choices : c = 0 ∨ c = 1 := by omega
    rcases choices with rfl | rfl
    · exact ⟨ConLeche.quotIndA, rfl,rfl,by decide,rfl⟩
    · exact ⟨ConLeche.quotMkA, rfl,rfl,by decide,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

private theorem indPin : QuotientIndAgreement quotEnv names := by
  constructor
  · intro c p _ address type
    obtain ⟨lt,_,_,_⟩ := type
    change c < 2 at lt
    have choices : c = 0 ∨ c = 1 := by omega
    rcases choices with rfl | rfl
    · rfl
    · cases address

private theorem appendSpine (c : Nat) (us : List Level) (xs : List Expr) (f : Expr)
    (ys : List Expr) (h : Spine f (.const c us) ys) :
    Spine (xs.foldl Expr.app f) (.const c us) (ys ++ xs) := by
  induction xs generalizing f ys with
  | nil => simpa using h
  | cons x xs ih =>
    simpa using ih (.app f x) (ys ++ [x]) (Spine.spine_app _ _ _ _ h)

private theorem constSpine (c : Nat) (us : List Level) (xs : List Expr) :
    Spine (xs.foldl Expr.app (.const c us)) (.const c us) xs := by
  simpa using appendSpine c us xs _ [] (.spine_head _ (fun _ _ h => nomatch h))

theorem callReduces {red : Expr → Expr → Prop} (eq : Expr → Expr → Bool → Prop) :
    QuotientRows.Reduction quotEnv red eq .ind quotIndCall (.app identity typeSort) := by
  let w : QuotientRows.Row := {
    elim := 0, ctor := 1, recProvider := 2, ctorProvider := 2
    first := [.zero], ctorLevels := [.zero], args := [propSort,propSort,propSort,identity,quotMajor]
    «prefix» := [propSort,propSort,propSort,identity], tail := [], ctorArgs := [propSort,propSort,typeSort]
    major := quotMajor, constructorApp := quotMajor, fn := identity, x := typeSort }
  apply QuotientRows.ReductionWith.red_quot_ind w
  · exact ⟨rfl,rfl,by decide,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,by decide,rfl,rfl,rfl⟩
  · rfl
  · exact Or.inl rfl
  · refine ⟨propSort,propSort,propSort,propSort,?_,?_,fun ne => (ne rfl).elim,?_,?_,fun ne => (ne rfl).elim⟩
    · exact .get_prev [propSort,propSort,propSort] _ _ _ (by decide)
        (.get_prev [propSort,propSort] _ _ _ (by decide)
          (.get_prev [propSort] _ _ _ (by decide) (.get_last [] _ _ rfl)))
    · exact .get_prev [propSort,propSort] _ _ _ (by decide)
        (.get_prev [propSort] _ _ _ (by decide) (.get_last [] _ _ rfl))
    · exact .get_prev [propSort,propSort,propSort] _ _ _ (by decide)
        (.get_prev [propSort,propSort] _ _ _ (by decide) (.get_last [propSort] _ _ rfl))
    · exact .get_prev [propSort,propSort] _ _ _ (by decide) (.get_last [propSort] _ _ rfl)
  · refine ⟨?_,rfl,rfl,?_,Or.inl rfl,?_,rfl,?_,rfl⟩
    · exact constSpine 0 [.zero] w.args
    · exact .get_last [propSort,propSort,propSort] _ _ rfl
    · exact constSpine 1 [.zero] w.ctorArgs
    · exact .get_last [propSort,propSort] _ _ rfl
  · exact ⟨rfl,rfl⟩

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (names : Names) (env : ConLeche.Env) (m : EnvModel V env),
      EnvironmentAgreement quotEnv names env ∧ QuotientLiftAgreement quotEnv names ∧ QuotientIndAgreement quotEnv names ∧ (∀ φ : ConLeche.Name → Nat, Rules.RulesInputs m φ) ∧
      QuotientRows.Reduction quotEnv (Red quotEnv) (DefEq quotEnv) .ind quotIndCall (.app identity typeSort) := by
  obtain ⟨m⟩ := modeled V
  refine ⟨names,target,m.normalize,agrees,?_,indPin,rulesInputsS_of m.normalize m.normalize_offBase,callReduces _⟩
  constructor <;> rintro c q ⟨_,addr,lt,_,_,_⟩ <;> change c < 2 at lt
  all_goals rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> first | rfl | cases addr

end VLean.CoreSoundness.QuotientWitness
