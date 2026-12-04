import Spec.CoreSoundness.Model
import ConLeche.Model.Fold

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core VLean.Inclusion ConLeche.Model ConLeche.SetTheory ConLeche.Sem

private def cv : ConLeche.ConstantVal :=
  ⟨.num .anonymous 0, [], .sort (.succ .zero)⟩
private def decl : ConLeche.ConstantInfo := .defnInfo cv (.sort .zero) .abbrev
private def target := ConLeche.Env.empty.consC decl

private theorem targetWF : ConLeche.EnvWF target := by
  apply ConLeche.EnvWF.cons (c := decl) (by decide) _ _
    (ConLeche.IndWF.of_not_ind (fun _ _ h => nomatch h))
    (ConLeche.CtorWF.of_not_ctor (fun _ _ _ _ h => nomatch h))
    (ConLeche.RuleWF.of_not_rec (fun _ _ _ _ _ h => nomatch h))
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
    · intro _ _ _ he; cases he; exact ⟨rfl,rfl,rfl,rfl⟩
    · intro _ _ _ _ _ he; cases he

private theorem targetModel (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) := by
  let m : EnvModel V ConLeche.Env.empty := EnvModel.empty
  let L : List Nat → V := fun _ => univ 0
  have fresh : ConLeche.Env.empty.find? decl.name = none := rfl
  have ty : ConstTy (MWith m.M decl.name L) decl := by
    intro vals _
    rw [MWith_self]
    exact ⟨⟨by trivial, IsTy_univ 1⟩, univ_mem_univ 0⟩
  have val : Defn (MWith m.M decl.name L) decl := by
    intro _ _ _ he vals
    cases he
    rw [MWith_self]
    exact ⟨rfl, trivial⟩
  obtain ⟨newModel, _, _⟩ := harvestCons m (c₀ := decl) L fresh targetWF (by decide)
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) ty val
    (by intro name _ c found
        rw [ConLeche.Env.consC, ConLeche.Env.find?_cons] at found
        split at found <;> cases found)
    (ownedLawsS_fresh m fresh targetWF (by decide) (by decide) (fun _ _ _ _ _ h => nomatch h))
    (fun _ h => (by cases h))
  exact ⟨newModel⟩

private def source : Environment where
  kind := fun _ => .definition
  natOpClass := fun _ => 0
  eliminator := fun _ => false
  eagerReduce := fun _ => false
  constType c n t p := c = 0 ∧ n = 0 ∧ t = .sort (.succ .zero) ∧ p = 0
  constValue c v p := c = 0 ∧ v = .sort .zero ∧ p = 0

private def names : Names := ⟨fun i => .num .anonymous i, fun i => .num .anonymous i⟩

private theorem agreement : EnvironmentAgreement source names target := by
  constructor
  · rintro c n p t ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨decl, rfl,rfl,.nil,rfl⟩
  · rintro c n p t v ⟨rfl,rfl,rfl,rfl⟩ ⟨_,rfl,_⟩ _ _
    exact ⟨cv,.abbrev,rfl⟩

theorem modelWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ EnvironmentAgreement source names env ∧
      Red source (.const 0 []) (.sort .zero) ∧
      Check source (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Infer source (.const 0 []) (.sort (.succ .zero)) := by
  refine ⟨source,names,target,targetModel V,agreement,?_,?_,?_⟩
  · exact .red_delta 0 0 0 [] (.sort .zero) (.sort (.succ .zero)) _ rfl rfl rfl
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩
  · apply Check.check_lam (d := 0) (opened := .fvar 0 (.sort .zero))
      (s := .sort (.succ .zero)) (u := .succ .zero)
    · decide
    · exact .inst_var _ _ _ _ rfl (by decide) (by decide) (.get_last [] _ 0 rfl)
    · exact .check_sort _ ⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact .check_fvar _ _ ⟨rfl,rfl⟩
    · exact .abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)
    · decide
    · exact ⟨rfl,rfl⟩
  · exact .infer_const 0 0 0 [] _ _ rfl ⟨rfl,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩

end VLean.CoreSoundness
