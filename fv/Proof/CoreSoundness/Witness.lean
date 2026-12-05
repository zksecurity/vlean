import Proof.CoreSoundness.TermScope
import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.BaseInduction
import Spec.CoreSoundness.Agreements.Environment
import ConLeche.Model.Fold

set_option autoImplicit false

namespace VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.SetTheory ConLeche.Sem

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
  stringAddress _ := none
  quotAddress _ := none
  slotPrivate _ := false
  recData _ _ _ _ := False
  slotType _ := .sort .zero
  natAddress _ := false
  boolCtorAddress _ := none
  natCtorAddress _ := none
  natOpClass := fun _ => 0
  eliminator := fun _ => false
  eagerReduce := fun _ => false
  constType c n t p := c = 0 ∧ n = 0 ∧ t = .sort (.succ .zero) ∧ p = 0
  constValue c v p := c = 0 ∧ v = .sort .zero ∧ p = 0

private def names : Names := ⟨fun i => .num .anonymous i, fun i => .num .anonymous i⟩

private theorem agreement : EnvironmentAgreement source names target := by
  constructor
  · intro c p t k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ addr; cases addr
  · intro _ _ _ _ address; cases address
  · intro _ _ _ h; contradiction
  · rintro _ _ _ _ ⟨h,_⟩; contradiction
  · intro _ _ _ h; contradiction
  · rintro c n p t ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨decl, rfl,rfl,.nil,rfl⟩
  · rintro c n p t v ⟨rfl,rfl,rfl,rfl⟩ ⟨_,rfl,_⟩ _
    exact ⟨cv,.abbrev,rfl⟩

theorem witnessDerivations (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env),
      Nonempty (ConLeche.Model.EnvModel V env) ∧ CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      Red source (.const 0 []) (.sort .zero) ∧
      Check source (.lam (.sort .zero) (.bvar 0)) (.pi (.sort .zero) (.sort .zero)) ∧
      Infer source (.const 0 []) (.sort (.succ .zero)) ∧
      DefEq source (.lam (.sort .zero) (.letE (.sort .zero) (.bvar 0) (.bvar 0)))
        (.lam (.sort .zero) (.bvar 0)) true ∧
      Check source (.fvar 0 (.sort .zero)) (.sort .zero) ∧
      TermScoped (fun i => i < 1) (.fvar 0 (.sort .zero)) := by
  refine ⟨source,names,target,targetModel V,emptyAgreement agreement (fun _ _ _ _ h => h.elim) (fun _ => rfl),?_,?_,?_,?_,?_,?_⟩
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

  · let a := Expr.sort .zero
    let x := Expr.fvar 0 a
    have varOp : Inst (.bvar 0) [x] 0 x :=
      .inst_var _ _ _ _ rfl (by decide) (by decide) (.get_last [] _ 0 rfl)
    have cx : Check source x a := .check_fvar _ _ ⟨rfl,rfl⟩
    have varShape : Shape source x := .shape_other _ _ [] (.spine_head _ (by intro _ _ he; simp [x] at he)) trivial
    apply DefEq.defeq_lam (s' := .letE a x (.bvar 0)) (t' := x) (d := 0)
      (strict := true) (u := a) (v := a) (comparisonMode := false)
    · exact fun ne => (ne rfl).elim
    · decide
    · decide
    · exact .inst_let _ _ _ _ _ _ _ _ rfl (.inst_skip _ _ _ rfl (by decide)) varOp (.inst_skip _ _ _ rfl (by decide))
    · exact varOp
    · exact fun _ => .defeq_red _ _ _ true true false (.red_zeta _ _ _ _ varOp ⟨rfl,rfl⟩)
        (by simp) (fun _ => rfl) (fun _ => varShape) ⟨rfl,rfl,Or.inr rfl⟩
    · exact fun _ => .check_let _ _ _ _ _ _ _ _ varOp (.check_sort _ ⟨rfl,rfl⟩)
        (Or.inl rfl) cx (fun ne => (ne rfl).elim) cx ⟨rfl,rfl⟩
    · exact fun _ => cx
    · exact fun _ ne => (ne rfl).elim
    · exact ⟨rfl,rfl,Or.inr rfl⟩
  · exact .check_fvar _ _ ⟨rfl,rfl⟩
  · exact ⟨by decide,rfl,by decide,trivial⟩

end VLean.CoreSoundness
