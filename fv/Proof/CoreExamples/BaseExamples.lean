import Proof.CoreSoundness.FamilyInduction
import Proof.CoreExamples.NaturalExamples
import Proof.CoreSoundness.RowViews
import Proof.CoreSoundness.WitnessData.FamilyFacts
import Proof.CoreSoundness.QuotientWitness
import Spec.Rules.StructureRows
import Proof.CoreSoundness.WitnessData.Basics
import Proof.CoreExamples.StringExamples

set_option autoImplicit false

namespace VLean.Core.Examples.BaseExamples

private theorem openVar (x : Expr) (hx : x.lbr = 0) : Inst (.bvar 0) [x] 0 x := by
  apply Inst.inst_var
  · simp [arrayLbr, hx]
  · decide
  · simp
  · exact Get.get_last [] x 0 rfl

private theorem atomicShape (e : Expr) (h : ∀ f a : Expr, e ≠ .app f a)
    (allowed : otherHead e []) : Shape env e :=
  .shape_other e e [] (.spine_head e h) allowed

private theorem normZero : LNorm .zero .zero :=
  .lnorm_atom _ _ 0 (.loffset_base _ (by intro u h; cases h)) (Or.inl rfl)

private theorem sortShape : Shape env propSort :=
  atomicShape _ (by intro f a h; cases h) trivial

private theorem fvarShape (i : Nat) (t : Expr) : Shape env (.fvar i t) :=
  atomicShape _ (by intro f a h; cases h) trivial

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out := by
  intro h
  cases h with
  | inst_skip _ _ _ _ bound => exact (by decide : ¬((Expr.bvar 1).lbr ≤ 0)) bound
  | inst_var _ _ _ _ _ _ inside _ => exact (by decide : ¬(1 - 0 < [propSort].length)) inside

theorem noSortReduction (out : Expr) :
    ¬ VLean.CoreSoundness.Red env propSort out := by
  intro h
  generalize he : propSort = e at h
  induction h using VLean.Core.Induction.Red.rec (motive_2 := fun _ _ _ => True) with
  | red_trans _ _ _ _ _ _ first _ => exact first he
  | _ => first | trivial | cases he

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) := by
  have scope := AbstractionScope.snoc [] 0 propSort (.nil 1)
  exact .abs_lam _ _ _ _ _ _ _ scope (.abs_skip _ _ _ _ scope (by decide))
    (.abs_hit 0 0 _ _ 0 1 scope (.get_last [] _ 0 rfl))

theorem checkLet :
    VLean.CoreSoundness.Check env (.letE typeSort propSort (.bvar 0)) typeSort := by
  exact .check_let _ _ _ propSort _ _ typeSort (.succ (.succ .zero)) (openVar _ rfl)
    (.check_sort _ ⟨rfl, rfl⟩) (Or.inl rfl) (.check_sort _ ⟨rfl, rfl⟩)
    (fun h => (h rfl).elim) (.check_sort _ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) :=
  .inst_proj _ _ _ _ _ _ rfl (openVar _ rfl)

theorem compareFreeProjection :
    VLean.CoreSoundness.DefEq env (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true := by
  have sp : Spine (.fvar 0 propSort) (.fvar 0 propSort) [] := .spine_head _ (fun _ _ h => nomatch h)
  have st : VLean.CoreSoundness.Stuck env (.fvar 0 propSort) true := .stuck_fvar _ _ _ _ rfl sp
  have ns : VLean.CoreSoundness.Normal env (.proj 2 3 (.fvar 0 propSort)) 1 :=
    .normal_proj _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => nomatch h))
      (.normal_stuck _ _ _ (Or.inl rfl) st) sp trivial
  exact .defeq_proj _ _ _ _ true _ (fun ne => (ne rfl).elim) ns ns ⟨rfl,rfl,Or.inr rfl⟩

theorem cheapProjection : VLean.CoreSoundness.Normal natEnv (.proj 2 3 (.const 7 [])) 1 := by
  have sp : Spine (.const 7 []) (.const 7 []) [] := .spine_head _ (fun _ _ h => nomatch h)
  have shape : Shape natEnv (.const 7 []) :=
    .shape_const _ _ _ _ sp rfl (by simp) (by simp)
  exact .normal_proj _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => nomatch h))
    (.normal_shape _ _ (Or.inl rfl) shape) sp (by intro eq; cases eq)

theorem partialRecursor : VLean.CoreSoundness.Normal recEnv (.const 8 []) 2 :=
  .normal_partial_rec _ _ 8 1 0 2 [] [] (Or.inr rfl)
    (.spine_head _ (fun _ _ h => nomatch h)) rfl rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide)

theorem partialAppliedRecursor : VLean.CoreSoundness.Normal recEnv (.app (.const 8 []) propSort) 1 :=
  .normal_partial_rec _ _ 8 1 0 2 [] [propSort] (Or.inl rfl)
    (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) rfl rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide)

theorem partialQuotientInd : VLean.CoreSoundness.Normal quotEnv (.const 0 [.zero]) 1 :=
  .normal_partial_quot _ _ _ _ [] false (Or.inl rfl)
    (.spine_head _ (fun _ _ h => nomatch h)) rfl (by decide)

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ VLean.CoreSoundness.Check source (.natLit n) ty :=
  by
  intro h
  cases h with
  | check_nat _ _ _ _ bound _ _ _ _ =>
    change (n.log2 / 8 + 1 + 7) / 8 ≤ 16777216 at bound
    omega

theorem compareUnfoldedPrimitive : VLean.CoreSoundness.DefEq fallbackEnv (.const 3 []) fallbackBody false :=
  by
  apply VLean.CoreSoundness.DefEq.defeq_delta_nat (env := fallbackEnv) 3 1 fallbackBody (primitiveType 3) _ _ fallbackBody fallbackBody [] false false
    (by decide) (by decide) ⟨rfl,rfl,rfl⟩ ⟨by decide,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl)
    rfl (by decide) (by simp) (.inl rfl) (by simp) (by simp) (.inr ⟨rfl,by decide⟩) _ ⟨rfl,rfl,.inl rfl⟩
  intro _
  exact .normal_shape _ _ (.inr rfl) (.shape_const _ 8 [] [] (.spine_head _ (fun _ _ h => nomatch h))
    rfl (by simp) (by simp))

theorem unfoldRightOperand :
    VLean.CoreSoundness.Red fallbackEnv (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) :=
  .red_delta_nat_right 3 1 _ (primitiveType 3) _ _ _ (.natLit 1) ⟨[1],by decide⟩ true
    (by decide) (by decide) ⟨rfl,rfl,rfl⟩ ⟨by decide,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl)
    false (by simp) (fun _ => rfl) false (by simp) (fun _ => rfl) false (by simp) (fun _ => rfl)
    (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h))) ⟨rfl,rfl⟩

theorem compareReducedPrimitive :
    VLean.CoreSoundness.DefEq natConstructorEnv (.natLit 2) (.app (.const 2 []) (.natLit 1)) true :=
  by
  let one : Primitive.Literal := ⟨[1],by decide⟩
  have expand : VLean.CoreSoundness.Red natConstructorEnv (.natLit 2) (.app (.const 2 []) (.natLit 1)) :=
    .red_nat_succ ⟨[2],by decide⟩ one one 2 1 _ (by unfold natBounded; decide)
      rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil rfl)
      rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩
  exact .defeq_red_ev _ _ _ _ (.natLit 2) propSort propSort propSort .zero true true false false
    expand (by simp) (fun _ => rfl) (by simp) (fun _ => rfl) (.inl rfl)
    (.inl (.nat_safe_red _ _ (VLean.CoreSoundness.ofRawNatReduction ⟨1,1,_,rfl,⟨by decide,rfl,rfl,rfl⟩⟩ packSuccessor) ⟨rfl,rfl⟩))
    (fun h => nomatch h.2.2) (by simp) (by simp) (by simp) (fun _ => rfl)
    (.inl rfl) (by simp) (by simp) ⟨rfl,rfl,.inr rfl⟩

theorem normalizeIMax :
    LNorm (.imax .zero .zero) .zero := by
  have offset : LOffset .zero .zero 0 := .loffset_base _ (by intro u h; cases h)
  exact .lnorm_imax _ _ _ _ _ _ _ _ 0 0 (.loffset_base _ (by intro u h; cases h))
    normZero normZero (.limax_zero_r _) offset offset

theorem constantLevels :
    VLean.CoreSoundness.DefEq env (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true := by
  apply VLean.CoreSoundness.DefEq.defeq_const (strict := true)
  · intro h
    contradiction
  · exact .lvleqa_snoc [] [] _ _ .zero .lvleqa_nil (Or.inr ⟨normalizeIMax, normZero⟩)
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    VLean.CoreSoundness.Check env (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      VLean.CoreSoundness.Infer env (.lam propSort body) (.pi propSort (.bvar 0)) := by
  let f := Expr.fvar 0 (.pi propSort (.bvar 0))
  let x := Expr.fvar 1 propSort
  have opened : Inst (.app f (.bvar 0)) [x] 0 (.app f x) :=
    .inst_app _ _ _ _ _ _ rfl (.inst_skip _ _ _ rfl (by decide)) (openVar _ rfl)
  have body : VLean.CoreSoundness.Check env (.app f x) x :=
    .check_app _ _ _ propSort (.bvar 0) propSort _ (.check_fvar _ _ ⟨rfl, rfl⟩)
      (Or.inl rfl) (.check_fvar _ _ ⟨rfl, rfl⟩) (fun h => (h rfl).elim)
      (openVar _ rfl) ⟨rfl, rfl⟩
  have abstracted : Abs x [x] 1 0 (.bvar 0) :=
    .abs_hit 1 0 propSort _ 1 0 (.snoc [] 1 _ (.nil 2)) (.get_last [] _ 0 rfl)
  constructor
  · exact .check_lam _ _ _ _ _ _ 1 (.succ .zero) (by decide) opened
      (.check_sort _ ⟨rfl, rfl⟩) (Or.inl rfl) body abstracted (by decide) ⟨rfl, rfl⟩
  · exact .infer_lam _ _ _ _ _ 1 (by decide) opened (.infer_check _ _ body ⟨rfl, rfl⟩)
      abstracted (by decide) ⟨rfl, rfl⟩

theorem equivalentSorts :
    VLean.CoreSoundness.DefEq env (.sort (.imax .zero .zero)) propSort true := by
  exact .defeq_sort _ _ .zero true true normalizeIMax normZero ⟨rfl, rfl, Or.inr rfl⟩

theorem equivalentProducts :
    VLean.CoreSoundness.DefEq env (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true := by
  let x := Expr.fvar 0 (.sort (.imax .zero .zero))
  exact .defeq_pi _ _ _ _ x x 0 true true (fun _ => equivalentSorts) (by decide)
    (by decide) (openVar _ rfl) (openVar _ rfl) (fun h => (h rfl).elim)
    ⟨rfl, rfl, Or.inr rfl⟩

theorem multiplyLiterals : VLean.CoreSoundness.Red arithmeticEnv (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  multiplicationFires

theorem powerWithinCap : VLean.CoreSoundness.Red arithmeticEnv (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) :=
  squareTwo


theorem deltaProp :
    VLean.CoreSoundness.Red env (.const 0 []) propSort := by
  apply VLean.Core.Induction.Red.red_delta 0 0 1 [] propSort typeSort
  · rfl
  · rfl
  · rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact .linsts_skip _ _ rfl rfl
  · exact ⟨rfl, rfl⟩

theorem deltaEquality :
    VLean.CoreSoundness.DefEq env (.const 0 []) propSort true := by
  exact .defeq_red _ _ _ true true false deltaProp (by simp) (fun _ => rfl)
    (fun _ => sortShape) ⟨rfl, rfl, Or.inr rfl⟩

theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    VLean.CoreSoundness.DefEq env (.lam (.const 0 []) (.app f (.bvar 0))) f true := by
  let f := Expr.fvar 0 (.pi propSort propSort)
  apply VLean.CoreSoundness.DefEq.defeq_eta (head := f) (args := []) (ty := .pi propSort propSort)
    (a' := propSort) (b := propSort) (d := 1) (strict := true)
    (s' := .app f (.fvar 1 (.const 0 []))) (u := propSort) (expected := propSort) (comparisonMode := false)
  · exact .spine_head _ (by intro g x h; cases h)
  · trivial
  · rfl
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact fun _ => deltaEquality
  · decide
  · decide
  · exact .inst_app _ _ _ _ _ _ rfl (.inst_skip _ _ _ rfl (by decide)) (openVar _ rfl)
  · exact fun h => (h rfl).elim
  · exact .check_app _ _ _ _ _ _ _ (.check_fvar _ _ ⟨rfl,rfl⟩) (.inl rfl)
      (.check_fvar _ _ ⟨rfl,rfl⟩) (fun _ => deltaEquality)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩
  · exact .inst_skip _ _ _ rfl (by decide)
  · exact fun h => (h rfl).elim
  · exact .normal_shape _ _ (Or.inr rfl) (fvarShape _ _)
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    VLean.CoreSoundness.DefEq env (.fvar 1 p) (.fvar 2 q) true := by
  let p := Expr.fvar 0 propSort
  apply VLean.CoreSoundness.DefEq.defeq_irrel (p := p) (q := .letE propSort p (.bvar 0)) (s := propSort) (l := .zero) (strict := true)
  · decide
  · decide
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · rfl
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · intro _
    apply VLean.CoreSoundness.DefEq.defeq_symm (strict := true)
    · exact .defeq_red _ p p true true false (.red_zeta _ _ _ _ (openVar p rfl) ⟨rfl, rfl⟩)
        (by simp) (fun _ => rfl) (fun _ => fvarShape _ _) ⟨rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, Or.inr rfl⟩
  · exact .normal_shape _ _ (Or.inl rfl) (fvarShape _ _)
  · exact .normal_shape _ _ (Or.inl rfl) (fvarShape _ _)
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem compareUnitVariables :
    VLean.CoreSoundness.StructureEquality rowEnv unitDeclarations .unit
      (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true :=
  by
  let ty := Expr.const 10 []
  have head (i : Nat) : Spine (.fvar i ty) (.fvar i ty) [] := .spine_head _ (fun _ _ h => nomatch h)
  have noDelta (i : Nat) : StructureRows.DeltaFree rowEnv (.fvar i ty) := ⟨_,[],head i,trivial⟩
  have normal (i : Nat) : VLean.CoreSoundness.Normal rowEnv (.fvar i ty) 2 :=
    .normal_stuck _ _ true (.inr rfl) (.stuck_fvar _ _ _ [] rfl (head i))
  exact .defeq_unit _ _ ty ty ty 10 9 2 [] [] true true (noDelta 0) (noDelta 1)
    rfl (.spine_head _ (fun _ _ h => nomatch h)) ⟨rfl,rfl,rfl⟩ (.infer_fvar _ _ ⟨rfl,rfl⟩)
    (.inl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ (.infer_fvar _ _ ⟨rfl,rfl⟩)
    (by simp) (normal 0) (normal 1) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩

end VLean.Core.Examples.BaseExamples
