import Proof.CoreSoundness.RowViews
import Spec.CoreExamples.StandaloneExamples
import Proof.CoreExamples.NaturalExamples
import Proof.CoreSoundness.QuotientWitness
import Spec.Rules.StructureRows
import Spec.CoreExamples.Examples
import Spec.CoreExamples.StringExamples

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

theorem betaIdentity :
    Red env (.app identity propSort) propSort := by
  exact .red_beta _ _ _ _ (openVar _ rfl) ⟨rfl, rfl⟩

theorem deltaProp :
    Red env (.const 0 []) propSort := by
  apply VLean.Core.Induction.Red.red_delta 0 0 1 [] propSort typeSort
  · rfl
  · rfl
  · rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · exact .linsts_skip _ _ rfl rfl
  · exact ⟨rfl, rfl⟩

theorem checkIdentity :
    Check env identity identityType := by
  apply Check.check_lam (d := 0) (opened := .fvar 0 typeSort)
    (s := .sort (.succ (.succ .zero))) (u := .succ (.succ .zero))
  · decide
  · exact openVar _ rfl
  · exact .check_sort _ ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact .check_fvar _ _ ⟨rfl, rfl⟩
  · exact .abs_skip _ _ _ _ (.snoc [] 0 _ (.nil 1)) (by decide)
  · decide
  · exact ⟨rfl, rfl⟩

theorem inferIdentityApp :
    Infer env (.app identity propSort) typeSort := by
  apply Infer.infer_app (ft := identityType) (a := typeSort) (b := typeSort)
  · exact .infer_check _ _ checkIdentity ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact .inst_skip _ _ _ rfl (by decide)
  · exact ⟨rfl, rfl⟩

theorem deltaEquality :
    DefEq env (.const 0 []) propSort true := by
  exact .defeq_red _ _ _ true true false deltaProp (by simp) (fun _ => rfl)
    (fun _ => sortShape) ⟨rfl, rfl, Or.inr rfl⟩

theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    DefEq env (.lam (.const 0 []) (.app f (.bvar 0))) f true := by
  let f := Expr.fvar 0 (.pi propSort propSort)
  apply DefEq.defeq_eta (head := f) (args := []) (ty := .pi propSort propSort)
    (a' := propSort) (b := propSort) (d := 1) (strict := true)
    (s' := .app f (.fvar 1 (.const 0 [])))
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
  · exact .normal_shape _ _ (Or.inr rfl) (fvarShape _ _)
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem binderEquality :
    let a := Expr.const 0 []
    let leftBody := Expr.letE a (.bvar 0) (.bvar 0)
    let z := Expr.fvar 0 a
    Inst leftBody [z] 0 (.letE a z (.bvar 0)) ∧
      Inst (.bvar 0) [z] 0 z ∧
      DefEq env (.lam a leftBody) (.lam propSort (.bvar 0)) true := by
  let a := Expr.const 0 []
  let z := Expr.fvar 0 a
  have left : Inst (.letE a (.bvar 0) (.bvar 0)) [z] 0 (.letE a z (.bvar 0)) :=
    .inst_let _ _ _ _ _ _ _ _ rfl (.inst_skip _ _ _ rfl (by decide))
      (openVar _ rfl) (.inst_skip _ _ _ rfl (by decide))
  refine ⟨left, openVar z rfl, ?_⟩
  apply DefEq.defeq_lam (d := 0) (strict := true) (s' := .letE a z (.bvar 0)) (t' := z)
  · exact fun _ => deltaEquality
  · decide
  · decide
  · exact left
  · exact openVar z rfl
  · intro _
    exact .defeq_red _ z z true true false (.red_zeta _ _ _ _ (openVar _ rfl) ⟨rfl, rfl⟩)
      (by simp) (fun _ => rfl) (fun _ => fvarShape _ _) ⟨rfl, rfl, Or.inr rfl⟩
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    DefEq env (.fvar 1 p) (.fvar 2 q) true := by
  let p := Expr.fvar 0 propSort
  apply DefEq.defeq_irrel (p := p) (q := .letE propSort p (.bvar 0)) (s := propSort) (l := .zero) (strict := true)
  · decide
  · decide
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · rfl
  · exact .infer_fvar _ _ ⟨rfl, rfl⟩
  · intro _
    apply DefEq.defeq_symm (strict := true)
    · exact .defeq_red _ p p true true false (.red_zeta _ _ _ _ (openVar p rfl) ⟨rfl, rfl⟩)
        (by simp) (fun _ => rfl) (fun _ => fvarShape _ _) ⟨rfl, rfl, Or.inr rfl⟩
    · exact ⟨rfl, rfl, Or.inr rfl⟩
  · exact .normal_shape _ _ (Or.inl rfl) (fvarShape _ _)
  · exact .normal_shape _ _ (Or.inl rfl) (fvarShape _ _)
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem normalizeIMax :
    LNorm (.imax .zero .zero) .zero := by
  have offset : LOffset .zero .zero 0 := .loffset_base _ (by intro u h; cases h)
  exact .lnorm_imax _ _ _ _ _ _ _ _ 0 0 (.loffset_base _ (by intro u h; cases h))
    normZero normZero (.limax_zero_r _) offset offset

theorem constantLevels :
    DefEq env (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true := by
  apply DefEq.defeq_const (strict := true)
  · intro h
    contradiction
  · exact .lvleqa_snoc [] [] _ _ .zero .lvleqa_nil (Or.inr ⟨normalizeIMax, normZero⟩)
  · exact ⟨rfl, rfl, Or.inr rfl⟩

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out := by
  intro h
  cases h with
  | inst_skip _ _ _ _ bound => exact (by decide : ¬((Expr.bvar 1).lbr ≤ 0)) bound
  | inst_var _ _ _ _ _ _ inside _ => exact (by decide : ¬(1 - 0 < [propSort].length)) inside

theorem noSortReduction (out : Expr) :
    ¬ Red env propSort out := by
  intro h
  generalize he : propSort = e at h
  induction h using VLean.Core.Induction.Red.rec (motive_2 := fun _ _ _ => True) with
  | red_trans _ _ _ _ _ _ first _ => exact first he
  | _ => first | trivial | cases he

theorem inferUniverseArgument :
    Infer env (.const 1 [.zero]) propSort := by
  apply Infer.infer_const 1 1 2 [.zero] (.sort (.param 0))
  · rfl
  · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ 0 rfl))
  · exact ⟨rfl, rfl⟩

theorem checkConvertibleArgument :
    Check env (.app (.fvar 0 (.pi propSort propSort)) (.fvar 1 (.const 0 []))) propSort := by
  apply Check.check_app (ft := .pi propSort propSort) (a := propSort)
    (b := propSort) (a' := .const 0 [])
  · exact .check_fvar _ _ ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact .check_fvar _ _ ⟨rfl, rfl⟩
  · exact fun _ => deltaEquality
  · exact .inst_skip _ _ _ rfl (by decide)
  · exact ⟨rfl, rfl⟩

theorem nonStrictDefinitionEquality :
    DefEq env (.const 0 []) (.const 0 []) false := by
  exact .defeq_const 0 [] [] false false (fun _ => rfl) .lvleqa_nil
    ⟨rfl, rfl, Or.inl rfl⟩

theorem checkConstantTypes :
    Check env (.const 0 []) typeSort ∧ Check env (.const 1 [.zero]) propSort := by
  constructor
  · exact .check_const 0 0 1 [] typeSort typeSort rfl
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl, rfl⟩
  · exact .check_const 1 1 2 [.zero] (.sort (.param 0)) propSort rfl
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ 0 rfl))) ⟨rfl, rfl⟩

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    Check env (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      Infer env (.lam propSort body) (.pi propSort (.bvar 0)) := by
  let f := Expr.fvar 0 (.pi propSort (.bvar 0))
  let x := Expr.fvar 1 propSort
  have opened : Inst (.app f (.bvar 0)) [x] 0 (.app f x) :=
    .inst_app _ _ _ _ _ _ rfl (.inst_skip _ _ _ rfl (by decide)) (openVar _ rfl)
  have body : Check env (.app f x) x :=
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

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) := by
  have scope := AbstractionScope.snoc [] 0 propSort (.nil 1)
  exact .abs_lam _ _ _ _ _ _ _ scope (.abs_skip _ _ _ _ scope (by decide))
    (.abs_hit 0 0 _ _ 0 1 scope (.get_last [] _ 0 rfl))

theorem instantiateUnderLambda :
    Inst (.lam propSort (.bvar 1)) [typeSort] 0 (.lam propSort typeSort) := by
  exact .inst_lam _ _ _ _ _ _ rfl (.inst_skip _ _ _ rfl (by decide))
    (.inst_var 1 _ _ 1 rfl (by decide) (by decide) (.get_last [] _ 0 rfl))

theorem checkProduct :
    Check env (.pi propSort propSort) typeSort := by
  exact .check_pi _ _ propSort _ _ 0 (.succ .zero) (.succ .zero) _ (by decide)
    (.inst_skip _ _ _ rfl (by decide)) (.check_sort _ ⟨rfl, rfl⟩) (Or.inl rfl)
    (.check_sort _ ⟨rfl, rfl⟩) (Or.inl rfl) (.limax_same _) ⟨rfl, rfl⟩

theorem checkLet :
    Check env (.letE typeSort propSort (.bvar 0)) typeSort := by
  exact .check_let _ _ _ propSort _ _ typeSort (.succ (.succ .zero)) (openVar _ rfl)
    (.check_sort _ ⟨rfl, rfl⟩) (Or.inl rfl) (.check_sort _ ⟨rfl, rfl⟩)
    (fun h => (h rfl).elim) (.check_sort _ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩

theorem equivalentSorts :
    DefEq env (.sort (.imax .zero .zero)) propSort true := by
  exact .defeq_sort _ _ .zero true true normalizeIMax normZero ⟨rfl, rfl, Or.inr rfl⟩

theorem equivalentProducts :
    DefEq env (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true := by
  let x := Expr.fvar 0 (.sort (.imax .zero .zero))
  exact .defeq_pi _ _ _ _ x x 0 true true (fun _ => equivalentSorts) (by decide)
    (by decide) (openVar _ rfl) (openVar _ rfl) (fun h => (h rfl).elim)
    ⟨rfl, rfl, Or.inr rfl⟩

theorem reflexiveLambda : DefEq env identity identity true := by
  let z := Expr.fvar 0 typeSort
  exact .defeq_lam _ _ _ _ z z 0 true true (fun ne => (ne rfl).elim) (by decide)
    (by decide) (openVar _ rfl) (openVar _ rfl) (fun ne => (ne rfl).elim) ⟨rfl,rfl,Or.inr rfl⟩

theorem terminalBeta : DefEq env (.app identity propSort) propSort false := by
  exact .defeq_red_ev _ _ _ propSort propSort propSort propSort propSort .zero true false false false
    betaIdentity (by simp) (fun _ => rfl) (by simp) (fun _ => rfl) (Or.inl rfl)
    (Or.inr ⟨rfl, by simp [propSort, primitiveClass]⟩)
    (fun _ => .normal_shape _ _ (Or.inr rfl) sortShape) (by simp) (by simp) (by simp)
    (fun _ => rfl) (Or.inl rfl) (by simp) (by simp) ⟨rfl,rfl,Or.inl rfl⟩

theorem checkTwoLimbNatural : Check natEnv (.natLit 16777216) (.const 0 []) :=
  .check_nat _ _ _ _ (by unfold natBounded; decide) rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

theorem inferZeroLiteral : Infer natEnv (.natLit 0) (.const 0 []) :=
  .infer_nat _ _ _ _ (by unfold natBounded; decide) rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

theorem checkUnicodeString : Check stringEnv (.strLit "λ") (.const 0 []) :=
  .check_string _ 0 1 _ rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

theorem inferUnicodeString : Infer stringEnv (.strLit "λ") (.const 0 []) :=
  .infer_string _ 0 1 _ rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

theorem compareUnicodeString : DefEq stringEnv (.strLit "λ")
    (.app (.const 1 []) (charCons 'λ' charNil)) true := by
  have chars : StringList stringEnv "λ" 1 charNil :=
    .string_list_nil _ 2 4 1 1 rfl ⟨rfl,by decide,rfl,rfl,rfl⟩ ⟨rfl,by decide,rfl,rfl,rfl⟩
  have full : StringList stringEnv "λ" 0 (charCons 'λ' charNil) :=
    .string_list_cons _ 3 4 5 1 1 1 _ _ chars ⟨rfl,by decide,rfl,rfl,rfl⟩
      ⟨rfl,by decide,rfl,rfl,rfl⟩ ⟨rfl,by decide,rfl,rfl,rfl⟩ rfl
  have ofList : stringConstant stringEnv 1 .ofList 0 1 := ⟨rfl,by decide,rfl,rfl,rfl⟩
  exact .defeq_string _ _ _ _ _ _ true _ (.string_expand _ _ _ _ _ full ofList checkUnicodeString)
    ofList (Or.inl rfl) (fun ne => (ne rfl).elim) ⟨rfl,rfl,Or.inr rfl⟩

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) :=
  .inst_proj _ _ _ _ _ _ rfl (openVar _ rfl)

theorem compareFreeProjection :
    DefEq env (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true := by
  have sp : Spine (.fvar 0 propSort) (.fvar 0 propSort) [] := .spine_head _ (fun _ _ h => nomatch h)
  have st : Stuck env (.fvar 0 propSort) true := .stuck_fvar _ _ _ _ rfl sp
  have ns : Normal env (.proj 2 3 (.fvar 0 propSort)) 1 :=
    .normal_proj _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => nomatch h))
      (.normal_stuck _ _ _ (Or.inl rfl) st) sp trivial
  exact .defeq_proj _ _ _ _ true _ (fun ne => (ne rfl).elim) ns ns ⟨rfl,rfl,Or.inr rfl⟩

theorem cheapProjection : Normal natEnv (.proj 2 3 (.const 7 [])) 1 := by
  have sp : Spine (.const 7 []) (.const 7 []) [] := .spine_head _ (fun _ _ h => nomatch h)
  have shape : Shape natEnv (.const 7 []) :=
    .shape_const _ _ _ _ sp rfl (by simp) (by simp)
  exact .normal_proj _ _ _ _ _ _ _ (.spine_head _ (fun _ _ h => nomatch h))
    (.normal_shape _ _ (Or.inl rfl) shape) sp (by intro eq; cases eq)

theorem oneEtaField : StructureRows.EtaFields (DefEq env) 3 (.fvar 0 propSort) true
    [.proj 3 0 (.fvar 0 propSort)] :=
  .eta_fields_snoc [] _ .eta_fields_nil (fun _ => rfl) (fun ne => (ne rfl).elim)

theorem universeEtaData : StructureRows.EtaData (Infer env) (Red env) propSort :=
  .eta_data _ ⟨typeSort, .succ .zero, .infer_sort _ ⟨rfl,rfl⟩, Or.inl rfl, rfl⟩

theorem partialRecursor : Normal recEnv (.const 8 []) 2 :=
  .normal_partial_rec _ _ 8 1 0 2 [] [] (Or.inr rfl)
    (.spine_head _ (fun _ _ h => nomatch h)) rfl rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide)

theorem partialAppliedRecursor : Normal recEnv (.app (.const 8 []) propSort) 1 :=
  .normal_partial_rec _ _ 8 1 0 2 [] [propSort] (Or.inl rfl)
    (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) rfl rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide)

theorem reduceQuotientInd : QuotientRows.Reduction quotEnv (Red quotEnv) (DefEq quotEnv) .ind
    quotIndCall (.app identity typeSort) :=
  VLean.CoreSoundness.QuotientWitness.callReduces _

theorem partialQuotientInd : Normal quotEnv (.const 0 [.zero]) 1 :=
  .normal_partial_quot _ _ _ _ [] false (Or.inl rfl)
    (.spine_head _ (fun _ _ h => nomatch h)) rfl (by decide)

theorem reduceSuccessorLiteral : Red natConstructorEnv (.app (.const 2 []) (.natLit 1)) (.natLit 2) :=
  packSuccessor

theorem addWithCarry :
    Red primitiveEnv (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) :=
  additionCarries

theorem compareUnequalNaturals :
    Red primitiveEnv (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) :=
  comparisonFires

theorem multiplyLiterals : Red arithmeticEnv (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  multiplicationFires

theorem levelSignsAndParameters : Zero (.imax (.param 0) .zero) ∧ Pos (.succ .zero) ∧
    LevelParams [.param 2] 2 :=
  ⟨.lz_imax _ _ .lz_zero, .lp_succ _, .lparams_snoc [] _ _ rfl (.lparams_nil _)⟩

theorem powerWithinCap : Red arithmeticEnv (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) :=
  squareTwo

theorem unfoldStuckAddition :
    Red fallbackEnv (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
      (.app (.app fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) :=
  fallbackStep

theorem stuckSuccessorEvidence :
    NatSafe natConstructorEnv (.app (.const 2 []) (.fvar 0 (.const 0 []))) (.fvar 0 (.const 0 [])) ∧
    Normal natConstructorEnv (.app (.const 2 []) (.fvar 0 (.const 0 []))) 2 :=
  by
  have st : Stuck natConstructorEnv (.app (.const 2 []) (.fvar 0 (.const 0 []))) false :=
    .stuck_succ _ _ _ true rfl rfl rfl false (by simp) (fun _ => rfl)
      (.stuck_fvar _ _ _ [] rfl (.spine_head _ (by intro f a eq; cases eq)))
  exact ⟨.nat_safe_stuck _ _ st ⟨rfl,rfl⟩, .normal_stuck _ _ _ (.inr rfl) st⟩

theorem comparePrimitiveApplications :
    DefEq primitiveEnv (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1))
      (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) true :=
  by
  have evidence := VLean.Core.Induction.NatSafe.nat_safe_red _ _ additionCarries ⟨rfl,rfl⟩
  exact .defeq_app_ev _ _ _ _ (.natLit 16777216) (.natLit 16777216) true true
    (by simp) (by simp) ⟨.inl evidence,.inl evidence,(fun h => nomatch h),(fun h => nomatch h)⟩ ⟨rfl,rfl,.inr rfl⟩

theorem projectFirstField :
    ProjectionRows.FieldReduction rowDeclarations.toDeclarations (Red rowEnv) (StringExpansion rowEnv) .field
      (.proj 10 0 (.app (.const 9 []) propSort)) propSort :=
  by
  apply ProjectionRows.ReductionWith.red_proj _ _ _ _ _ (.inl rfl) _ ⟨rfl,rfl⟩
  exact ⟨9,0,1,0,2,[],[propSort],⟨rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl⟩,
    .spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)),.get_last [] _ _ rfl,trivial⟩

private def exampleBuses : RecursorRows.Buses where
  red := Red rowEnv
  infer := Infer rowEnv
  eq := DefEq rowEnv
  stuck := Stuck rowEnv
  natSafe := NatSafe rowEnv
  etaMajor _ _ := False
  stringExpansion := StringExpansion rowEnv

theorem fireSingleRecursorItem :
    RecursorRows.IotaReduction rowEnv rowDeclarations exampleBuses
      (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort))
      (.app (.app identity typeSort) propSort) :=
  by
  let major := Expr.app (.const 9 []) propSort
  let w : RecursorRows.Row := ⟨8,9,2,0,[],[],[typeSort],[],[],major,major,[],[propSort],identity,identity⟩
  refine ⟨.ordinary,?_⟩
  apply RecursorRows.ReductionWith.red_iota _ _ w _ (.inl rfl) ⟨rfl,rfl,rfl,rfl⟩ (by change 0 = 15 → _; intro h; contradiction)
    (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) _ trivial ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,.spine_app _ _ _ [typeSort] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))),
      rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,.linsts_skip _ _ rfl rfl,rfl⟩

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ Check source (.natLit n) ty :=
  by
  intro h
  cases h with
  | check_nat _ _ _ _ bound _ _ _ =>
    change (n.log2 / 8 + 1 + 7) / 8 ≤ 16777216 at bound
    omega

theorem compareUnfoldedPrimitive : DefEq fallbackEnv (.const 3 []) fallbackBody false :=
  by
  apply DefEq.defeq_delta_nat (env := fallbackEnv) 3 1 fallbackBody (primitiveType 3) _ _ fallbackBody fallbackBody [] false false
    (by decide) (by decide) ⟨rfl,rfl,rfl⟩ ⟨by decide,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl)
    rfl (by decide) (by simp) (.inl rfl) (by simp) (by simp) (.inr ⟨rfl,by decide⟩) _ ⟨rfl,rfl,.inl rfl⟩
  intro _
  exact .normal_shape _ _ (.inr rfl) (.shape_const _ 8 [] [] (.spine_head _ (fun _ _ h => nomatch h))
    rfl (by simp) (by simp))

theorem unfoldRightOperand :
    Red fallbackEnv (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) :=
  .red_delta_nat_right 3 1 _ (primitiveType 3) _ _ _ (.natLit 1) ⟨[1],by decide⟩ true
    (by decide) (by decide) ⟨rfl,rfl,rfl⟩ ⟨by decide,rfl,rfl,rfl⟩ (.linsts_skip _ _ rfl rfl)
    false (by simp) (fun _ => rfl) false (by simp) (fun _ => rfl) false (by simp) (fun _ => rfl)
    (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h))) ⟨rfl,rfl⟩

theorem compareReducedPrimitive :
    DefEq natConstructorEnv (.natLit 2) (.app (.const 2 []) (.natLit 1)) true :=
  by
  let one : Primitive.Literal := ⟨[1],by decide⟩
  have expand : Red natConstructorEnv (.natLit 2) (.app (.const 2 []) (.natLit 1)) :=
    .red_nat_succ ⟨[2],by decide⟩ one one 2 1 _ (by unfold natBounded; decide)
      rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil rfl)
      rfl ⟨by decide,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩
  exact .defeq_red_ev _ _ _ _ (.natLit 2) propSort propSort propSort .zero true true false false
    expand (by simp) (fun _ => rfl) (by simp) (fun _ => rfl) (.inl rfl)
    (.inl (.nat_safe_red _ _ packSuccessor ⟨rfl,rfl⟩))
    (fun h => nomatch h.2.2) (by simp) (by simp) (by simp) (fun _ => rfl)
    (.inl rfl) (by simp) (by simp) ⟨rfl,rfl,.inr rfl⟩

theorem compareUnitVariables :
    StructureRows.StructureEquality rowEnv unitDeclarations (DefEq rowEnv) (Infer rowEnv) (Red rowEnv) (Normal rowEnv) .unit
      (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true :=
  by
  let ty := Expr.const 10 []
  have head (i : Nat) : Spine (.fvar i ty) (.fvar i ty) [] := .spine_head _ (fun _ _ h => nomatch h)
  have noDelta (i : Nat) : StructureRows.DeltaFree rowEnv (.fvar i ty) := ⟨_,[],head i,trivial⟩
  have normal (i : Nat) : Normal rowEnv (.fvar i ty) 2 :=
    .normal_stuck _ _ true (.inr rfl) (.stuck_fvar _ _ _ [] rfl (head i))
  exact .defeq_unit _ _ ty ty ty 10 9 2 [] [] true true (noDelta 0) (noDelta 1)
    rfl (.spine_head _ (fun _ _ h => nomatch h)) ⟨rfl,rfl,rfl⟩ (.infer_fvar _ _ ⟨rfl,rfl⟩)
    (.inl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ (.infer_fvar _ _ ⟨rfl,rfl⟩)
    (by simp) (normal 0) (normal 1) trivial ⟨rfl,rfl,.inr rfl⟩

end VLean.Core.Examples.BaseExamples
