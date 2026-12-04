import Spec.Core.Examples

set_option autoImplicit false

namespace VLean.Core.Examples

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
  apply Red.red_delta 0 0 1 [] propSort typeSort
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
  induction h with
  | red_trans _ _ _ _ _ _ first _ => exact first he
  | _ => cases he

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

end VLean.Core.Examples
