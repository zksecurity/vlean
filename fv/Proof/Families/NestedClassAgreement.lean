import ConLeche.Kernel.Inductives.GenRec

set_option autoImplicit false
namespace VLean.Families.NestedClassAgreement
open ConLeche

/-- The literal comparisons at K.53′, before the separate positive comparison
of the callee's key. Indices and telescope domains discard free-variable
annotations. Universe arguments and container parameters do not enter these
literal comparisons. -/
structure FieldShape (np : Nat) where
  head : Name
  arity : Nat
  telescope : List Expr
  indices : List Expr

def shapeOf (np : Nat) (telescope : List Expr) (ind : Name) (leaf : Expr) : FieldShape np :=
  ⟨ind, leaf.getAppArgs.length, telescope.map Expr.eraseFVarTys,
    (leaf.getAppArgs.drop np).map Expr.eraseFVarTys⟩

theorem target_of_fieldShape {env : Env} {p : BlockShape} {formers : List Expr}
    {target : TargetMajor} {tele tele' : List Expr} {datum field leaf : Expr}
    {ind : Name} {us us' : List Level}
    (split : field.stripPis tele.length = some (tele', leaf))
    (fieldHead : leaf.getAppFn = .const ind us')
    (datumHead : datum.getAppFn = .const ind us)
    (same : shapeOf target.nPc tele' ind leaf = shapeOf target.nPc tele ind datum)
    (occurs : (Expr.mkAppN (.const ind us') (leaf.getAppArgs.take target.nPc)).nestOcc
        p.memberNames 0 0 = true)
    (positiveKey : targetClassMatch (m := CheckM) (pureOps .verified)
      env p formers target.pfvs target.lvls target.ds us' (leaf.getAppArgs.take target.nPc) = .ok true) :
    targetK53 (m := CheckM) (pureOps .verified) env p formers target tele datum field
      = .ok true := by
  have size := congrArg (FieldShape.arity (np := target.nPc)) same
  have doms := congrArg (FieldShape.telescope (np := target.nPc)) same
  have indices := congrArg (FieldShape.indices (np := target.nPc)) same
  simp only [shapeOf] at size doms indices
  simp [targetK53,split,doms,fieldHead,datumHead,size,indices,occurs,positiveKey]

/-- The caller may choose any subset of the constructor's walked entries.
Positive key matches remain separate from literal shape equality. -/
theorem nodes_of_positive_fields {env : Env} {p : BlockShape} {formers : List Expr}
    {target : TargetMajor} {tele fvs : List Expr} {datum : Expr} {index : Nat}
    {ctor : Name} {rows : List NestCtorNf}
    (checked : ∀ row ∈ rows, ∃ field,
      ((targetPiDomsWith fvs row.ty).getD [])[index]? = some field ∧
      targetK53 (m := CheckM) (pureOps .verified) env p formers target tele datum field = .ok true) :
    classNodesAgree (m := CheckM) (pureOps .verified) env p formers
      target tele datum fvs index ctor rows = .ok () := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨field, found, agrees⟩ := checked row (.head _)
    unfold classNodesAgree
    rw [found]
    simpa [bind,Except.bind,agrees] using ih (fun row mem => checked row (.tail _ mem))

/-- Definitional matching may drop entries, but it never manufactures one. -/
theorem targetMajorNfs_subset {env : Env} {p : BlockShape} {formers fvs : List Expr}
    {us : List Level} {ds : List Expr} {ctors : List (ConstantVal × Nat)}
    {rows selected : List NestCtorNf}
    (ok : targetMajorNfs (m := CheckM) (pureOps .verified) env p formers fvs us ds ctors rows
      = .ok selected) : ∀ row ∈ selected, row ∈ rows := by
  induction rows generalizing selected with
  | nil =>
    cases ok
    simp
  | cons row rest ih =>
    let run := targetMajorNfs (m := CheckM) (pureOps .verified) env p formers fvs us ds ctors rest
    cases hr : run with
    | error err =>
      dsimp [run] at hr
      simp [targetMajorNfs,hr,bind,Except.bind] at ok
    | ok tail =>
      have sub := ih hr
      unfold targetMajorNfs at ok
      change (do
        let xs ← run
        if ctors.any (·.1.name == row.ctor) then
          if ← targetClassMatch (m := CheckM) (pureOps .verified) env p formers fvs us ds row.lvls row.ds
          then pure (row :: xs) else pure xs
        else pure xs) = .ok selected at ok
      rw [hr] at ok
      by_cases named : ctors.any (·.1.name == row.ctor) = true
      · cases hd : targetClassMatch (m := CheckM) (pureOps .verified)
          env p formers fvs us ds row.lvls row.ds with
        | error e => simp [named,hd,bind,Except.bind] at ok
        | ok b => cases b <;> simp [named,hd,bind,Except.bind,pure,Except.pure] at ok
                  · subst selected; exact fun e he => .tail _ (sub e he)
                  · subst selected
                    intro e he
                    rcases List.mem_cons.mp he with rfl | he
                    · exact .head _
                    · exact .tail _ (sub e he)
      · simp [named,bind,Except.bind,pure,Except.pure] at ok
        subst selected
        exact fun e he => .tail _ (sub e he)

/-- A constructor-wide signature supplies all of the literal K.53′ tests for
any class selecting rows of that constructor. Neither the signature nor this
lemma assumes a negative definitional-equality judgment. -/
theorem nodes_of_uniform_fields {env : Env} {p : BlockShape} {formers : List Expr}
    {target : TargetMajor} {tele fvs : List Expr} {datum : Expr} {index : Nat}
    {ctor ind : Name} {us : List Level} {all chosen : List NestCtorNf}
    (datumHead : datum.getAppFn = .const ind us)
    (sub : ∀ row ∈ chosen, row ∈ all)
    (named : ∀ row ∈ chosen, row.ctor = ctor)
    (walk : ∀ row ∈ all, row.ctor = ctor → ∃ field tele' leaf us',
      ((targetPiDomsWith fvs row.ty).getD [])[index]? = some field ∧
      field.stripPis tele.length = some (tele',leaf) ∧ leaf.getAppFn = .const ind us' ∧
      shapeOf target.nPc tele' ind leaf = shapeOf target.nPc tele ind datum)
    (keys : ∀ row ∈ chosen, ∀ field tele' leaf us',
      ((targetPiDomsWith fvs row.ty).getD [])[index]? = some field →
      field.stripPis tele.length = some (tele',leaf) → leaf.getAppFn = .const ind us' →
      (Expr.mkAppN (.const ind us') (leaf.getAppArgs.take target.nPc)).nestOcc p.memberNames 0 0 = true ∧
      targetClassMatch (m := CheckM) (pureOps .verified) env p formers
        target.pfvs target.lvls target.ds us' (leaf.getAppArgs.take target.nPc) = .ok true) :
    classNodesAgree (m := CheckM) (pureOps .verified) env p formers
      target tele datum fvs index ctor chosen = .ok () := by
  apply nodes_of_positive_fields
  intro row mem
  obtain ⟨field, doms, leaf, us', atField, split, fieldHead, shape⟩ :=
    walk row (sub row mem) (named row mem)
  obtain ⟨occ, key⟩ := keys row mem field doms leaf us' atField split fieldHead
  exact ⟨field,atField,target_of_fieldShape split fieldHead datumHead shape occ key⟩

end VLean.Families.NestedClassAgreement
