import ConLeche.Verify.Inductives.PosDerivInv

/-!
# The root constructor walk at an arbitrary fuel assignment

`ConLeche.nestRoot` walks every constructor of every member at the fuel `whnfWalkFuel` of its
instantiated type. `nestRootWithBudget` is the same loop with the fuel a function of that type;
its derivation is `nestRoot_deriv`'s, since `nestCtors_deriv` and `nestPos_deriv` are fuel-parametric.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedFuelledRoot
open ConLeche ConLeche.Expr

/-- `nestRoot` with the walk's fuel `fuelOf crest` for a constructor whose instantiated type is
`crest`. -/
def nestRootWithBudget (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx) (fuelOf : Expr → Nat)
    (holes : List Expr) :
    List (List (ConstantVal × Nat)) → NestState →
      CheckM (List (List (List NestFieldKind × Expr)) × NestState)
  | [], st => pure ([], st)
  | cs :: css, st => do
    let (o, st) ← nestCtors ctx ops env (fun crest => nestPos ops env ctx (fuelOf crest)) []
      (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st
    let (os, st) ← nestRootWithBudget ops env ctx fuelOf holes css st
    pure (o :: os, st)

/-- `nestRoot` is the budget `whnfWalkFuel`. -/
theorem nestRootWithBudget_whnfWalkFuel (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx)
    (holes : List Expr) :
    ∀ (css : List (List (ConstantVal × Nat))) (st : NestState),
      nestRootWithBudget ops env ctx whnfWalkFuel holes css st = nestRoot ops env ctx holes css st
  | [], st => rfl
  | cs :: css, st => by
    simp only [nestRootWithBudget, nestRoot, nestRootWithBudget_whnfWalkFuel ops env ctx holes css]

/-- **The root constructor walk, derived at any fuel assignment** (`nestRoot_deriv` for
`nestRootWithBudget`). -/
theorem nestRootWithBudget_deriv {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    (fuelOf : Expr → Nat) (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, ops.whnf env dep e = .ok w → WScoped dep e → WScoped dep w)
    {holes : List Expr} (hh : nestHoles ctx = some holes)
    (hpar : ∀ x ∈ ctx.params, WScoped (ctx.hiAt 0) x) :
    ∀ (css : List (List (ConstantVal × Nat))) (st : NestState)
      (outs : List (List (List NestFieldKind × Expr))) (st' : NestState),
      nestRootWithBudget ops env ctx fuelOf holes css st = .ok (outs, st') →
      (∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false) → DerivCache ops env ctx st →
      DerivCache ops env ctx st' ∧ (∃ l, st'.ctorNfs.toList = st.ctorNfs.toList ++ l) ∧
      ∀ (c : Nat) (cs : List (ConstantVal × Nat)), css[c]? = some cs → ∃ os ts,
        outs[c]? = some os ∧
        PosD ops env ctx (.ctors [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
          ctx.names holes cs) ts ∧
        TreeRec ops env ctx st'.ctorNfs.toList ts ∧
        CtorsRec ops env ctx st'.ctorNfs.toList [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
          ctx.names holes cs ∧
        ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor → ∃ o, os[j]? = some o ∧
          CtorOut ops env ctx st'.ctorNfs.toList [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
            ctx.names holes ctor o
  | [], st, outs, st', h, _, hI => by
    simp only [nestRootWithBudget, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, ⟨[], by simp⟩, fun _ _ hc => by simp at hc⟩
  | cs₀ :: css, st, outs, st', h, hcl, hI => by
    simp only [nestRootWithBudget, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i r₁ hr₁
    obtain ⟨o, st₁⟩ := r₁
    simp only at h
    split at h
    · simp at h
    rename_i r₂ hr₂
    obtain ⟨os₂, st₂⟩ := r₂
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    subst h₁ h₂
    have hparN : ∀ x ∈ ctx.params, WScoped ctx.nP x := by
      intro x hx
      obtain ⟨i, ty, rfl, hi⟩ := hroot.2 x hx
      have := hpar _ hx
      simp only [WScoped] at this ⊢
      exact ⟨hi, this.2⟩
    have hsub : ∀ x ∈ holes, WScoped (ctx.hiAt 0) x := fun x hx =>
      (nestHoles_ok hctx hparN hh x hx).1
    have hlenH : ctx.names.length ≤ holes.length := by
      rw [nestHoles_length hh]; exact Nat.le_refl _
    obtain ⟨hI₁, ts₁, hd₁, hn₁, hcr₁, -, hout₁⟩ :=
      nestCtors_deriv (fun x => nestPos_deriv hctx hroot hwsc (fuelOf x)) (prog := []) rfl
        ProgScoped.nil hpar hsub hlenH
        cs₀ st o st₁ (hcl cs₀ List.mem_cons_self) hr₁ hI
    obtain ⟨hI₂, ⟨l₂, hl₂⟩, hall₂⟩ :=
      nestRootWithBudget_deriv fuelOf hctx hroot hwsc hh hpar css st₁ os₂ st₂ hr₂
        (fun cs hcs => hcl cs (List.mem_cons_of_mem _ hcs)) hI₁
    have hsub₂ : ∀ e ∈ st₁.ctorNfs.toList, e ∈ st₂.ctorNfs.toList := fun e he => by
      rw [hl₂]; exact List.mem_append_left _ he
    obtain ⟨⟨l₁, hl₁⟩, htr₁⟩ := hn₁
    refine ⟨hI₂, ⟨l₁ ++ l₂, by rw [hl₂, hl₁, List.append_assoc]⟩, fun c cs hc => ?_⟩
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨o, ts₁, rfl, hd₁, htr₁.mono hsub₂, hcr₁.mono hsub₂,
        fun j ctor hj => by
          obtain ⟨o', ho', hco⟩ := hout₁ j ctor hj
          exact ⟨o', ho', hco.mono hsub₂⟩⟩
    | succ c =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact hall₂ c cs hc

end VLean.FamilySoundness.NestedFuelledRoot
