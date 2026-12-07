import Proof.Families.NestedLiteralFormers

/-!
The constructor and index-sort stages of a block's installation, from literal syntax and typing alone:
every constructor's declared type has the guards and literal typing of a constant, a literal telescope of
the shared parameters and its fields ending in its family at those parameters, field domains that are
literally typed with a sort that fits the family's. No pure checker operation is run by a premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralCtors
open ConLeche VLean.FamilySoundness.NestedLiteralInference VLean.FamilySoundness.NestedLiteralFormers

/-- The level fact a field's sort must satisfy: below the family's sort, or, at a proposition with a
large eliminator, a proposition or one of the residual's index expressions. -/
def FieldSortOk (isProp large : Bool) (s : Level) (idxArgs : List Expr) (fv : Expr) (u : Level) : Prop :=
  (isProp = false → Level.leq u s = some true) ∧
  (isProp = true → large = true → (Level.isEquiv u .zero == some true || idxArgs.contains fv) = true)

/-- Literal typing of each field domain, with its sort fact. -/
def FieldsLiteral (env : Env) (isProp large : Bool) (s : Level) (nP : Nat) (fvs idxArgs : List Expr) :
    Prop :=
  ∀ k fv, fvs[k]? = some fv → ∃ u, LiteralInfer env (nP + k) fv.fvarTypeD (.sort u) ∧
    FieldSortOk isProp large s idxArgs fv u

theorem checkStructFieldSortsI_of_literal {env : Env} {isProp large : Bool} {s : Level} {nP : Nat}
    {fvs idxArgs : List Expr} (h : FieldsLiteral env isProp large s nP fvs idxArgs) :
    ∀ j, j ≤ fvs.length →
      checkStructFieldSortsI (pureOps .verified) env isProp large s nP fvs idxArgs j = .ok ()
  | 0, _ => rfl
  | j + 1, hj => by
    have hjl : j < fvs.length := hj
    have ih := checkStructFieldSortsI_of_literal h j (by omega)
    obtain ⟨u, lit, hu0, hu1⟩ := h j fvs[j] (List.getElem?_eq_getElem hjl)
    have inf : (pureOps .verified).inferType env (nP + j) fvs[j].fvarTypeD = .ok (.sort u) :=
      lit.run .verified false
    have ens : (pureOps .verified).ensureSort env (nP + j) (.sort u) = .ok u := by
      show ensureSortCore .verified false env (nP + j) (.sort u) = .ok u
      simp [ensureSortCore_eq, whnf_sort, bind, Except.bind, pure, Except.pure]
    unfold checkStructFieldSortsI
    simp only [unwrapOr, List.getElem?_eq_getElem hjl, bind, Except.bind, pure, Except.pure, inf, ens]
    cases hp : isProp
    · subst hp
      have := hu0 rfl
      simp [liftFueled, this, ih, bind, Except.bind, pure, Except.pure]
    · subst hp
      cases hl : large
      · subst hl
        simp [ih]
      · subst hl
        have := hu1 rfl rfl
        simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
        simp [this, ih, bind, Except.bind, pure, Except.pure]

theorem checkStructDomsAt_self {env : Env} {off : Nat} (ps : List Expr) :
    ∀ j, j ≤ ps.length →
      checkStructDomsAt (pureOps .verified) env off ps (ps.map Expr.fvarTypeD) j = .ok ()
  | 0, _ => rfl
  | j + 1, h => by
    have hj : j < ps.length := h
    have ih := checkStructDomsAt_self (env := env) (off := off) ps j (by omega)
    have hd : ∀ a : Expr, (pureOps .verified).isDefEq env (off + j) a a = .ok true :=
      fun a => defeq_self .verified false env (off + j) a
    have hget : (ps.map Expr.fvarTypeD)[j]? = some ps[j].fvarTypeD := by simp [hj]
    unfold checkStructDomsAt
    simp only [unwrapOr, List.getElem?_eq_getElem hj, hget, bind, Except.bind, hd, pure, Except.pure, ih]
    rfl

/-- **One constructor's literal certificate.** -/
structure CtorLiteral (env₀ env : Env) (T : Name) (lps : List Name) (nP nIdx : Nat) (resSort : Level)
    (isProp large : Bool) (cvTa cvC : ConstantVal) (nF : Nat) : Prop where
  guards : ConstantSyntax env cvC
  typed : ∃ u, LiteralInfer env 0 cvC.type (.sort u)
  strip : ∃ pre cbody, cvC.type.stripPis (nP + nF) = some (pre, cbody) ∧
    cbody.getAppFn = .const T (lps.map .param) ∧ cbody.getAppArgs.length = nP + nIdx ∧
    cbody.getAppArgs.take nP = structPsAt nF nP
  opened : ∃ ps rest tbody xs resid,
    openPisAtFvars nP cvC.type 0 = some (ps, rest) ∧ openPisAtFvars nP cvTa.type 0 = some (ps, tbody) ∧
    openPisAtFvars nF rest nP = some (xs, resid) ∧
    resid.getAppFn = .const T (lps.map .param) ∧ resid.getAppArgs.take nP = ps ∧
    resid.getAppArgs.length = nP + nIdx ∧
    (∀ x ∈ xs, x.fvarTypeD.constsResolve env₀ = true) ∧
    (∀ e ∈ resid.getAppArgs.drop nP, e.constsResolve env₀ = true) ∧
    FieldsLiteral env isProp large resSort nP xs (resid.getAppArgs.drop nP)

theorem checkSumCtor_of_literal {env₀ env : Env} {T : Name} {lps : List Name} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa cvC : ConstantVal} {nF : Nat}
    (h : CtorLiteral env₀ env T lps nP nIdx resSort isProp large cvTa cvC nF) :
    checkSumCtor (pureOps .verified) env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa = .ok () := by
  have constant : checkConstantVal (pureOps .verified) env cvC = .ok () := by
    rw [← checkConstantValF_eq]
    exact checkConstantValF_of_literal h.guards h.typed.choose_spec
  obtain ⟨pre, cbody, hs, hfn, hlen, htake⟩ := h.strip
  obtain ⟨ps, rest, tbody, xs, resid, hc, ht, hx, rfn, rtake, rlen, rres, ridx, rfields⟩ := h.opened
  have hpsl : ps.length = nP := Verify.openPisAtFvars_length nP hc
  have hxl : xs.length = nF := Verify.openPisAtFvars_length nF hx
  have doms := checkStructDomsAt_self (env := env) (off := 0) ps nP (by omega)
  have fields := checkStructFieldSortsI_of_literal rfields nF (by omega)
  have resOk : structCtorResidOk T lps nP nF nIdx cbody = true := by
    simp [structCtorResidOk, hfn, hlen, htake]
  simp only [checkSumCtor, constant, unwrapOr, hs, resOk, hc, ht, doms, hx, rfn, rtake, rlen,
    bind, Except.bind, pure, Except.pure]
  have r1 : xs.all (fun x => x.fvarTypeD.constsResolve env₀) = true := List.all_eq_true.mpr rres
  have r2 : (resid.getAppArgs.drop nP).all (fun e => e.constsResolve env₀) = true :=
    List.all_eq_true.mpr ridx
  simp [r1, r2, fields, bind, Except.bind, pure, Except.pure]

end VLean.FamilySoundness.NestedLiteralCtors
