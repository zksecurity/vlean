import ConLeche.Model.Capstone
import ConLeche.Verify.Inductives.ClassMatchRun

set_option autoImplicit false
namespace VLean.Families.NestedClassAgreement
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- Every selected row has a positive class match, not just a membership
in the walk's table. This is the direction needed to use an apartness
certificate to exclude an otherwise non-uniform row. -/
theorem selected_matches {env : Env} {p : BlockShape} {formers fvs : List Expr}
    {us : List Level} {ds : List Expr} {ctors : List (ConstantVal × Nat)}
    {rows selected : List NestCtorNf}
    (ok : targetMajorNfs (m := CheckM) (pureOps .verified) env p formers fvs us ds ctors rows
      = .ok selected) {row : NestCtorNf} (mem : row ∈ selected) :
    targetClassMatch (m := CheckM) (pureOps .verified) env p formers fvs us ds row.lvls row.ds = .ok true := by
  induction rows generalizing selected with
  | nil =>
    have eq : selected = [] := (Except.ok.inj ok).symm
    simp [eq] at mem
  | cons hd tl ih =>
    unfold targetMajorNfs at ok
    obtain ⟨xs,stage,rest⟩ := exceptBind_ok ok
    by_cases named : ctors.any (·.1.name == hd.ctor) = true
    · simp only [named,ite_true] at rest
      obtain ⟨yes,matched,tail⟩ := exceptBind_ok rest
      cases yes
      · have eq : xs = selected := Except.ok.inj tail
        exact ih stage (eq ▸ mem)
      · have eq : hd :: xs = selected := Except.ok.inj tail
        rcases List.mem_cons.mp (eq ▸ mem) with rfl | inXs
        · exact matched
        · exact ih stage inXs
    · simp only [named,Bool.false_eq_true,ite_false,pure,Except.pure,Except.ok.injEq] at rest
      exact ih stage (rest ▸ mem)

/-- A matched parameter pair must have the same value away from the proof
point at every suitably placed valuation of the *abstracted* terms.
This keeps the member holes free. It does not interpret them as the final
carriers or need a model of the new constructors to choose their values. -/
theorem paramApartOfValues {V : Type _} [SetTheory V] {env : Env} {M : Name → List Nat → V}
    {φ : Name → Nat} {σ : Nat → V} {d : Nat} {absM : Expr → Expr}
    {fvs : List Expr} {a b : Expr} (hI : InferClaim env M φ) (hD : DefEqClaim env M φ)
    (fa : Frame d (absM (targetCanonParams fvs a)))
    (fb : Frame d (absM (targetCanonParams fvs b)))
    (va : FvarsOk M φ σ (absM (targetCanonParams fvs a)))
    (vb : FvarsOk M φ σ (absM (targetCanonParams fvs b)))
    (na : eval M φ σ ρ₀ (absM (targetCanonParams fvs a)) ≠ pt)
    (nb : eval M φ σ ρ₀ (absM (targetCanonParams fvs b)) ≠ pt)
    (apart : eval M φ σ ρ₀ (absM (targetCanonParams fvs a)) ≠
      eval M φ σ ρ₀ (absM (targetCanonParams fvs b))) :
    ¬ ParamMatch (pureOps .verified) env d absM fvs a b := by
  rintro ⟨_,_,_,_,same | ⟨⟨ta,ha⟩,⟨tb,hb⟩,he⟩⟩
  · exact apart (congrArg (eval M φ σ ρ₀) same)
  · exact apart (hD he fa fb σ va vb (hI ha fa σ va).1 (hI hb fb σ vb).1 na nb)

/-- For a one-parameter family with a parameter-only constructor, the
empty type and the family applied to it are distinct non-point values.
Only the stored types participate: the constructor need not have been
installed by a particular checker route. The family and its constructor
may use different universe-parameter names. -/
theorem apartAtEmpty {V : Type _} [SetTheory V] {env : Env} (m : EnvModel V env)
    {C ctor : Name} {c v : ConstantVal} {caps : IndCaps} {ls : List Level}
    (hc : env.find? C = some (.indInfo c caps))
    (hv : env.find? ctor = some (.ctorInfo v 1 0 C))
    (arityC : ls.length = c.levelParams.length) (arityV : ls.length = v.levelParams.length)
    {s r : Level}
    (former : c.type.instantiateLevelParams c.levelParams ls = .forallE (.sort s) (.sort r))
    (value : v.type.instantiateLevelParams v.levelParams ls =
      .forallE (.sort s) (.app (.const C ls) (.bvar 0)))
    (φ : Name → Nat) :
    let appAtEmpty := app (m.M C (ls.map (Level.eval φ))) empty
    appAtEmpty ≠ pt ∧ (empty : V) ≠ appAtEmpty := by
  have hC := (m.const_at hc arityC φ σ₀ ρ₀).2
  have hV := (m.const_at hv arityV φ σ₀ ρ₀).2
  change eval m.M φ σ₀ ρ₀ (.const C ls) ∈ˢ eval m.M φ σ₀ ρ₀
    (c.type.instantiateLevelParams c.levelParams ls) at hC
  change eval m.M φ σ₀ ρ₀ (.const ctor ls) ∈ˢ eval m.M φ σ₀ ρ₀
    (v.type.instantiateLevelParams v.levelParams ls) at hV
  rw [former] at hC
  rw [value] at hV
  simp only [eval_const,eval_forallE,eval_sort,eval_app,eval_bvar,ConLeche.push] at hC hV
  have elem : (empty : V) ∈ˢ (univ (Level.eval φ s) : V) := empty_mem_univ _
  have typ : app (m.M C (ls.map (Level.eval φ))) empty ∈ˢ (univ (Level.eval φ r) : V) :=
    app_mem_piV hC elem
  have witness : app (m.M ctor (ls.map (Level.eval φ))) empty ∈ˢ
      app (m.M C (ls.map (Level.eval φ))) empty :=
    app_mem_piV hV elem
  exact ⟨ne_pt_of_mem_univ typ,(ne_empty_of_mem witness).symm⟩

/-- A single apart parameter is enough to prevent class selection. All
other parameter comparisons and the universe comparisons may agree. -/
theorem targetClassApartOfParameter {env : Env} {p : BlockShape} {formers fvs : List Expr}
    {us vs : List Level} {ds es : List Expr} {i : Nat} {a b : Expr}
    (lhs : ds[i]? = some a) (rhs : es[i]? = some b)
    (apart : ¬ ParamMatch (pureOps .verified) env (fvs.length+formers.length)
      (targetAbs p.memberNames (p.lps.map .param) (targetHoles formers fvs.length)) fvs a b) :
    targetClassMatch (m := CheckM) (pureOps .verified) env p formers fvs us ds vs es ≠ .ok true := by
  intro same
  exact apart ((targetParamsDefEq_true (targetClassMatch_true same).2).2 i a b lhs rhs)

/-- In the comparison context, assign the nullary member hole the empty
type. An outer type constructor with a parameter-only constructor cannot
then be compared equal to that hole. The certificate uses only the
abstracted term shapes and the two stored, specialized type expressions. -/
theorem paramApartOfNullaryContainer {V : Type _} [SetTheory V] {env : Env} (m : EnvModel V env)
    {φ : Name → Nat} {d : Nat} {absM : Expr → Expr} {fvs : List Expr} {a b : Expr}
    (hI : InferClaim env m.M φ) (hD : DefEqClaim env m.M φ)
    {i : Nat} {s r t : Level} {C ctor : Name} {c v : ConstantVal} {caps : IndCaps} {ls : List Level}
    (valid : i < d)
    (hc : env.find? C = some (.indInfo c caps))
    (hv : env.find? ctor = some (.ctorInfo v 1 0 C))
    (arityC : ls.length = c.levelParams.length) (arityV : ls.length = v.levelParams.length)
    (former : c.type.instantiateLevelParams c.levelParams ls = .forallE (.sort s) (.sort r))
    (value : v.type.instantiateLevelParams v.levelParams ls =
      .forallE (.sort s) (.app (.const C ls) (.bvar 0)))
    (shapes : let hole := .fvar i (.sort t)
      let grown := .app (.const C ls) hole
      (absM (targetCanonParams fvs a) = hole ∧ absM (targetCanonParams fvs b) = grown) ∨
      (absM (targetCanonParams fvs a) = grown ∧ absM (targetCanonParams fvs b) = hole)) :
    ¬ ParamMatch (pureOps .verified) env d absM fvs a b := by
  let hole : Expr := .fvar i (.sort t)
  let grown : Expr := .app (.const C ls) hole
  have f₁ : Frame d hole := by
    simp [hole,Frame,Expr.WScoped,Expr.looseBVarsBounded,Expr.LeavesBounded,Expr.fvarLeaves,valid]
  have f₂ : Frame d grown := by
    simp [grown,hole,Frame,Expr.WScoped,Expr.looseBVarsBounded,Expr.LeavesBounded,Expr.fvarLeaves,valid]
  have val₁ : FvarsOk m.M φ σ₀ hole := by
    intro l mem
    have eq : l = (i,.sort t) := by simpa [hole,Expr.fvarLeaves] using mem
    subst l
    exact ⟨empty_mem_univ _,⟨by simp,IsTy_univ _⟩⟩
  have val₂ : FvarsOk m.M φ σ₀ grown := by
    intro l mem
    exact val₁ l (by simpa [grown,Expr.fvarLeaves] using mem)
  have apart := apartAtEmpty m hc hv arityC arityV former value φ
  have emptyOff : (empty : V) ≠ pt := ne_pt_of_mem_univ (empty_mem_univ 0)
  rcases shapes with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · apply paramApartOfValues (σ := σ₀) hI hD
    · rw [ha]; exact f₁
    · rw [hb]; exact f₂
    · rw [ha]; exact val₁
    · rw [hb]; exact val₂
    · rw [ha]; exact emptyOff
    · rw [hb]; exact apart.1
    · rw [ha,hb]; exact apart.2
  · apply paramApartOfValues (σ := σ₀) hI hD
    · rw [ha]; exact f₂
    · rw [hb]; exact f₁
    · rw [ha]; exact val₂
    · rw [hb]; exact val₁
    · rw [ha]; exact apart.1
    · rw [hb]; exact emptyOff
    · rw [ha,hb]; exact Ne.symm apart.2

end VLean.Families.NestedClassAgreement
