import Spec.TermAdmission.PublicAxioms
import ConLeche.Model.AxiomMem

set_option autoImplicit false
namespace VLean.TermAdmission.PublicStandard
open ConLeche ConLeche.SetTheory ConLeche.SetModel ConLeche.Sem ConLeche.Model
open ConLeche (Name Level ConstantInfo ConstantVal ρ₀ σ₀ uN eqName iffName
  iffIntroName iffRecName iffRecA propextA propextName nonemptyName nonemptyIntroName
  nonemptyRecName nonemptyA nonemptyIntroA nonemptyRecA choiceA choiceName)

universe w
variable {V : Type w} [SetTheory V]

theorem eval_instantiate_param (M : Name → List Nat → V) (p : Name) (φ : Name → Nat)
    (σ : Nat → V) (e : ConLeche.Expr) :
    ∀ ρ : Nat → V, ConLeche.Expr.eval M φ σ ρ (e.instantiateLevelParams [uN] [.param p]) =
      ConLeche.Expr.eval M (Level.substFn φ [uN] [.param p]) σ ρ e := by
  induction e with
  | bvar i => intro ρ; rfl
  | fvar l ty => intro ρ; rfl
  | sort u =>
    intro ρ
    simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, Level.eval_subst]
  | const n us =>
    intro ρ
    simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, List.map_map]
    congr 2
    funext l
    exact Level.eval_subst _ _ _ _
  | app f a ihf iha => intro ρ; simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, ihf, iha]
  | lam ty b iht ihb => intro ρ; simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, iht, ihb]
  | forallE ty b iht ihb => intro ρ; simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, iht, ihb]
  | letE n v b _ ihv ihb => intro ρ; simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, ihv, ihb]
  | lit l => intro ρ; cases l <;> rfl
  | proj s i e ih => intro ρ; simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.eval, ih]


/-- `C` holds a record of `pin`, at some level names, of the kind and role the checker's
standard pins use (only the stored name, level names and type matter here). -/
def StdRec (C : ConstantInfo → Prop) (pin : ConstantInfo) : Prop :=
  ∃ ps : List Name, ps.length = pin.toConstantVal.levelParams.length ∧
    ∃ c, C c ∧ c.toConstantVal = pin.toConstantVal.atLps ps

theorem stdRec_mem {M : Name → List Nat → V} {C : ConstantInfo → Prop}
    (valid : IsModel V M C) {pin : ConstantInfo}
    (hl : pin.toConstantVal.levelParams = [uN]) (h : StdRec C pin) (u : Nat) :
    ∃ φ : Name → Nat, φ uN = u ∧
      M pin.toConstantVal.name [u] ∈ˢ ConLeche.Expr.eval M φ σ₀ ρ₀ pin.toConstantVal.type := by
  obtain ⟨ps, len, c, hc, hcv⟩ := h
  rw [hl] at len
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp len
  have hat : pin.toConstantVal.atLps [p] =
      ⟨pin.toConstantVal.name, [p], pin.toConstantVal.type.instantiateLevelParams [uN] [.param p]⟩ := by
    simp only [ConstantVal.atLps, hl, List.map_cons, List.map_nil]
  rw [hat] at hcv
  have hmem := (valid c hc [u] (by rw [hcv]; rfl)).1
  have hname : c.name = pin.toConstantVal.name := by
    have := congrArg ConstantVal.name hcv
    exact this
  rw [hname, hcv] at hmem
  change M pin.toConstantVal.name [u] ∈ˢ ConLeche.Expr.eval M (Level.assign [p] [u]) σ₀ ρ₀
    (pin.toConstantVal.type.instantiateLevelParams [uN] [.param p]) at hmem
  rw [eval_instantiate_param] at hmem
  refine ⟨_, ?_, hmem⟩
  by_cases hp : p = uN
  · subst hp; simp [Level.substFn, Level.eval, Level.assign]
  · simp [Level.substFn, Level.eval, Level.assign]


theorem subst_nil (l : ConLeche.Level) : ConLeche.Level.subst [] [] l = l := by
  induction l <;> simp_all [ConLeche.Level.subst, ConLeche.Level.subst.go]

variable {M : Name → List Nat → V} {C : ConstantInfo → Prop}

theorem instantiate_nil (e : ConLeche.Expr) : e.instantiateLevelParams [] [] = e := by
  have h : ConLeche.Level.subst [] [] = id := funext subst_nil
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams, subst_nil]

/-- The standard `Eq` denotation at every level: `@Eq.{u} A a b` is the truth value of
`a = b`. -/
def EqDenotation (M : Name → List Nat → V) : Prop :=
  ∀ (u : Nat) (A a b : V), A ∈ˢ (univ u : V) → a ∈ˢ A → b ∈ˢ A →
    app (app (app (M eqName [u]) A) a) b = eqv a b

/-- ConLeche's environment-side `EqLaw` of a stored one-level `Eq` gives the denotation. -/
theorem eqDenotation_of_eqLaw {env : ConLeche.Env} (h : ConLeche.Model.EqLaw env M)
    {ci : ConstantInfo} (hfind : env.find? eqName = some ci) {p : Name}
    (hl : ci.toConstantVal.levelParams = [p]) : EqDenotation M :=
  fun u A a b hA ha hb => (h ci p hfind hl u A a b hA ha hb).1

/-- **A member of `Iff A B` identifies the propositions `A` and `B`.** -/
theorem iff_forces_eq {M : Name → List Nat → V} {C : ConstantInfo → Prop}
    (valid : IsModel V M C) (hIr : StdRec C iffRecA)
    {A B w : V} (hA : A ∈ˢ (univ 0 : V)) (hB : B ∈ˢ (univ 0 : V))
    (hw : w ∈ˢ app (app (M iffName []) A) B) : A = B := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨φ, hφ, hmem⟩ := stdRec_mem valid (pin := iffRecA) rfl hIr 0
  have hname : iffRecA.toConstantVal.name = iffRecName := rfl
  rw [hname] at hmem
  rw [iffRec_type_eq (ty := iffRecA.toConstantVal.type) rfl] at hmem
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval, hφ] at hmem
  let I := app (app (M iffName []) A) B
  let Mo : V := lamV I fun _ => eqv A B
  have hMo : Mo ∈ˢ piV I fun _ => (univ 0 : V) :=
    lamV_mem (fun _ _ => eqv_mem_univ A B) fun _ _ => IsTy_univ 0
  let Mi : V := lamV (piV A fun _ => B) fun _ => lamV (piV B fun _ => A) fun _ => pt
  have h1 := app_mem_piV hmem hA
  have h2 := app_mem_piV h1 hB
  have h3 := app_mem_piV h2 hMo
  have hMi : Mi ∈ˢ piV (piV A fun _ => B) fun f => piV (piV B fun _ => A) fun g =>
      app Mo (app (app (app (app (M iffIntroName []) A) B) f) g) := by
    refine lamV_mem (fun x hx => ?_) fun _ _ => IsTy_piV
    exact lamV_mem (fun y hy => absurd (prop_eq_of_impls hA hB hx hy) hne)
      fun y hy => absurd (prop_eq_of_impls hA hB hx hy) hne
  have h4 := app_mem_piV h3 hMi
  have h5 := app_mem_piV h4 hw
  rw [show app Mo w = eqv A B from app_lamV hw] at h5
  exact hne (eq_of_mem_eqv h5)

/-- **`propext`'s canonical proof inhabits its pinned type's value** at every level
assignment. -/
theorem propext_mem {M : Name → List Nat → V} {C : ConstantInfo → Prop}
    (valid : IsModel V M C) (hEq : EqDenotation M) (hIr : StdRec C iffRecA)
    {cv : ConstantVal} (hcv : cv = propextA.atLps [])
    (φ : Name → Nat) : (pt : V) ∈ˢ ConLeche.Expr.eval M φ σ₀ ρ₀ cv.type := by
  have hApinT : cv.type = propextA.type := by
    rw [hcv]
    exact instantiate_nil _
  have hQ : ∀ A B : V, A ∈ˢ (univ 0 : V) → B ∈ˢ (univ 0 : V) →
      app (app (app (M eqName [1]) (univ 0)) A) B = eqv A B := fun A B hA hB =>
    hEq 1 (univ 0) A B (univ_mem_univ 0) hA hB
  rw [propext_type_eq hApinT]
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval]
  refine pt_mem_piV_truth fun A hA =>
    ⟨piV_mem_univZero_of fun B hB => piV_mem_univZero_of fun w hw => ?_,
     pt_mem_piV_truth fun B hB =>
      ⟨piV_mem_univZero_of fun w hw => ?_, pt_mem_piV_truth fun w hw => ⟨?_, ?_⟩⟩⟩
  all_goals rw [hQ A B hA hB]
  any_goals exact eqv_mem_univZero A B
  rw [iff_forces_eq valid hIr hA hB hw]
  exact pt_mem_eqv_self B



/-- The value of `Nonempty A` is a truth value. -/
theorem nonempty_app_mem (valid : IsModel V M C) (hN : StdRec C nonemptyA)
    {u : Nat} {A : V} (hA : A ∈ˢ (univ u : V)) :
    app (M nonemptyName [u]) A ∈ˢ (univ 0 : V) := by
  obtain ⟨φ, hφ, hmem⟩ := stdRec_mem valid (pin := nonemptyA) rfl hN u
  have hname : nonemptyA.toConstantVal.name = nonemptyName := rfl
  rw [hname, nonempty_type_eq (ty := nonemptyA.toConstantVal.type) rfl] at hmem
  simp only [eval_forallE, eval_sort, Level.eval, hφ] at hmem
  exact app_mem_piV hmem hA

/-- The value of `Nonempty.intro A a` inhabits `Nonempty A`. -/
theorem nonemptyIntro_app_mem (valid : IsModel V M C) (hNi : StdRec C nonemptyIntroA)
    {u : Nat} {A a : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A) :
    app (app (M nonemptyIntroName [u]) A) a ∈ˢ app (M nonemptyName [u]) A := by
  obtain ⟨φ, hφ, hmem⟩ := stdRec_mem valid (pin := nonemptyIntroA) rfl hNi u
  have hname : nonemptyIntroA.toConstantVal.name = nonemptyIntroName := rfl
  rw [hname, nonemptyIntro_type_eq (ty := nonemptyIntroA.toConstantVal.type) rfl] at hmem
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval, hφ] at hmem
  have h1 := app_mem_piV hmem hA
  exact app_mem_piV h1 ha

/-- **A member of `Nonempty A` forces `A` inhabited.** -/
theorem nonempty_forces (valid : IsModel V M C) (hNr : StdRec C nonemptyRecA)
    {u : Nat} {A h : V} (hA : A ∈ˢ (univ u : V))
    (hh : h ∈ˢ app (M nonemptyName [u]) A) : ∃ x, x ∈ˢ A := by
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨φ, hφ, hmem⟩ := stdRec_mem valid (pin := nonemptyRecA) rfl hNr u
  have hname : nonemptyRecA.toConstantVal.name = nonemptyRecName := rfl
  rw [hname, nonemptyRec_type_eq (ty := nonemptyRecA.toConstantVal.type) rfl] at hmem
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval, hφ] at hmem
  let N := app (M nonemptyName [u]) A
  let Mo : V := lamV N fun _ => (empty : V)
  have hMo : Mo ∈ˢ piV N fun _ => (univ 0 : V) :=
    lamV_mem (fun _ _ => empty_mem_univ 0) fun _ _ => IsTy_univ 0
  have h1 := app_mem_piV hmem hA
  have h2 := app_mem_piV h1 hMo
  have hMi : (lamV A fun _ => (empty : V)) ∈ˢ
      piV A fun a => app Mo (app (app (M nonemptyIntroName [u]) A) a) :=
    lamV_mem (fun v hv => absurd ⟨v, hv⟩ hno) fun v hv => absurd ⟨v, hv⟩ hno
  have h3 := app_mem_piV h2 hMi
  have h4 := app_mem_piV h3 hh
  rw [show app Mo h = empty from app_lamV hh] at h4
  exact not_mem_empty _ h4

/-- **The two domains agree**: the layer's `¬¬A` and the stored `Nonempty A`. -/
theorem dneg_eq_nonempty (valid : IsModel V M C) (hN : StdRec C nonemptyA)
    (hNi : StdRec C nonemptyIntroA) (hNr : StdRec C nonemptyRecA)
    {u : Nat} {A : V} (hA : A ∈ˢ (univ u : V)) :
    dnegSpace V A = app (M nonemptyName [u]) A := by
  have hNE := nonempty_app_mem valid hN hA
  have hdn : dnegSpace V A ∈ˢ (univ 0 : V) := by
    rw [univ_zero, dnegSpace]; exact piR_zero_mem_univZero
  refine prop_ext hdn hNE (fun hpt => ?_) (fun hpt => ?_)
  · obtain ⟨x, hx⟩ := exists_mem_of_dneg V hpt
    have hi := nonemptyIntro_app_mem valid hNi hA hx
    rwa [mem_univ_zero hNE hi] at hi
  · obtain ⟨x, hx⟩ := nonempty_forces valid hNr hA hpt
    rw [dnegSpace]
    exact pt_mem_piR_zero fun g hg =>
      absurd (app_mem_piR hg hx (fun _ _ _ => univ_zero (V := V) ▸ empty_mem_univ 0))
        (not_mem_empty _)

/-- `Classical.choice`'s value inhabits the pinned type's value at every assignment `φ`,
at `φ`'s value of the pin's own level parameter. -/
theorem choice_mem_pin (valid : IsModel V M C) (hN : StdRec C nonemptyA)
    (hNi : StdRec C nonemptyIntroA) (hNr : StdRec C nonemptyRecA) (φ : Name → Nat) :
    choiceV V (φ uN) ∈ˢ ConLeche.Expr.eval M φ σ₀ ρ₀ choiceA.type := by
  rw [choice_type_eq (ty := choiceA.type) rfl]
  simp only [eval_forallE, eval_app, eval_const, eval_bvar, eval_sort, push, List.map,
    Level.eval]
  rw [choiceV]
  refine lamV_mem (fun A hA => ?_) fun _ _ => IsTy_piV
  rw [← dneg_eq_nonempty valid hN hNi hNr hA]
  exact lamV_mem (fun _ hh => schoice_mem (exists_mem_of_dneg V hh).choose_spec)
    fun _ _ => IsTy_of_mem_univ hA

/-- **`Classical.choice` at any level-parameter name `q`**: at `φ`, the value at `φ q`. -/
theorem choice_mem (valid : IsModel V M C) (hN : StdRec C nonemptyA)
    (hNi : StdRec C nonemptyIntroA) (hNr : StdRec C nonemptyRecA)
    {cv : ConstantVal} {q : Name} (hcv : cv = choiceA.atLps [q]) (φ : Name → Nat) :
    choiceV V (φ q) ∈ˢ ConLeche.Expr.eval M φ σ₀ ρ₀ cv.type := by
  have hty : cv.type = choiceA.type.instantiateLevelParams [uN] [.param q] := by
    rw [hcv]; rfl
  rw [hty, eval_instantiate_param]
  have hu : Level.substFn φ [uN] [.param q] uN = φ q := by
    simp [Level.substFn, Level.eval]
  have := choice_mem_pin valid hN hNi hNr (Level.substFn φ [uN] [.param q])
  rwa [hu] at this


/-- `propext`'s realizer for a stored point type `cv`, at every level list. -/
theorem propext_realizer (valid : IsModel V M C) (hEq : EqDenotation M)
    (hIr : StdRec C iffRecA) {cv : ConstantVal} (hl : cv.levelParams = [])
    (hcv : cv = propextA.atLps cv.levelParams) (vs : List Nat) :
    (pt : V) ∈ˢ ConLeche.Expr.eval M (Level.assign cv.levelParams vs) σ₀ ρ₀ cv.type := by
  rw [hl] at hcv
  exact propext_mem valid hEq hIr hcv _

/-- `Classical.choice`'s realizer for a stored point type `cv` with one level parameter. -/
theorem choice_realizer (valid : IsModel V M C) (hN : StdRec C nonemptyA)
    (hNi : StdRec C nonemptyIntroA) (hNr : StdRec C nonemptyRecA)
    {cv : ConstantVal} (hl : cv.levelParams.length = 1)
    (hcv : cv = choiceA.atLps cv.levelParams) (vs : List Nat) (len : vs.length = 1) :
    choiceV V (vs.headD 0) ∈ˢ
      ConLeche.Expr.eval M (Level.assign cv.levelParams vs) σ₀ ρ₀ cv.type := by
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
  rw [hq] at hcv ⊢
  have := choice_mem valid hN hNi hNr hcv (Level.assign [q] [a])
  simpa [Level.assign] using this

section Glue
open Core Core.Admission

theorem stdRec_of_hasStandardRecord {records : List ConstantInfo} {pin : ConstantInfo}
    (h : HasStandardRecord records pin) : StdRec (· ∈ records) pin := by
  obtain ⟨ps, len, -, c, hc, hcv, -⟩ := h
  exact ⟨ps, len, c, hc, hcv⟩

/-- **Realizers for the public standard axioms.**  Given a model of the translated prior
records whose `Eq` is the standard one, every non-`Quot.sound` standard point has a value
function inhabiting its stored type at every list of level values. -/
theorem standardAxiom_realizer (V : Type w) [SetTheory V]
    (M : Name → List Nat → V) (prior : List Admission.Declaration) (p : Point)
    (valid : IsModel V M (· ∈ ConLeche.constantsOf (translate prior)))
    (hEq : EqDenotation M) (st : StandardAxiom prior p) (notQuot : p.name ≠ quotSoundName) :
    let cv := inputValue (inputNames prior) p.name p.universes p.type
    ∃ v : List Nat → V, ∀ vs, vs.length = cv.levelParams.length →
      v vs ∈ˢ ConLeche.Expr.eval M (Level.assign cv.levelParams vs) σ₀ ρ₀ cv.type := by
  intro cv
  obtain ⟨_, ⟨hsig, -, -, -, hIr⟩ | ⟨hsig, hN, hNi, hNr⟩ | ⟨hq, -⟩⟩ := st
  · obtain ⟨hu, hcv⟩ := hsig
    have hu0 : p.universes = 0 := hu
    have hl : cv.levelParams = [] := by simp [cv, inputValue, universeNames, hu0]
    exact ⟨fun _ => pt, fun vs _ => propext_realizer valid hEq (stdRec_of_hasStandardRecord hIr) hl hcv vs⟩
  · obtain ⟨hu, hcv⟩ := hsig
    have hu1 : p.universes = 1 := hu
    have hl : cv.levelParams.length = 1 := by simp [cv, inputValue, universeNames, hu1]
    exact ⟨fun vs => choiceV V (vs.headD 0), fun vs len =>
      choice_realizer valid (stdRec_of_hasStandardRecord hN) (stdRec_of_hasStandardRecord hNi) (stdRec_of_hasStandardRecord hNr) hl hcv vs (len.trans hl)⟩
  · exact absurd hq notQuot

end Glue

end VLean.TermAdmission.PublicStandard
