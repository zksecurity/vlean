import Proof.AdmissionSoundness.MinorFrame
import Proof.AdmissionSoundness.FieldAnnotations

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem openingShape (n : Names) {xs : List Expr} {T : ConLeche.Expr}
    {ds : List ConLeche.Expr} (ord : OrderedBinders xs)
    (dom : ConLeche.targetPiDomsWith (xs.map (term n id)) T = some ds) :
    (T.stripPis xs.length).isSome = true := by
  induction xs generalizing T ds with
  | nil => rfl
  | cons x xs ih =>
    have vx := ord.locals x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl d a =>
      have tail : OrderedBinders xs := ⟨fun y hy => ord.locals _ (List.mem_cons_of_mem _ hy),
        (List.pairwise_cons.mp ord.increasing).2⟩
      cases T <;> try contradiction
      case forallE A B =>
        obtain ⟨rest,h,_⟩ := Option.map_eq_some_iff.mp dom
        simpa [ConLeche.Expr.stripPis] using
          stripPis_isSome_of_inst_fvar xs.length B 0 (ih tail h)

-- Fit the original constructor Pi type at the actual parameters and fields.
-- Each opened domain is evaluated at one valuation. A field key may skip
-- arbitrarily many depths between the parameters and the previous field.
theorem constructorOpeningFrame (n : Names) {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {xs : List Expr}
    (ord : OrderedBinders xs) {T : ConLeche.Expr} (scope : ∀ x ∈ xs, T.fvarsBelow (localDepth x))
    {ds : List ConLeche.Expr} (dom : ConLeche.targetPiDomsWith (xs.map (term n id)) T = some ds)
    (σ ρ : Nat → V) {args : List V} (fit : FitsS (evalTele M φ σ xs.length ρ T) args) :
    ∃ frame : Nat → V, (∀ l, l ∉ xs.map localDepth → frame l = σ l) ∧
      ∀ (i : Nat) x y A, xs[i]? = some x → args[i]? = some y → ds[i]? = some A →
        frame (localDepth x) = y ∧ y ∈ˢ eval M φ frame ρ A := by
  induction xs generalizing T ds σ args with
  | nil => exact ⟨σ,fun _ _ => rfl,by simp⟩
  | cons x xs ih =>
    have vx := ord.locals x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl d a =>
      have below : T.fvarsBelow d := scope _ List.mem_cons_self
      have later : ∀ k ∈ xs.map localDepth, d < k := (List.pairwise_cons.mp ord.increasing).1
      have tail : OrderedBinders xs := ⟨fun y hy => ord.locals _ (List.mem_cons_of_mem _ hy),
        (List.pairwise_cons.mp ord.increasing).2⟩
      cases T <;> try contradiction
      case forallE A B =>
        obtain ⟨rest,h,rfl⟩ := Option.map_eq_some_iff.mp dom
        cases args with
        | nil => contradiction
        | cons arg args =>
          have placed : arg ∈ˢ eval M φ σ ρ A := fit.1
          have openScope : (B.instantiate1 (.fvar d (term n id a))).fvarsBelow (d+1) :=
            ConLeche.Expr.fvarsBelow_instantiate1 0 below.2
          have hs := openingShape n tail h
          have strip := stripPis_isSome_of_inst_fvar xs.length B 0 hs
          have openFit := fit.2
          change FitsS (evalTele M φ σ xs.length (ConLeche.push arg ρ) B) args at openFit
          rw [← instE_zero,← (evalTele_open (dom := term n id a) arg xs.length 0 ρ below.2 strip).1] at openFit
          obtain ⟨frame,stable,points⟩ := ih tail
            (fun z hz => ConLeche.Expr.fvarsBelow_mono (later _ (List.mem_map_of_mem hz)) openScope)
            h (setF σ d arg) openFit
          have away {i : Nat} (le : i ≤ d) : i ∉ xs.map localDepth := fun h => by have := later _ h; omega
          refine ⟨frame,?_,?_⟩
          · intro l absent
            simp only [List.map_cons,List.mem_cons,localDepth,not_or] at absent
            rw [stable _ absent.2]; simp [setF,absent.1]
          · intro i z y t hz hy ht
            cases i with
            | zero =>
              cases hz; cases hy; cases ht
              exact ⟨(stable _ (away (Nat.le_refl _))).trans (setF_same σ d arg),
                (eval_congr_σ (σ := frame) (σ' := σ)
                  (fun k hk => (stable k (away (Nat.le_of_lt hk))).trans (setF_lt _ hk)) ρ below.1).symm ▸ placed⟩
            | succ i => exact points i z y t hz hy ht


-- Installing the fields into a valuation preserves the recursor prefix:
-- shared parameters already have their fitted values there, and every
-- field key lies beyond it (LocalsAfter in family_minor).
theorem CtorPosition.fieldFrame {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (unpinned : ∀ i, s.stored .slot i → VLean.AdmissionSoundness.unpinned s i)
    (opens : OpenRows s j) (inst : ∀ a xs d t, j.inst a xs d t → Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → LInst a us t)
    {pubs : List Publication} {f : FamilyContext} (member : Admission s j pubs)
    (pub : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs)
    {i : Nat} (c : CtorPosition s j f i) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat)
    (σ ρ : Nat → V) (fs : List V) (params : List V)
    (atParams : params = (s.terms f.params).map (fun x => σ (localDepth x)))
    (fit : FitsS (evalTele M φ σ ((s.terms f.params ++ s.terms c.fields).length) ρ
      (term (declarationNames n (formals s f.ind)) id (s.term (s.slot c.slot).ty))) (params ++ fs)) :
    let ns := declarationNames n (familyRecFormals s f)
    ∃ frame : Nat → V, (∀ l, l < arrayFvb (s.terms f.pre) → frame l = σ l) ∧
      (s.terms c.fields).map (fun x => frame (localDepth x)) = fs ∧
      ∀ d a, .fvar d a ∈ s.terms c.fields → frame d ∈ˢ eval M φ frame ρ (term ns id a) := by
  let ns := declarationNames n (familyRecFormals s f)
  let T := term (declarationNames n (formals s f.ind)) id (s.term (s.slot c.slot).ty)
  obtain ⟨t,vs,ds,r,q,pd,fd,sub,row,loc,vars,doms,np⟩ := c.openedDomains
  have raw := (rawOpening v opens inst row ns id).2
  rw [atFamilyFormals v member pub n id (linst _ _ _ sub.2),vars] at raw
  have typed := rawFieldAnnotations v unpinned opens row
  have lowerBound : T.fvarsBelow 0 := by
    have closed := (templateBounds v c.stored (.inl rfl)).1
    have aux (e : Expr) (h : e.fvb = 0) : (term (declarationNames n (formals s f.ind)) id e).fvarsBelow 0 := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.fvarsBelow]
    exact aux _ closed
  obtain ⟨frame,stable,points⟩ := constructorOpeningFrame ns (vars ▸ orderedOfLocals loc)
    (fun x _ => ConLeche.Expr.fvarsBelow_mono (Nat.zero_le _) lowerBound) raw σ ρ fit
  have plen : params.length = (s.terms f.params).length := by simp [atParams]
  have flen : fs.length = (s.terms c.fields).length := by
    have count := fit.length_eq
    simp only [List.length_append,plen] at count
    omega
  have domainAt (k : Nat) (x : Expr) (y : V) (hx : (s.terms f.params ++ s.terms c.fields)[k]? = some x)
      (hy : (params ++ fs)[k]? = some y) :
      frame (localDepth x) = y := by
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [← vars,typed.1] at lt
    exact (points k x y _ hx hy (by rw [List.getElem?_map,List.getElem?_eq_getElem lt]; rfl)).1
  refine ⟨frame,?_,?_,?_⟩
  · intro l hl
    by_cases h : l ∈ (s.terms f.params ++ s.terms c.fields).map localDepth
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hx with hp | hf
      · obtain ⟨k,hk⟩ := List.getElem?_of_mem hp
        have lt := (List.getElem?_eq_some_iff.mp hk).1
        apply domainAt k
        · rwa [List.getElem?_append_left lt]
        · rw [List.getElem?_append_left (plen ▸ lt),atParams,List.getElem?_map,hk]; rfl
      · exact False.elim (Nat.not_lt_of_le (localsAfterDepth c.fieldsAfter hf) hl)
    · exact stable _ h
  · apply List.ext_getElem (by simp [flen])
    intro k hk hk'
    have lt : k < (s.terms c.fields).length := by simpa using hk
    simp only [List.getElem_map]
    apply domainAt ((s.terms f.params).length+k)
    · simp [List.getElem?_append_right,List.getElem?_eq_getElem lt]
    · simp [← plen,List.getElem?_append_right,List.getElem?_eq_getElem hk']
  · intro d A mem
    obtain ⟨k,hk⟩ := List.getElem?_of_mem mem
    have lt := (List.getElem?_eq_some_iff.mp hk).1
    have get : (s.terms f.params ++ s.terms c.fields)[(s.terms f.params).length+k]? = some (.fvar d A) := by
      simpa [List.getElem?_append_right] using hk
    obtain ⟨d',A',eq,domain⟩ := typed.2 _ _ (Nat.le_add_right _ _) (vars ▸ get)
    cases eq
    have lt' : k < fs.length := flen ▸ lt
    have matched := points _ _ fs[k] _ get (by simp [← plen,List.getElem?_append_right,List.getElem?_eq_getElem lt'])
      (by rw [List.getElem?_map,domain]; rfl)
    exact matched.1 ▸ matched.2

end VLean.AdmissionSoundness
