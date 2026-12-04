import Proof.AdmissionSoundness.PlainRecursor

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem annotationBound {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {id : Cell} (mem : s.stored .expr id) {d a} (var : s.term id = .fvar d a) :
    a.lbr = 0 ∧ a.fvb ≤ d := by
  have shape := (v.expressions id mem).1
  simp only [Store.exprView] at shape
  have actual : s.child id (s.expr id).y ∧ d = (s.expr id).x.val ∧ a = s.term (s.expr id).y ∧
      (s.expr (s.expr id).y).lbr = 0 ∧ Le28 (s.expr (s.expr id).y).fvb (s.expr id).x := by
    split at shape <;> grind
  obtain ⟨child,rfl,rfl,hl,le⟩ := actual
  have props := v.expressions _ child.1
  rw [← props.2.1,hl,← props.2.2.1]
  refine ⟨rfl,?_⟩
  have range := props.2.2.2.2.2.1
  simp only [Le28,Ranged,Fin.val_sub] at le range
  omega

private theorem storedEntry {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (xs : Cell) (ok : s.stored .exprArray xs) {x : Expr} (mem : x ∈ s.terms xs) :
    ∃ id, s.stored .expr id ∧ s.term id = x := by
  obtain ⟨_,_,_,_,h | h⟩ := v.exprArrays xs ok
  · rw [h.2.2.2] at mem; contradiction
  · obtain ⟨_,prev,_,e,equation⟩ := h
    rw [equation] at mem
    rcases List.mem_append.mp mem with old | last
    · exact storedEntry v _ prev old
    · exact ⟨_,e,(List.mem_singleton.mp last).symm⟩
termination_by (s.terms xs).length
decreasing_by simp [equation]

theorem boundedFvars (n : Names) (t : Expr) (d : Nat) (bound : t.fvb ≤ d) :
    (term n id t).fvarsBelow d := by
  induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.fvarsBelow,Nat.max_le] <;> omega

theorem prefixAnnotationScope {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {xs : Cell} (stored : s.stored .exprArray xs) {d a} (var : .fvar d a ∈ s.terms xs) (n : Names) :
    (term n id a).fvarsBelow (arrayFvb (s.terms xs)) := by
  obtain ⟨i,hi,eq⟩ := storedEntry v xs stored var
  have bound := (annotationBound v hi eq).2
  have hd : d+1 ≤ arrayFvb (s.terms xs) := memberFvbBound var
  exact boundedFvars n _ _ (by omega)

private theorem boundedAbstractTelescope {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {d : Nat} (x : V)
    (k : Nat) {e : ConLeche.Expr} {i : Nat} {σ ρ : Nat → V}
    (shape : (e.stripPis k).isSome = true) (bounded : e.looseBVarsBounded i = true) :
    evalTele M φ σ k (instE i x ρ) (e.abstract1 d i) = evalTele M φ (setF σ d x) k ρ e := by
  induction k generalizing e i ρ with
  | zero => rfl
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a b =>
      simp only [ConLeche.Expr.stripPis,Option.isSome_map] at shape
      simp only [ConLeche.Expr.looseBVarsBounded,Bool.and_eq_true] at bounded
      simp only [ConLeche.Expr.abstract1,evalTele,evalAbstract _ _ _ _ _ bounded.1]
      congr 1; funext y
      rw [push_instE]; exact ih shape bounded.2

-- The keys of the stored fvars can have gaps. Evaluating the actual closed
-- recursor telescope puts each argument in its own annotation at its raw key.
private theorem closedBinderShape (n : Names) (body : ConLeche.Expr)
    (bound : body.looseBVarsBounded 0 = true) (xs : List Expr)
    (vars : ∀ x ∈ xs, ∃ d a, x = .fvar d a ∧ a.lbr = 0) :
    ((closePiAt n id xs body).stripPis xs.length).isSome = true ∧
      (closePiAt n id xs body).looseBVarsBounded 0 = true := by
  induction xs with
  | nil => exact ⟨rfl,bound⟩
  | cons x xs ih =>
    obtain ⟨d,a,rfl,ha⟩ := vars x List.mem_cons_self
    obtain ⟨hs,hb⟩ := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    have ab : (term n id a).looseBVarsBounded 0 = true := by
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      rw [boundedTerm,ha]
      exact Nat.le_refl _
    refine ⟨?_,?_⟩
    · exact (Option.isSome_map ..).trans (stripPis_isSome_abstract1 xs.length 0 hs)
    · change (_ && _) = true
      rw [Bool.and_eq_true]
      exact ⟨ab,ConLeche.looseBVarsBounded_abstract1 _ 0 hb⟩

private theorem fitBinders {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (n : Names)
    (body : ConLeche.Expr) (hb : body.looseBVarsBounded 0 = true)
    (xs : List Expr) (ord : OrderedBinders xs)
    (bounds : ∀ x ∈ xs, (localDomain x).lbr = 0 ∧ (localDomain x).fvb ≤ localDepth x)
    (σ ρ : Nat → V) (args : List V)
    (fit : FitsS (evalTele M φ σ xs.length ρ (closePiAt n id xs body)) args) :
    ∃ frame : Nat → V, (∀ l, l ∉ xs.map localDepth → frame l = σ l) ∧
      ∀ (i : Nat) x y, xs[i]? = some x → args[i]? = some y →
        frame (localDepth x) = y ∧ y ∈ˢ eval M φ frame ρ (term n id (localDomain x)) ∧
          (TeleTy (evalTele M φ σ xs.length ρ (closePiAt n id xs body)) →
            IsTy (eval M φ frame ρ (term n id (localDomain x)))) := by
  induction xs generalizing σ args with
  | nil => exact ⟨σ,fun _ _ => rfl,by simp⟩
  | cons x xs ih =>
    have vx := ord.locals x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl d a =>
      have lt : ∀ k ∈ xs.map localDepth, d < k := (List.pairwise_cons.mp ord.increasing).1
      have tail : OrderedBinders xs := ⟨fun y hy => ord.locals _ (List.mem_cons_of_mem _ hy),
        (List.pairwise_cons.mp ord.increasing).2⟩
      have hbds := fun y hy => bounds y (List.mem_cons_of_mem _ hy)
      obtain ⟨hs,ht⟩ := closedBinderShape n body hb xs fun y hy =>
        ⟨_,_,tail.locals y hy,(hbds y hy).1⟩
      cases args with
      | nil => contradiction
      | cons arg args =>
        have fa : arg ∈ˢ eval M φ σ ρ (term n id a) := fit.1
        have rest := fit.2
        change FitsS (evalTele M φ σ xs.length (ConLeche.push arg ρ) ((closePiAt n id xs body).abstract1 d 0)) args at rest
        rw [← instE_zero,boundedAbstractTelescope arg xs.length hs ht] at rest
        obtain ⟨frame,stable,places⟩ := ih tail hbds (setF σ d arg) args rest
        have away {l} (le : l ≤ d) : l ∉ xs.map localDepth := fun h => by have := lt l h; omega
        have hd := stable d (away (Nat.le_refl _))
        refine ⟨frame,?_,?_⟩
        · intro l absent
          simp only [List.map_cons,localDepth,List.mem_cons,not_or] at absent
          rw [stable _ absent.2]; simp [setF,absent.1]
        · intro i x y hx hy
          cases i with
          | zero =>
            obtain rfl := Option.some.inj hx
            obtain rfl := Option.some.inj hy
            refine ⟨by simpa [localDepth,setF] using hd,?_⟩
            have sc := boundedFvars n a d (bounds _ List.mem_cons_self).2
            simp only [localDomain]
            rw [eval_congr_σ (σ := frame) (σ' := σ) (fun l hl => by rw [stable l (away (Nat.le_of_lt hl)),setF_lt _ hl]) ρ sc]
            exact ⟨fa,fun ht => ht.1⟩
          | succ i =>
            obtain ⟨atKey,atType,graded⟩ := places i x y hx hy
            refine ⟨atKey,atType,fun grade => graded ?_⟩
            have tail := grade.2 arg fa
            change TeleTy (evalTele M φ σ xs.length (ConLeche.push arg ρ) ((closePiAt n id xs body).abstract1 d 0)) at tail
            simpa only [← instE_zero,boundedAbstractTelescope arg xs.length hs ht] using tail

-- Recover the common valuation used by the parameter, motive, minor and
-- major premises from a fit of the stored recursor itself.
theorem publishedRecursorFrame {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {i o : Nat} (pos : MemberPosition s j g i o f)
    (unindexed : f.indexCount.val = 0) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat)
    (σ ρ : Nat → V) (args : List V) (major : V)
    (fit : FitsS (evalTele M φ σ ((s.terms f.pre).length+1) ρ (familyRecType s n f)) (args ++ [major])) :
    let names := declarationNames n (familyRecFormals s f)
    ∃ frame : Nat → V,
      (∀ (k : Nat) x y, (s.terms f.pre)[k]? = some x → args[k]? = some y →
        frame (localDepth x) = y ∧ y ∈ˢ eval M φ frame ρ (term names id (localDomain x))) ∧
      let carrier := appList (M (n.constant f.ind.val) ((s.universes f.shifted).map (fun u => (level names u).eval φ)))
        ((s.terms f.params).map (fun x => eval M φ frame ρ (term names id x)))
      major ∈ˢ carrier ∧ (WellDenoted M φ σ ρ (familyRecType s n f) → IsTy carrier) := by
  let names := declarationNames n (familyRecFormals s f)
  obtain ⟨ps,row,ctx⟩ := pos.memberRow
  obtain ⟨indices,_,d,A,_,_,size,rfl,mot,dom,ty,_,_,_,_,hd,_,lower,preStore,e,eStore,eEq⟩ :=
    familyRecursorType v decode row ctx names id Function.injective_id
  obtain rfl : indices = [] := List.length_eq_zero_iff.mp (size.trans unindexed)
  simp only [List.append_nil,List.nil_append,List.map_cons,List.map_nil,ConLeche.Expr.mkAppN] at ty
  let x := Expr.fvar d A
  let xs := s.terms f.pre ++ [x]
  let body := ConLeche.Expr.app (term names id (s.term f.motive)) (term names id x)
  have pre := pos.groupArrays.2.2.2.2.1
  have ha : LocalsAfter [x] (arrayFvb (s.terms f.pre)) :=
    .locals_after_snoc [] A _ d (Nat.zero_le _) lower (.locals_after_nil _)
  have ord : OrderedBinders xs := (pre ▸ orderedPrefix v groups ctors sealRow out pos).join ha
  have allBounds : ∀ z ∈ xs, (localDomain z).lbr = 0 ∧ (localDomain z).fvb ≤ localDepth z := by
    intro z hz
    obtain ⟨key,stored,eq⟩ : ∃ i, s.stored .expr i ∧ s.term i = z := by
      rcases List.mem_append.mp hz with h | h
      · exact storedEntry v _ preStore h
      · exact ⟨e,eStore,eEq.trans (List.mem_singleton.mp h).symm⟩
    exact annotationBound v stored (eq.trans (ord.locals z hz))
  have motiveVar := (orderedOfLocals (sealedPositions v groups ctors sealRow out).choose_spec.2.2.2.1).locals
  have gm := pos.groupArrays.2.2.2.2.2.1
  rw [gm] at mot
  have mv := motiveVar _ (List.mem_of_getElem? mot)
  have bounded : body.looseBVarsBounded 0 = true := by
    simp only [body,x,term,ConLeche.Expr.looseBVarsBounded,Bool.and_true]
    rw [mv]; rfl
  change FitsS (evalTele M φ σ _ ρ (term names id _)) _ at fit
  rw [ty] at fit
  have sameLen : xs.length = (s.terms f.pre).length+1 := by simp [xs]
  obtain ⟨frame,_,places⟩ := fitBinders names body bounded xs ord allBounds σ ρ (args ++ [major]) (sameLen.symm ▸ fit)
  have lengths : args.length = (s.terms f.pre).length := by simpa using fit.length_eq
  refine ⟨frame,?_,?_⟩
  · intro k z y hz hy
    have placed := places k z y (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hz).1])
      (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1])
    exact ⟨placed.1,placed.2.1⟩
  · have hm := (places (s.terms f.pre).length x major (by simp [xs])
      (by simp [← lengths])).2
    have graded (wd : WellDenoted M φ σ ρ (familyRecType s n f)) : IsTy (eval M φ frame ρ (term names id A)) := by
      apply hm.2
      apply teleTy_of_WD _ (closedBinderShape names body bounded xs
        (fun z hz => ⟨_,_,ord.locals _ hz,(allBounds _ hz).1⟩)).1
      change WellDenoted M φ σ ρ (term names id _) at wd
      rwa [ty] at wd
    have both : major ∈ˢ eval M φ frame ρ (term names id A) ∧
        (WellDenoted M φ σ ρ (familyRecType s n f) → IsTy (eval M φ frame ρ (term names id A))) :=
      ⟨hm.1,graded⟩
    rw [dom,hd] at both
    simpa only [List.append_nil,term,eval_mkAppN_appList,eval_const,List.map_map,Function.comp_def,names,
      declarationNames] using both

end VLean.AdmissionSoundness
