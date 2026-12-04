import Proof.AdmissionSoundness.RecursorFrame

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The motive, parameters and major at a fitted recursor are read at the
-- declaration's actual universe instance. No fit of an independent motive
-- telescope is required.
theorem publishedMotiveSpine {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat)
    (σ ρ : Nat → V) (args : List V) (major : V)
    (fit : FitsS (evalTele M φ σ ((s.terms f.pre).length+1) ρ (familyRecType s n f)) (args ++ [major])) :
    let names := declarationNames n (familyRecFormals s f)
    let np := (s.terms f.params).length
    let carrier := appList (M (n.constant f.ind.val) ((formals s f.ind).map φ)) (args.take np)
    major ∈ˢ carrier ∧ (WellDenoted M φ σ ρ (familyRecType s n f) → IsTy carrier) ∧
      (∀ a, a ∈ˢ carrier → app (args.getD np empty) a ∈ˢ
        (univ (if f.large = 1 then φ (names.levelParam 0) else 0) : V)) ∧
      ∃ frame : Nat → V,
        (s.terms f.params).map (fun x => eval M φ frame ρ (term names id x)) = args.take np ∧
        eval M φ frame ρ (term names id (s.term f.motive)) = args.getD np empty ∧
        ∀ (k : Nat) x y, (s.terms f.pre)[k]? = some x → args[k]? = some y →
          frame (localDepth x) = y ∧ y ∈ˢ eval M φ frame ρ (term names id (localDomain x)) := by
  let names := declarationNames n (familyRecFormals s f)
  let np := (s.terms f.params).length
  obtain ⟨frame,binders,majorMem,grade⟩ := publishedRecursorFrame v groups ctors decode sealRow out pos unindexed n φ σ ρ args major fit
  obtain ⟨ps,row,ctx⟩ := pos.memberRow
  obtain ⟨_,_,_,_,_,_,_,_,atMot,_,_,_⟩ := familyRecursorType v decode row ctx names id Function.injective_id
  rw [pos.ordinal] at atMot
  have us : (s.universes f.shifted).map (fun u => (level names u).eval φ) = (formals s f.ind).map φ := by
    have ul := congrArg (List.map (ConLeche.Level.eval φ)) (familyUniverseLayout v row ctx n).2.2
    simpa [names,List.map_map,Function.comp_def,ConLeche.Level.eval] using ul
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have ord : OrderedBinders (s.terms f.pre) := hpre ▸ orderedPrefix v groups ctors sealRow out pos
  have pre : s.terms f.pre = s.terms f.params ++ (s.terms f.motives ++ s.terms f.minors) := by
    rw [hp,hpre,hmot,hmin,layout,List.append_assoc]
  have len : args.length = (s.terms f.pre).length := by simpa using fit.length_eq
  have parameter (i : Nat) (lt : i < np) : (s.terms f.pre)[i]? = some (s.terms f.params)[i] := by
    rw [pre,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  have atM : (s.terms f.pre)[np]? = some (s.term f.motive) := by
    rw [pre,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp atMot).1,atMot]
  have enough := (List.getElem?_eq_some_iff.mp atM).1
  have params : (s.terms f.params).map (fun x => eval M φ frame ρ (term names id x)) = args.take np := by
    apply List.ext_getElem
    · simp [np,List.length_take,Nat.min_eq_left (show np ≤ args.length by omega)]
    · intro i hi _
      have h : i < np := by simpa using hi
      have ha : i < args.length := by omega
      have z := (binders _ _ _ (parameter i h) (List.getElem?_eq_getElem ha)).1
      simp only [List.getElem_map,List.getElem_take]
      have loc := ord.locals _ (List.mem_of_getElem? (parameter i h))
      conv => lhs; arg 5; arg 3; rw [loc]
      exact z
  have hm := binders _ _ _ atM (List.getElem?_eq_getElem (by omega : np < args.length))
  have motiveTerm : eval M φ frame ρ (term names id (s.term f.motive)) = args.getD np empty := by
    have var := ord.locals _ (List.mem_of_getElem? atM)
    conv => lhs; arg 5; arg 3; rw [var]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : np < args.length),term] using hm.1
  rw [us,params] at majorMem grade
  refine ⟨majorMem,grade,?_,frame,params,motiveTerm,binders⟩
  intro a ha
  rw [← motiveTerm]
  apply motiveAtMajor v row ctx unindexed names id frame ρ
  · intro d A eq
    rw [eq] at hm
    exact hm.1 ▸ hm.2
  · rw [us,params]; exact ha

end VLean.AdmissionSoundness
