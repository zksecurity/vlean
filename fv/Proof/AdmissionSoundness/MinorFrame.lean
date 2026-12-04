import Proof.AdmissionSoundness.RecursorSpine

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- Read each field at its own raw depth. The actual ClosePi derivation identifies
-- the domain and the abstracted body even when those depths are nonconsecutive.
theorem applyAtFrame {abs} {b t : Expr} {xs : List Expr}
    (decode : ∀ a s d k c, abs a s d k c → Abs a s d k c) (row : ClosePi abs b xs t)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} (σ ρ : Nat → V) {v : V}
    (typed : v ∈ˢ eval M φ σ ρ (term n id t))
    (fields : ∀ d a, .fvar d a ∈ xs → σ d ∈ˢ eval M φ σ ρ (term n id a)) :
    appList v (xs.map (fun x => eval M φ σ ρ (term n id x))) ∈ˢ eval M φ σ ρ (term n id b) := by
  induction row with
  | close_pi_nil => exact typed
  | close_pi_snoc b a body t d xs bound ab _ src _ ih =>
    have step := ih typed (fun i A h => fields _ _ (List.mem_append_left _ h))
    rw [term,eval_forallE] at step
    have arg := fields d a (List.mem_append_right _ List.mem_cons_self)
    have applied := app_mem_piV step arg
    have hb : (term n id b).looseBVarsBounded 0 = true := by
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      rw [boundedTerm,src]
      exact Nat.le_refl _
    rw [abstractMapped n (decode _ _ _ _ _ ab) id bound (fun _ lt => Nat.ne_of_lt lt)] at applied
    change _ ∈ˢ eval M φ σ (ConLeche.push (σ d) ρ) ((term n id b).abstract1 d 0) at applied
    rw [← instE_zero,evalAbstract _ _ _ _ _ hb] at applied
    have same : setF σ d (σ d) = σ := by funext i; by_cases h : i = d <;> simp [setF,h]
    simpa [List.map_append,appList_append,term,same] using applied

theorem MinorBinder.applyAtFrame {s : Store} {j : Inputs s} {f : FamilyContext} {k fs m : Cell}
    (minor : MinorBinder s j f k fs m) (decode : ∀ a xs d h b, j.abs a xs d h b → Abs a xs d h b)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} (σ ρ : Nat → V) {v : V} (typed : v ∈ˢ eval M φ σ ρ (term n id minor.type))
    (fields : ∀ d a, .fvar d a ∈ s.terms fs → σ d ∈ˢ eval M φ σ ρ (term n id a)) :
    let read := fun x => eval M φ σ ρ (term n id x)
    appList v ((s.terms fs).map read) ∈ˢ app (appList (read (s.term f.motive)) (minor.indices.map read))
      (appList (M (n.constant k.val) ((s.universes f.shifted).map (fun u => (level n u).eval φ)))
        ((s.terms f.params ++ s.terms fs).map read)) := by
  simpa only [term,RecursorProof.translateApps,eval_app,eval_mkAppN_appList,eval_const,List.map_map,
    Function.comp_def] using VLean.AdmissionSoundness.applyAtFrame decode minor.close n σ ρ typed fields

-- Locate a branch in the fitted recursor prefix using the very minor chosen by
-- family_ctor. The motive and all constructor branches share one valuation.
theorem placedMinor {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {i o idx : Nat} (pos : MemberPosition s j g i o f)
    (ctor : CtorPosition s j f idx) (m : MinorBinder s j f ctor.slot ctor.fields ctor.minor)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} {frame ρ : Nat → V} (args : List V) (size : args.length = (s.terms f.pre).length)
    (places : ∀ (k : Nat) x y, (s.terms f.pre)[k]? = some x → args[k]? = some y →
      frame (localDepth x) = y ∧ y ∈ˢ eval M φ frame ρ (term n id (localDomain x))) :
    let k := (s.terms f.params).length + (s.terms f.motives).length + o + idx
    frame m.depth = args.getD k empty ∧ args.getD k empty ∈ˢ eval M φ frame ρ (term n id m.type) := by
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have pre : s.terms f.pre = (s.terms f.params ++ s.terms f.motives) ++ s.terms f.minors := by
    rw [hpre,hp,hmot,hmin,layout]
  let k := (s.terms f.params).length + (s.terms f.motives).length + o + idx
  have hit : (s.terms f.pre)[k]? = some (s.term ctor.minor) := by
    have low : (s.terms f.params ++ s.terms f.motives).length ≤ k := by simp only [k,List.length_append]; omega
    rw [pre,List.getElem?_append_right low,List.length_append]
    rw [show k - ((s.terms f.params).length + (s.terms f.motives).length) = o+idx by dsimp [k]; omega]
    simpa [pos.offset] using ctor.atMinor
  have lt : k < args.length := size ▸ (List.getElem?_eq_some_iff.mp hit).1
  have h := places k _ _ hit (List.getElem?_eq_getElem lt)
  rw [m.binder] at h
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,k,localDepth,localDomain] using h

private def appCount : Expr → Nat
  | .app f _ => appCount f + 1
  | _ => 0

private theorem countFold (xs : List Expr) (f : Expr) :
    appCount (xs.foldl .app f) = appCount f + xs.length := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,appCount,List.length_cons]; omega

private theorem countSpine {e h : Expr} {xs : List Expr} (sp : Spine e h xs) :
    appCount e = appCount h + xs.length := by
  induction sp <;> simp_all [appCount,Nat.add_assoc]

theorem resultIndicesEmpty {h : Expr} {block ps idx : List Expr} {i count : Nat} {us : List Level}
    (result : IndApp ((ps ++ idx).foldl .app h) block i us ps count) (zero : count = 0) : idx = [] := by
  cases result with
  | ind_app =>
    have count := countSpine ‹Spine _ _ _›
    rw [countFold,List.length_append] at count
    simp only [appCount,Nat.zero_add] at count
    apply List.length_eq_zero_iff.mp
    omega

theorem MinorBinder.noIndices {s : Store} {j : Inputs s} {f : FamilyContext} {k fs m : Cell}
    (minor : MinorBinder s j f k fs m) (zero : f.indexCount.val = 0) : minor.indices = [] :=
  resultIndicesEmpty minor.result zero

end VLean.AdmissionSoundness
