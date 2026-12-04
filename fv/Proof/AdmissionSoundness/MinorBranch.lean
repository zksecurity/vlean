import Proof.AdmissionSoundness.ConstructorFrame

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem readLocal {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (σ ρ : Nat → V) (n : Names) {x : Expr}
    (loc : x = .fvar (localDepth x) (localDomain x)) :
    eval M φ σ ρ (term n id x) = σ (localDepth x) := by
  conv => lhs; arg 5; arg 3; rw [loc]
  rfl

-- At a fit of the published recursor, the minor at the constructor's actual
-- ordinal takes the published fields to the motive at that constructor.
theorem publishedMinorBranch {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (unpinned : ∀ i, s.stored .slot i → VLean.AdmissionSoundness.unpinned s i)
    (groups : GroupProviders s j) (ctors : CtorProviders s j) (opens : OpenRows s j)
    (inst : ∀ a xs d t, j.inst a xs d t → Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → LInst a us t)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o idx : Nat} (pos : MemberPosition s j g 0 o f)
    (c : CtorPosition s j f idx) (minor : MinorBinder s j f c.slot c.fields c.minor)
    (unindexed : f.indexCount.val = 0) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat)
    (σ ρ : Nat → V) (args : List V) (major : V) (fs : List V)
    (fit : FitsS (evalTele M φ σ ((s.terms f.pre).length+1) ρ (familyRecType s n f)) (args ++ [major]))
    (ctorFit : FitsS (evalTele M φ σ ((s.terms f.params ++ s.terms c.fields).length) ρ
      (term (declarationNames n (formals s f.ind)) id (s.term (s.slot c.slot).ty)))
      (args.take (s.terms f.params).length ++ fs)) :
    let np := (s.terms f.params).length
    appList (args.getD (np + (s.terms f.motives).length + o + idx) empty) fs ∈ˢ
      app (args.getD np empty) (appList (M (n.constant c.slot.val) ((formals s f.ind).map φ))
        (args.take np ++ fs)) := by
  let ns := declarationNames n (familyRecFormals s f)
  obtain ⟨_,_,_,σr,params,motive,places⟩ := publishedMotiveSpine v groups ctors decode sealRow out pos
    unindexed n φ σ ρ args major fit
  obtain ⟨_,member,ctx⟩ := pos.memberRow
  obtain ⟨_,_,_,_,_,_,_,_,motEntry,_,_,_,_,_,_,_,_,_,preStored,_⟩ :=
    familyRecursorType v decode member ctx ns id Function.injective_id
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have pre : s.terms f.pre = (s.terms f.params ++ s.terms f.motives) ++ s.terms f.minors := by
    rw [hpre,hp,hmot,hmin,layout]
  have ord : OrderedBinders (s.terms f.pre) := hpre ▸ orderedPrefix v groups ctors sealRow out pos
  have parameter (x) (hx : x ∈ s.terms f.params) : x ∈ s.terms f.pre :=
    pre ▸ List.mem_append_left _ (List.mem_append_left _ hx)
  have ps : (args.take (s.terms f.params).length) = (s.terms f.params).map (fun x => σr (localDepth x)) := by
    rw [← params]
    exact List.map_congr_left (fun x hx => readLocal _ _ _ _ _ (ord.locals x (parameter x hx)))
  have ctorBound := boundedFvars (declarationNames n (formals s f.ind)) _ 0
    (Nat.le_of_eq (templateBounds v c.stored (.inl rfl)).1)
  rw [evalTele_congr_σ (σ' := σr) (by omega : ∀ l, l < 0 → σ l = σr l) _ ρ ctorBound] at ctorFit
  obtain ⟨frame,stable,fields,domains⟩ := c.fieldFrame v unpinned opens inst linst member ctx n φ
    σr ρ fs _ ps ctorFit
  have same (x : Expr) (hx : x ∈ s.terms f.pre) :
      eval M φ frame ρ (term ns id x) = eval M φ σr ρ (term ns id x) := by
    rw [readLocal _ _ _ _ _ (ord.locals _ hx),readLocal _ _ _ _ _ (ord.locals _ hx)]
    have hb := memberFvbBound hx
    have eq : x.fvb = localDepth x + 1 := congrArg Expr.fvb (ord.locals _ hx)
    exact stable _ (by omega)
  have mpre : s.term c.minor ∈ s.terms f.pre := pre ▸ List.mem_append_right _ (List.mem_of_getElem? c.atMinor)
  have typed := (placedMinor v groups ctors sealRow out pos c minor ns args (by simpa using fit.length_eq) places).2
  rw [← eval_congr_σ stable ρ (prefixAnnotationScope v preStored (minor.binder ▸ mpre) ns)] at typed
  have result := minor.applyAtFrame decode ns frame ρ typed domains
  have mparent : s.term f.motive ∈ s.terms f.pre :=
    pre ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? motEntry))
  have fe : (s.terms c.fields).map (fun x => eval M φ frame ρ (term ns id x)) = fs := by
    rw [← fields]
    exact List.map_congr_left (fun x hx => readLocal _ _ _ _ _ ((orderedOfLocals c.fieldsAfter).locals _ hx))
  have paramEq : (s.terms f.params).map (fun x => eval M φ frame ρ (term ns id x)) =
      args.take (s.terms f.params).length := (List.map_congr_left (fun x hx => same _ (parameter x hx))).trans params
  have levels := congrArg (List.map (ConLeche.Level.eval φ)) (familyUniverseLayout v member ctx n).2.2
  have us : (s.universes f.shifted).map (fun u => (level ns u).eval φ) = (formals s f.ind).map φ := by
    simpa [ns,List.map_map,Function.comp_def,ConLeche.Level.eval] using levels
  change eval M φ σr ρ (term ns id (s.term f.motive)) = _ at motive
  have ctorName : ns.constant c.slot.val = n.constant c.slot.val := rfl
  simpa only [ctorName,minor.noIndices unindexed,List.map_nil,appList,List.foldl_nil,List.map_append,fe,paramEq,
    same _ mparent,motive,us] using result

end VLean.AdmissionSoundness
