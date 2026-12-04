import Proof.AdmissionSoundness.RecursorMajor
import Proof.AdmissionSoundness.FamilyUniverses
import Proof.AdmissionSoundness.LocalLayout
import Proof.AdmissionSoundness.ProjectionBodies

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
open ConLeche.Expr

-- The major domain is under all prefix and index binders. Closing them
-- replaces a local at position i by the bound variable length - 1 - i.
private def bindLocals : List Nat → ConLeche.Expr → ConLeche.Expr
  | [], e => e
  | d :: ds, e => (bindLocals ds e).abstract1 d ds.length

private theorem bindFree (ds : List Nat) (k : Nat) (a : ConLeche.Expr) (h : k ∉ ds) :
    bindLocals ds (.fvar k a) = .fvar k a := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp_all [bindLocals,abstract1]

private theorem bindAt {ds : List Nat} (distinct : ds.Nodup) {i d : Nat} (atD : ds[i]? = some d)
    (a : ConLeche.Expr) : bindLocals ds (.fvar d a) = .bvar (ds.length - 1 - i) := by
  induction ds generalizing i with
  | nil => simp at atD
  | cons h t ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj atD
      simp [bindLocals,bindFree _ _ _ (List.nodup_cons.mp distinct).1,abstract1]
    | succ i =>
      change t[i]? = some d at atD
      rw [bindLocals,ih (List.nodup_cons.mp distinct).2 atD,abstract1]
      simp only [List.length_cons]; congr 1 <;> omega

private theorem abstractApps (ds : List ConLeche.Expr) (h : ConLeche.Expr) (d k : Nat) :
    (mkAppN h ds).abstract1 d k = mkAppN (h.abstract1 d k) (ds.map (·.abstract1 d k)) := by
  induction ds generalizing h with
  | nil => rfl
  | cons a xs ih => exact ih (.app h a)

private theorem bindApps (ks : List Nat) (n : ConLeche.Name) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) :
    bindLocals ks (mkAppN (.const n us) ds) = mkAppN (.const n us) (ds.map (bindLocals ks)) := by
  induction ks with
  | nil => simp [bindLocals]
  | cons k ks ih => simp only [bindLocals,ih,abstractApps,abstract1,List.map_map]; rfl

private theorem abstractDomain {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {a b : ConLeche.Expr} (tel : e.stripPis k = some (ds,.forallE a b)) (d start : Nat) :
    ∃ qs b', (e.abstract1 d start).stripPis k =
      some (qs,.forallE (a.abstract1 d (start+k)) b') := by
  induction k generalizing e ds start with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tel)
    exact ⟨[],_,rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ys,z⟩,ht,eq⟩ := Option.map_eq_some_iff.mp tel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨qs,b',h⟩ := ih ht (start+1)
      refine ⟨A.abstract1 d start :: qs,b',?_⟩
      simp [abstract1,stripPis,h,show start + 1 + k = start + (k + 1) by omega]

private theorem closedMajor (names : Names) (xs : List VLean.Expr)
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (a b : ConLeche.Expr) :
    ∃ ds b', (closePiAt names id xs (.forallE a b)).stripPis xs.length =
      some (ds,.forallE (bindLocals (xs.map localDepth) a) b') := by
  induction xs with
  | nil => exact ⟨[],b,rfl⟩
  | cons x xs ih =>
    obtain ⟨bs,b',h⟩ := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    obtain ⟨qs,z,hz⟩ := abstractDomain h (localDepth x) 0
    have vx := vars x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl k A =>
      refine ⟨term names id A :: qs,z,?_⟩
      simpa [closePiAt,stripPis,bindLocals,localDepth] using congrArg
        (Option.map fun (p : List ConLeche.Expr × ConLeche.Expr) => (term names id A :: p.1,p.2)) hz

private theorem abstractTail {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {body : ConLeche.Expr} (tel : e.stripPis k = some (ds,body)) (d start : Nat) :
    ∃ qs, (e.abstract1 d start).stripPis k = some (qs,body.abstract1 d (start+k)) := by
  induction k generalizing e ds start with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tel)
    exact ⟨[],rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ys,z⟩,ht,eq⟩ := Option.map_eq_some_iff.mp tel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨qs,h⟩ := ih ht (start+1)
      refine ⟨A.abstract1 d start :: qs,?_⟩
      simp [abstract1,stripPis,h,show start + 1 + k = start + (k + 1) by omega]

private theorem closedTail (names : Names) (xs : List VLean.Expr)
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (body : ConLeche.Expr) :
    ∃ ds, (closePiAt names id xs body).stripPis xs.length = some (ds,bindLocals (xs.map localDepth) body) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨bs,h⟩ := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    obtain ⟨qs,hz⟩ := abstractTail h (localDepth x) 0
    have vx := vars x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl k A =>
      refine ⟨term names id A :: qs,?_⟩
      simpa [closePiAt,stripPis,bindLocals,localDepth] using congrArg
        (Option.map fun (p : List ConLeche.Expr × ConLeche.Expr) => (term names id A :: p.1,p.2)) hz

private theorem bindApp (ks : List Nat) (a b : ConLeche.Expr) :
    bindLocals ks (.app a b) = .app (bindLocals ks a) (bindLocals ks b) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [bindLocals,ih,abstract1]

-- The terminal of a one-member recursor without indices is its motive
-- applied to the major. Its motive is immediately after the parameters.
theorem publishedRecursorResult {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names) :
    let pre := (s.terms f.pre).length
    let np := (s.terms f.params).length
    np < pre ∧ ∃ ds, (familyRecType s n f).stripPis (pre+1) =
      some (ds,.app (.bvar (pre-np)) (.bvar 0)) := by
  let names := declarationNames n (familyRecFormals s f)
  obtain ⟨ps,row,ctx⟩ := pos.memberRow
  obtain ⟨indices,_,d,A,_,_,size,rfl,mot,_,ty,_,_,_,_,_,_,afterPre,_⟩ :=
    familyRecursorType v decode row ctx names id Function.injective_id
  obtain rfl : indices = [] := List.length_eq_zero_iff.mp (size.trans unindexed)
  simp only [List.append_nil,List.nil_append,List.map_cons,List.map_nil,mkAppN] at ty
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have layoutF : s.terms f.pre = s.terms f.params ++ (s.terms f.motives ++ s.terms f.minors) := by
    rw [hp,hpre,hmot,hmin,layout,List.append_assoc]
  rw [pos.ordinal] at mot
  have hit : (s.terms f.pre)[(s.terms f.params).length]? = some (s.term f.motive) := by
    rw [layoutF,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp mot).1,mot]
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  refine ⟨lt,?_⟩
  let major := VLean.Expr.fvar d A
  let xs := s.terms f.pre ++ [major]
  have ha : LocalsAfter [major] (arrayFvb (s.terms f.pre)) :=
    .locals_after_snoc [] A _ d (Nat.zero_le _) afterPre (.locals_after_nil _)
  have ord : OrderedBinders xs := (hpre ▸ orderedPrefix v groups ctors sealRow out pos).join ha
  have hm : xs[(s.terms f.params).length]? = some (s.term f.motive) := by
    rwa [List.getElem?_append_left lt]
  have hj : xs[(s.terms f.pre).length]? = some major := by simp [xs]
  obtain ⟨ds,body⟩ := closedTail names xs ord.locals (.app (term names id (s.term f.motive)) (term names id major))
  have distinct := ord.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have loc := ord.locals _ (List.mem_of_getElem? hm)
  have atM : (xs.map localDepth)[(s.terms f.params).length]? = some (localDepth (s.term f.motive)) := by
    simp [List.getElem?_map,hm]
  have bd := bindAt distinct atM (term names id (localDomain (s.term f.motive)))
  have bm : bindLocals (xs.map localDepth) (term names id (s.term f.motive)) =
      .bvar (xs.length-1-(s.terms f.params).length) := by
    conv => lhs; arg 2; rw [loc]
    simpa only [term,id_eq,List.length_map] using bd
  have atJ : (xs.map localDepth)[(s.terms f.pre).length]? = some d := by simp [List.getElem?_map,hj,major,localDepth]
  have bj := bindAt distinct atJ (term names id A)
  have majorTerm : term names id major = .fvar d (term names id A) := rfl
  rw [bindApp,bm,majorTerm,bj] at body
  change ∃ _, (term names id (s.term (s.slot f.recursor).ty)).stripPis _ = _
  rw [ty]
  exact ⟨ds,by simpa [xs,major,term] using body⟩

-- The raw major domain of an index-free family has one bound-variable
-- argument per shared parameter, read at its position in the full prefix.
theorem publishedMajorPrefix {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {i o : Nat} (pos : MemberPosition s j g i o f)
    (unindexed : f.indexCount.val = 0) (n : Names) :
    let rp := (s.terms f.pre).length
    let np := (s.terms f.params).length
    ∃ ds body, (familyRecType s n f).stripPis rp = some (ds,.forallE
      (mkAppN (.const (n.constant f.ind.val) ((formals s f.ind).map .param))
        ((List.range np).map (fun i => .bvar (rp-1-i)))) body) := by
  let ns := declarationNames n (familyRecFormals s f)
  obtain ⟨_,row,ctx⟩ := pos.memberRow
  obtain ⟨indices,_,d,A,_,_,len,rfl,_,domain,ty,_,_,_,_,ind,_⟩ :=
    familyRecursorType v decode row ctx ns id Function.injective_id
  obtain rfl : indices = [] := List.length_eq_zero_iff.mp (len.trans unindexed)
  simp only [List.append_nil,List.nil_append] at domain ty
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have pre : s.terms f.pre = s.terms f.params ++ (s.terms f.motives ++ s.terms f.minors) := by
    rw [hpre,hp,hmot,hmin,layout,List.append_assoc]
  have ord : OrderedBinders (s.terms f.pre) := hpre ▸ orderedPrefix v groups ctors sealRow out pos
  rw [closePiAt,List.foldr_append] at ty
  let tail := (mkAppN (term ns id (s.term f.motive)) [term ns id (.fvar d A)]).abstract1 d 0
  change _ = closePiAt ns id (s.terms f.pre) (.forallE (term ns id A) tail) at ty
  obtain ⟨ds,b,peel⟩ := closedMajor ns _ ord.locals (term ns id A) tail
  rw [domain,ind] at peel
  change _ = some (_, ConLeche.Expr.forallE (bindLocals _ (mkAppN (.const _ ((s.universes f.shifted).map (level ns))) _)) _) at peel
  have shift : (s.universes f.shifted).map (level ns) = (formals s f.ind).map .param :=
    (familyUniverseLayout v row ctx n).2.2
  rw [bindApps,shift] at peel
  have eq : ((s.terms f.params).map (term ns id)).map (bindLocals ((s.terms f.pre).map localDepth)) =
      (List.range (s.terms f.params).length).map (fun i => .bvar ((s.terms f.pre).length-1-i)) := by
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp only [List.getElem_map,List.getElem_range]
    have lt : k < (s.terms f.params).length := by simpa using hk
    let x := (s.terms f.params)[k]
    have posAt : (s.terms f.pre)[k]? = some x := by rw [pre,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    have loc := ord.locals _ (List.mem_of_getElem? posAt)
    have atD : ((s.terms f.pre).map localDepth)[k]? = some (localDepth x) := by simp [List.getElem?_map,posAt]
    have bvar := bindAt (ord.increasing.imp (fun lt => Nat.ne_of_lt lt)) atD (term ns id (localDomain x))
    change bindLocals _ (term ns id x) = _
    conv => lhs; arg 2; arg 3; rw [loc]
    simpa only [term,id_eq,List.length_map] using bvar
  rw [eq] at peel
  change ∃ ds b, (term ns id _).stripPis _ = _
  rw [ty,domain,ind]
  exact ⟨ds,b,peel⟩

private theorem openPosition (names : Names) {xs : List VLean.Expr} (ordered : OrderedBinders xs)
    (ks : List ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
    (len : args.length = xs.length) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (i : Nat) (x : VLean.Expr) (atX : xs[i]? = some x) :
    args[i]? = some (instSeq args (args.length-1)
      ((bindLocals (xs.map localDepth) (term names id x)).instantiateLevelParams ks us)) := by
  obtain ⟨d,a,hx⟩ : ∃ d a, x = .fvar d a :=
    ⟨_,_,ordered.locals x (List.mem_of_getElem? atX)⟩
  subst x
  have indexed : (xs.map localDepth)[i]? = some d := by simp [List.getElem?_map,atX,localDepth]
  have bounded := (List.getElem?_eq_some_iff.mp atX).1
  have bound := bindAt (ordered.increasing.imp (fun lt => Nat.ne_of_lt lt)) indexed (term names id a)
  simp only [term,id_eq,bound,List.length_map,instantiateLevelParams]
  have hit := instSeq_bvar args (args.length-1) (xs.length-1-i) closed (by omega) (by omega)
  rwa [show args.length-1-(xs.length-1-i) = i by omega] at hit

-- Open the major of the published recursor at arbitrary actual parameters,
-- motives, minors and indices. The family levels and the parameter prefix are
-- exactly the comparands used by a direct recursor firing.
theorem directMajorDomain (names : Names) (params more : List VLean.Expr)
    (ordered : OrderedBinders (params ++ more)) (extra : List ConLeche.Expr)
    (n : ConLeche.Name) (vs : List ConLeche.Level) (tail : ConLeche.Expr)
    (ks : List ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
    (len : args.length = (params ++ more).length) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual ((closePiAt names id (params ++ more)
      (.forallE (mkAppN (.const n vs) (params.map (term names id) ++ extra)) tail)).instantiateLevelParams ks us)
        args = some (.forallE dom body)) :
    dom.getAppFn = .const n (vs.map (ConLeche.Level.subst ks us)) ∧
    dom.getAppArgs.take params.length = args.take params.length := by
  let xs := params ++ more
  let inst := fun e => instSeq args (args.length-1)
    ((bindLocals (xs.map localDepth) e).instantiateLevelParams ks us)
  obtain ⟨ds,b,peel⟩ := closedMajor names xs ordered.locals
    (mkAppN (.const n vs) (params.map (term names id) ++ extra)) tail
  have eq := residualDomain ks us args (len ▸ peel) res
  rw [bindApps,ConLeche.instantiateLevelParams_mkAppN,instSeq_mkAppN] at eq
  have same := ConLeche.instSeq_eq_self_of_bounded args (args.length-1)
    (e := ConLeche.Expr.const n (vs.map (ConLeche.Level.subst ks us))) (k := 0) rfl (by omega)
  simp only [instantiateLevelParams,same,List.map_map,List.map_append] at eq
  rw [eq,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppArgs_mkAppN]
  constructor
  · rfl
  · change ((params.map (fun x => inst (term names id x))) ++ (extra.map inst)).take params.length = _
    rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < params.length
    · have h := openPosition names ordered ks us args len closed i params[i]
        (by simp [List.getElem?_append_left hi,hi])
      simpa [List.getElem?_map,List.getElem?_take,hi,inst,xs] using h.symm
    · simp [List.getElem?_take,hi]

-- RecursorDomainAgreement for a rule of a directly admitted member, including
-- index arguments. The ordinary rule compares constructor formals and takes
-- parameters from the leading arguments in the recursor prefix.
theorem publishedComparands {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {i o : Nat} (pos : MemberPosition s j g i o f)
    (n : Names) (rl : ConLeche.RecRule) (plain : rl.fire = .plain) (us : List ConLeche.Level)
    (args : List ConLeche.Expr) (major : ConLeche.Expr)
    (len : args.length = (s.terms f.pre).length + f.indexCount.val)
    (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual ((familyRecType s n f).instantiateLevelParams (familyRecFormals s f) us) args =
      some (.forallE dom body)) :
    ∃ vs, dom.getAppFn = .const (n.constant f.ind.val) vs ∧
      ConLeche.recFireComparands rl (s.terms f.params).length (familyRecFormals s f) us
        (formals s f.ind) (args ++ [major]) (s.terms f.pre).length =
        (vs,dom.getAppArgs.take (s.terms f.params).length) := by
  let names := declarationNames n (familyRecFormals s f)
  obtain ⟨ps,row,ctx⟩ := pos.memberRow
  obtain ⟨indices,_,d,A,_,_,size,rfl,_,domain,ty,_,_,_,_,ind,afterPre,_⟩ :=
    familyRecursorType v decode row ctx names id Function.injective_id
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have layoutF : s.terms f.pre = s.terms f.params ++ (s.terms f.motives ++ s.terms f.minors) := by
    rw [hp,hpre,hmot,hmin,layout,List.append_assoc]
  have ord : OrderedBinders (s.terms f.pre ++ indices) :=
    (hpre ▸ orderedPrefix v groups ctors sealRow out pos).join afterPre
  rw [ind] at domain
  let F := s.terms f.params
  let more := (s.terms f.motives ++ s.terms f.minors) ++ indices
  have layoutAll : s.terms f.pre ++ indices = F ++ more := by rw [layoutF,List.append_assoc]
  change ConLeche.piResidual ((term names id _).instantiateLevelParams _ us) args = _ at res
  rw [ty,closePiAt,List.foldr_append] at res
  let tail := (mkAppN (term names id (s.term f.motive))
    ((indices ++ [VLean.Expr.fvar d A]).map (term names id))).abstract1 d 0
  change ConLeche.piResidual ((closePiAt names id (s.terms f.pre ++ indices)
    (.forallE (term names id A) tail)).instantiateLevelParams _ us) args = _ at res
  rw [layoutAll,domain,List.map_append] at res
  obtain ⟨hh,hp'⟩ := directMajorDomain names F more (layoutAll ▸ ord) _ _ _ tail _ us args
    (by rw [← layoutAll,List.length_append,size,len]) closed res
  have levels := (familyUniverseLayout v row ctx n).2.2
  rw [show (s.universes f.shifted).map (level names) = _ from levels,List.map_map] at hh
  refine ⟨_,hh,?_⟩
  have enough : F.length ≤ args.length := by rw [len,layoutF,List.length_append]; dsimp [F]; omega
  rw [ConLeche.recFireComparands,plain]
  apply Prod.ext
  · rfl
  · change (args ++ [major]).take F.length = dom.getAppArgs.take F.length
    rw [List.take_append_of_le_length enough,hp']

end VLean.AdmissionSoundness
