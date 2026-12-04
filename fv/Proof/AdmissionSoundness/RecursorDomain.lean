import Proof.Families.MajorDomain
import Proof.AdmissionSoundness.RecursorMajor
import Proof.AdmissionSoundness.FamilyUniverses
import Proof.AdmissionSoundness.LocalLayout
import Proof.AdmissionSoundness.ProjectionBodies

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness
open ConLeche.Expr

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
