import Proof.AdmissionSoundness.FamilyRules

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Only these published messages advance the two folds of the sealed block.
def GroupProviders (s : Store) (j : Inputs s) : Prop :=
  ∀ g i offset ax rec er members, j.available (.familyGroupChain g i offset ax rec er members) →
    ∃ pubs, Admission s j pubs ∧
      (⟨1,.fixed,.familyGroupChain g i offset ax rec er members⟩ : Publication) ∈ pubs

def CtorProviders (s : Store) (j : Inputs s) : Prop :=
  ∀ f i ax rec er nl spec rules, j.available (.familyChain f i ax rec er nl spec rules) →
    ∃ pubs, (Admission s j pubs ∨ InductiveFamily s j pubs) ∧
      (⟨1,.free,.familyChain f i ax rec er nl spec rules⟩ : Publication) ∈ pubs

private theorem addVal {a b : Cell} (ha : Ranged a) (hb : Ranged b) :
    (a+b).val = a.val + b.val := by
  apply Nat.mod_eq_of_lt
  unfold Ranged at ha hb
  omega

private theorem nextVal {a : Cell} (ha : Ranged a) : (a+1).val = a.val+1 :=
  addVal ha (by unfold Ranged; decide)

-- The predecessor list is the actual lookup made by this constructor.
-- Keep it when tracing back so a different chain with the same length
-- cannot contribute an unrelated rule.
-- The minor annotation selected by family_ctor, before closing its fields.
-- Each result index also appears in the application returned by the constructor.
structure MinorBinder (s : Store) (j : Inputs s) (f : FamilyContext) (slot fields minor : Cell) where
  indices : List Expr
  depth : Nat
  type : Expr
  binder : s.term minor = .fvar depth type
  result : IndApp ((s.terms f.params ++ indices).foldl .app (s.term f.indConst))
    (s.terms f.block) f.i.val (s.universes f.shifted) (s.terms f.params) f.indexCount.val
  close : ClosePi j.abs (.app (indices.foldl .app (s.term f.motive))
      ((s.terms f.params ++ s.terms fields).foldl .app (.const slot.val (s.universes f.shifted))))
    (s.terms fields) type

structure CtorPosition (s : Store) (j : Inputs s) (f : FamilyContext) (idx : Nat) where
  slot : Cell
  fields : Cell
  fieldDomains : Cell
  rhs : Cell
  minor : Cell
  pubs : List Publication
  row : InductiveFamily s j pubs
  atCtor : (s.terms f.ctors)[idx]? = some (.const slot.val [])
  atRhs : (s.terms f.rhses)[idx]? = some (s.term rhs)
  atMinor : (s.terms f.minors)[f.offset.val + idx]? = some (s.term minor)
  dataAt : (⟨1,.free,.ctorData slot (s.exprArray f.params).len (s.exprArray fields).len f.rank⟩ :
    Publication) ∈ pubs
  calls : Cell
  recursive : Cell
  fieldsAfter : LocalsAfter (s.terms fields) (arrayFvb (s.terms f.pre))
  noCalls : PlainHypsRows s j → recursive = 0 → s.terms calls = []
  minorBinder : PlainHypsRows s j → recursive = 0 → Nonempty (MinorBinder s j f slot fields minor)
  binderBounds : ∀ d a, .fvar d a ∈ s.terms f.pre ++ s.terms fields → a.lbr = 0
  equation : (∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b) →
    ∀ names index, Function.Injective index → term names index (s.term rhs) =
      closeAt names index (s.terms f.pre ++ s.terms fields)
        (ConLeche.Expr.mkAppN (term names index (s.term minor))
          ((s.terms fields ++ s.terms calls).map (term names index)))
  stored : s.stored .slot slot
  universes : (s.slot slot).u = (s.slot f.ind).u
  addressAt : ∃ ordinal root, ordinal.val = idx ∧
    (s.slot slot).address = Value.record .addrMember [1,f.i,ordinal] [root]
  ruleAt : ∃ (ordinal : Cell) (rhsValue : Value), ordinal.val = idx ∧ s.termValue rhs = rhsValue ∧
    (⟨1,.free,.recItem f.recursor ordinal
      (Value.record .recRule [(s.exprArray fields).len] [(s.slot slot).address,rhsValue])⟩ : Publication) ∈ pubs

  storedFields : s.stored .exprArray fields
  openedDomains : ∃ t xs ds result rank pd,
    j.read (.lInst (s.slot slot).ty f.shifted t) ∧
    j.available (.openTele t f.block f.params 1 xs ds result rank) ∧
    LocalsAfter (s.terms xs) 0 ∧ s.terms xs = s.terms f.params ++ s.terms fields ∧
    s.terms ds = s.terms pd ++ s.terms fieldDomains ∧ (s.terms pd).length = (s.terms f.params).length

-- Keep the output of this constructor's own sealed row. A zero final
-- recursion flag implies that this prefix and this field chain are plain.
def CtorPosition.SealedPlain {s : Store} {j : Inputs s} {f : FamilyContext} {i : Nat}
    (c : CtorPosition s j f i) : Prop :=
  c.recursive = 0 ∧ ∃ q ax er nl spec rules,
    (⟨1,.free,.familyChain f q ax 0 er nl spec rules⟩ : Publication) ∈ c.pubs

-- The terminal familyChain carries three independent folds: recursion,
-- erasure and fieldlessness. The last two license large Prop elimination and K.
def CtorPosition.ErasableFields {s j f i} (c : CtorPosition s j f i) : Prop :=
  ∃ indices q, j.available (.familyFields f.block c.fields c.fieldDomains indices f.level 1 q) ∧
    (Ranged q → q.val ≤ f.ready.val) ∧
    IndApp ((s.terms f.params ++ s.terms indices).foldl .app (s.term f.indConst))
      (s.terms f.block) f.i.val (s.universes f.shifted) (s.terms f.params) f.indexCount.val

set_option maxHeartbeats 2000000 in
private theorem ctorPred {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : CtorProviders s j) {f : FamilyContext} {n ax rec er nl : Cell} {spec rules : Value}
    (read : j.available (.familyChain f n ax rec er nl spec rules)) (hn : 0 < n.val) :
    ∃ prev pax prec per pnl ps pr, n.val = prev.val + 1 ∧
      j.available (.familyChain f prev pax prec per pnl ps pr) ∧
      ∃ c : CtorPosition s j f prev.val, (rec = 0 → prec = 0 ∧ c.SealedPlain) ∧
        (er = 1 → per = 1 ∧ c.ErasableFields) ∧
        (nl = 1 → pnl = 1 ∧ (s.terms c.fields).length = 0) := by
  obtain ⟨pubs,ha | hf,out⟩ := providers _ _ _ _ _ _ _ _ read
  · cases ha <;> simp [MemberPublication.outputs] at out
    case adm_family =>
      obtain ⟨_,rfl,_,_,_,_,_,_⟩ := out
      exact False.elim (Nat.not_lt_zero _ hn)
  · have row := hf
    cases hf <;> simp [MemberPublication.outputs] at out
    case family_ctor =>
      expose_names
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := out
      have stored := (v.expressions ctorEntry (by apply ‹s.allStored .expr _›; simp)).1
      simp only [Store.exprView,‹(s.expr ctorEntry).kind = 3›,‹(s.expr ctorEntry).x = k›] at stored
      have el := (v.levelArrays (s.expr ctorEntry).y (by assumption)).2.1
      have nil : s.universes (s.expr ctorEntry).y = [] := List.length_eq_zero_iff.mp
        (by rw [← el,‹(s.levelArray (s.expr ctorEntry).y).len = 0›]; rfl)
      refine ⟨ctorIndex,previousMemberAxioms,prevRecursive,prevErasable,prevNullary,specChain,ruleChain,
        nextVal (by assumption),‹j.read (.familyChain ..)›.1,
        ⟨k,fields,domains,rhs,minor,_,row,?_,?_,?_,?_,calls,isRec,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
      · rw [‹f = _›]
        simpa [stored.2.2,nil] using lookupExpr ‹j.read (.get ctors ctorIndex ctorEntry)›.2
      · rw [‹f = _›]
        exact lookupExpr ‹j.read (.get rhses ctorIndex rhs)›.2
      · rw [‹f = _›]
        have h := lookupExpr ‹j.read (.get minors (offset + ctorIndex) minor)›.2
        rwa [addVal ‹Ranged offset› ‹Ranged ctorIndex›] at h
      · simp [‹f = _›]
      · have ordered := ‹j.read (.localsAfter fields (s.exprArray pre).fvb)›.2
        rw [‹f = _›]
        exact ((v.exprArrays pre (by apply ‹s.allStored .exprArray _›; simp)).2.2.2.1 ▸ ordered)
      · intro rows zero
        have h := ‹j.read (.familyHyps ..)›.1
        rw [zero] at h
        exact (plainHyps v rows h).2
      · intro rows zero
        have h := ‹j.read (.familyHyps ..)›.1
        rw [zero] at h
        have vars := (plainHyps v rows h).1
        have ex (e : Cell) (he) := (v.expressions e (‹s.allStored .expr _› _ he)).1
        have mb := ex minor (by simp)
        have mc := ex minorResult (by simp)
        have kc := ex ctorConst (by simp)
        simp only [Store.exprView,‹(s.expr minor).kind = 1›,‹(s.expr minor).y = minorTy›] at mb
        simp only [Store.exprView,‹(s.expr minorResult).kind = 4›,
          ‹(s.expr minorResult).x = atResult›,‹(s.expr minorResult).y = constructor›] at mc
        simp only [Store.exprView,‹(s.expr ctorConst).kind = 3›,
          ‹(s.expr ctorConst).x = k›,‹(s.expr ctorConst).y = shifted›] at kc
        have opened := ‹j.read (.closePi minorResult minorBinders minorTy)›.2
        simp only [Inputs.meaning] at opened
        rw [concatList ‹j.read (.concat fields hyps minorBinders)›.2,vars,List.append_nil,
          mc.2.2,appsEq ‹j.read (.apps motive resultIndices atResult)›.2,
          appsEq ‹j.read (.apps ctorConst fullFields constructor)›.2,
          concatList ‹j.read (.concat params fields fullFields)›.2,kc.2.2] at opened
        have target := ‹j.read (.indApp result block i shifted params nidx)›.2
        simp only [Inputs.meaning] at target
        rw [appsEq ‹j.read (.apps indConst fullResultIndices result)›.2,
          concatList ‹j.read (.concat params resultIndices fullResultIndices)›.2] at target
        rw [‹f = _›]
        exact ⟨⟨s.terms resultIndices,_,_,mb.2.1,target,opened⟩⟩
      · have bounded := (closeLamBounds ‹j.read (.closeLam rhsTail rhsBinders rhs)›.2).2
        rw [concatList ‹j.read (.concat pre fields rhsBinders)›.2] at bounded
        simpa [‹f = _›] using bounded
      · intro decode names index inj
        rw [‹f = _›]
        have h := closeEq decode ‹j.read (.closeLam rhsTail rhsBinders rhs)›.2 names index inj
        rw [concatList ‹j.read (.concat pre fields rhsBinders)›.2,
          appsEq ‹j.read (.apps rhsBody calls rhsTail)›.2,
          appsEq ‹j.read (.apps minor fields rhsBody)›.2,← List.foldl_append,
          RecursorProof.translateApps] at h
        exact h
      · exact ‹s.allStored .slot _› k (by simp)
      · rw [‹f = _›]; assumption
      · have checked := ‹constructorMember.Checks s j›
        have addr := checked.slotAddress.symm.trans checked.address
        rw [‹constructorMember = _›] at addr
        refine ⟨ctorIndex,(if constructorPrivate = 1 then root else constructorBound),rfl,?_⟩
        rw [‹f = _›]; exact addr
      · refine ⟨ctorIndex,rhsValue,rfl,‹s.termValue rhs = rhsValue›,?_⟩
        simp [‹f = _›,‹recRuleValue = _›]
      · exact ‹s.allStored .exprArray _› _ (by simp)
      · rw [‹f = _›]
        have ar (a) (ha) := (v.exprArrays a (‹s.allStored .exprArray _› _ ha)).2.1
        exact ⟨kShifted,fullFields,fullDomains,result,premise3Rank,paramDomains,
          ‹j.read (.lInst (s.slot k).ty shifted kShifted)›,
          ‹j.read (.openTele kShifted block params 1 fullFields fullDomains result premise3Rank)›.1,
          ‹j.read (.localsAfter fullFields 0)›.2,concatList ‹j.read (.concat params fields fullFields)›.2,
          concatList ‹j.read (.concat paramDomains domains fullDomains)›.2,
          (ar paramDomains (by simp)).symm.trans ((congrArg Fin.val ‹(s.exprArray paramDomains).len =
            (s.exprArray params).len›).trans (ar params (by simp)))⟩
      · refine ⟨?_,?_,?_⟩
        · intro zero
          change bitOr prevRecursive isRec = 0 at zero
          change prevRecursive = 0 ∧ isRec = 0 ∧ _
          have both : prevRecursive = 0 ∧ isRec = 0 := by
            rcases ‹IsBit prevRecursive› with h | h <;> rcases ‹IsBit isRec› with k | k <;>
              simp +decide [bitOr,h,k] at zero ⊢
          refine ⟨both.1,both.2,ctorIndex+1,ax,prevErasable * erasable,prevNullary * bit ((s.exprArray fields).len = 0),spec,rules,?_⟩
          simp [zero]
        · intro one
          change prevErasable * erasable = 1 at one
          rcases ‹IsBit prevErasable› with he | he
          · simp +decide [he,Fin.zero_mul] at one
          · have er : erasable = 1 := by simpa [he,Fin.one_mul] using one
            refine ⟨he,resultIndices,premise2Rank,?_,?_,?_⟩
            · simpa only [‹f = _›,← er] using ‹j.read (.familyFields ..)›.1
            · rw [‹f = _›]
              intro rq
              change premise2Rank.val ≤ ready.val
              have readyRange := ‹Ranged ready›
              have le := ‹Le28 premise2Rank ready›
              simp only [Le28,Ranged,Fin.val_sub] at le rq readyRange
              omega
            · have h := ‹j.read (.indApp result block i shifted params nidx)›.2
              simp only [Inputs.meaning] at h
              rw [appsEq ‹j.read (.apps indConst fullResultIndices result)›.2,
                concatList ‹j.read (.concat params resultIndices fullResultIndices)›.2] at h
              simpa only [‹f = _›] using h
        · intro one
          change prevNullary * bit ((s.exprArray fields).len = 0) = 1 at one
          rcases ‹IsBit prevNullary› with hn | hn
          · simp +decide [hn,Fin.zero_mul] at one
          · have empty : (s.exprArray fields).len = 0 := by
              apply Classical.byContradiction
              intro h
              simp +decide [hn,bit,h,Fin.mul_zero] at one
            exact ⟨hn,((v.exprArrays fields (by apply ‹s.allStored .exprArray _›; simp)).2.1.symm.trans (congrArg Fin.val empty))⟩

-- Every ordinal below the tail of the authenticated constructor fold has
-- an actual family_ctor row carrying its slot, RHS, minor and CtorData.
theorem licensedCtorPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : CtorProviders s j) {f : FamilyContext} {n ax rec er nl : Cell} {spec rules : Value}
    (read : j.available (.familyChain f n ax rec er nl spec rules)) :
    ∀ i < n.val, ∃ c : CtorPosition s j f i,
      (rec = 0 → c.SealedPlain) ∧ (er = 1 → c.ErasableFields) ∧ (nl = 1 → (s.terms c.fields).length = 0) := by
  generalize he : n.val = count
  induction count generalizing n ax rec er nl spec rules with
  | zero => omega
  | succ count ih =>
    obtain ⟨p,_,_,_,_,_,_,hp,prev,pos,flags⟩ := ctorPred v providers read (by omega)
    have h : p.val = count := by omega
    intro i hi
    by_cases last : i = p.val
    · subst i; exact ⟨pos,fun h => (flags.1 h).2,fun h => (flags.2.1 h).2,fun h => (flags.2.2 h).2⟩
    · obtain ⟨c,hc,he,hn⟩ := ih prev h i (by omega)
      exact ⟨c,fun h => hc (flags.1 h).1,fun h => he (flags.2.1 h).1,fun h => hn (flags.2.2 h).1⟩

theorem ctorPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : CtorProviders s j) {f : FamilyContext} {n ax rec er nl : Cell} {spec rules : Value}
    (read : j.available (.familyChain f n ax rec er nl spec rules)) :
    ∀ i < n.val, ∃ c : CtorPosition s j f i, rec = 0 → c.SealedPlain := by
  intro i hi
  obtain ⟨c,h,_,_⟩ := licensedCtorPositions v providers read i hi
  exact ⟨c,h⟩

-- Each member consumes the previous offset; its constructors occupy exactly
-- the next contiguous interval in the group's minor array.
structure MemberPosition (s : Store) (j : Inputs s) (g : FamilyGroupContext)
    (formers minors : Nat) (f : FamilyContext) : Prop where
  ordinal : f.i.val = formers
  offset : f.offset.val = minors
  groupArrays : f.block = g.block ∧ f.recEntries = g.recEntries ∧ f.params = g.params ∧
    f.shifted = g.shifted ∧ f.pre = g.pre ∧ f.motives = g.motives ∧ f.minors = g.minors
  span : f.ready = g.ready ∧ f.rank = g.rank ∧ f.root = g.root
  memberRow : ∃ pubs, Admission s j pubs ∧ (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs
  constructors : ∀ i < (s.terms f.ctors).length, Nonempty (CtorPosition s j f i)

inductive MemberOrder (s : Store) (j : Inputs s) (g : FamilyGroupContext) :
    List FamilyContext → Nat → Prop where
  | nil : MemberOrder s j g [] 0
  | snoc {fs o f} : MemberOrder s j g fs o → MemberPosition s j g fs.length o f →
      MemberOrder s j g (fs ++ [f]) (o + (s.terms f.ctors).length)

set_option maxHeartbeats 2000000 in
theorem licensedGroupPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {n o ax rec er : Cell} {members : Value}
    (read : j.available (.familyGroupChain g n o ax rec er members)) :
    ∃ fs, fs.length = n.val ∧ MemberOrder s j g fs o.val ∧
      (∀ f ∈ fs, ∀ i < (s.terms f.ctors).length,
        ∃ c : CtorPosition s j f i, (rec = 0 → c.SealedPlain) ∧ (er = 1 → c.ErasableFields)) := by
  generalize he : n.val = count
  induction count using Nat.strongRecOn generalizing n o ax rec er members with
  | ind count ih =>
    obtain ⟨pubs,row,out⟩ := groups _ _ _ _ _ _ _ read
    have provider := row
    cases row <;> simp [MemberPublication.outputs] at out
    case adm_family_block =>
      obtain ⟨_,rfl,rfl,_,_,_,_⟩ := out
      exact ⟨[],he ▸ rfl,.nil,by simp⟩
    case adm_family =>
      expose_names
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := out
      have step := nextVal ‹Ranged i›
      obtain ⟨fs,len,ordered,plain⟩ := ih i.val (by omega)
        ‹j.read (.familyGroupChain ..)›.1 rfl
      have ct := v.exprArrays ctors_1 (by apply ‹s.allStored .exprArray _›; simp)
      have endOffset := addVal ‹Ranged offset› ct.1
      have hf := ‹family = _›
      have hg := ‹g = _›
      have countEq : family.ctors = ctors_1 := by rw [hf]
      have constructors := licensedCtorPositions v ctors ‹j.read (.familyChain ..)›.1
      refine ⟨fs ++ [family],by simp [len,← he,step],?_,?_⟩
      · rw [endOffset,ct.2.1,← countEq]
        apply MemberOrder.snoc ordered
        refine ⟨by rw [hf,len],by rw [hf],by simp [hf,hg],by simp [hf,hg],
          ⟨_,provider,by simp⟩,?_⟩
        rw [countEq,← ct.2.1]
        intro i hi
        exact ⟨(constructors i hi).choose⟩
      · intro f h i hi
        have both (flag : bitOr groupPrevRecursive recursive = 0) : groupPrevRecursive = 0 ∧ recursive = 0 := by
          rcases ‹IsBit groupPrevRecursive› with h | h <;> rcases ‹IsBit recursive› with k | k <;>
            simp +decide [bitOr,h,k] at flag ⊢
        have erased (flag : groupPrevErasable * erasable = 1) : groupPrevErasable = 1 ∧ erasable = 1 := by
          rcases ‹IsBit groupPrevErasable› with h | h <;> rcases ‹IsBit erasable› with k | k <;>
            simp +decide [h,k] at flag ⊢
        rcases List.mem_append.mp h with early | last
        · obtain ⟨c,hr,he⟩ := plain f early i hi
          exact ⟨c,fun z => hr (both z).1,fun e => he (erased e).1⟩
        · obtain rfl := List.mem_singleton.mp last
          rw [countEq,← ct.2.1] at hi
          obtain ⟨c,hr,he,_⟩ := constructors i hi
          exact ⟨c,fun z => hr (both z).2,fun e => he (erased e).2⟩

theorem groupPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {n o ax rec er : Cell} {members : Value}
    (read : j.available (.familyGroupChain g n o ax rec er members)) :
    ∃ fs, fs.length = n.val ∧ MemberOrder s j g fs o.val ∧
      (rec = 0 → ∀ f ∈ fs, ∀ i < (s.terms f.ctors).length,
        ∃ c : CtorPosition s j f i, c.SealedPlain) := by
  obtain ⟨fs,len,order,flags⟩ := licensedGroupPositions v groups ctors read
  refine ⟨fs,len,order,?_⟩
  intro zero f hf i hi
  obtain ⟨c,plain,_⟩ := flags f hf i hi
  exact ⟨c,plain zero⟩

set_option maxHeartbeats 2000000 in
theorem sealedPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication}
    (row : Admission s j pubs) (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs) :
    ∃ fs, fs.length = (s.terms g.block).length ∧ MemberOrder s j g fs (s.terms g.minors).length ∧
      s.terms g.pre = s.terms g.params ++ s.terms g.motives ++ s.terms g.minors ∧
      LocalsAfter (s.terms g.motives) (arrayFvb (s.terms g.params)) ∧
      LocalsAfter (s.terms g.minors) (arrayFvb (s.terms g.params ++ s.terms g.motives)) := by
  cases row <;> simp [MemberPublication.outputs] at out
  case adm_family_block =>
    expose_names
    obtain ⟨rfl,rfl⟩ := out
    obtain ⟨fs,len,order,_⟩ := groupPositions v groups ctors ‹j.read (.familyGroupChain ..)›.1
    subst g
    simp only
    have ar (a) (ha : a ∈ [block,recEntries,params,motives,minors,pre,prefixWithMotives]) :=
      v.exprArrays a (‹s.allStored .exprArray _› _ ha)
    have pm := concatList ‹j.read (.concat params motives prefixWithMotives)›.2
    have m := ‹j.read (.localsAfter motives (s.exprArray params).fvb)›.2
    have mi := ‹j.read (.localsAfter minors (s.exprArray prefixWithMotives).fvb)›.2
    change LocalsAfter _ _ at m mi
    rw [(ar params (by simp)).2.2.2.1] at m
    rw [(ar prefixWithMotives (by simp)).2.2.2.1,pm] at mi
    exact ⟨fs,len.trans (ar block (by simp)).2.1,(ar minors (by simp)).2.1 ▸ order,
      (concatList ‹j.read (.concat prefixWithMotives minors pre)›.2).trans (by rw [pm]),m,mi⟩

-- A zero flag on the sealed group rules out recursive calls at every
-- constructor, through both bitOr folds and at the same authenticated RHS.
set_option maxHeartbeats 2000000 in
theorem sealedPlainPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {pubs : List Publication} (sealRow : Admission s j pubs)
    (published : (⟨1,.free,.familyGroup g 0⟩ : Publication) ∈ pubs) :
    ∃ fs, fs.length = (s.terms g.block).length ∧ MemberOrder s j g fs (s.terms g.minors).length ∧
      ∀ f ∈ fs, ∀ i < (s.terms f.ctors).length, ∃ c : CtorPosition s j f i, c.SealedPlain := by
  cases sealRow <;> simp [MemberPublication.outputs] at published
  case adm_family_block =>
    expose_names
    obtain ⟨rfl,zero⟩ := published
    obtain ⟨fs,len,order,flags⟩ := groupPositions v groups ctors ‹j.read (.familyGroupChain ..)›.1
    rw [‹g = _›] at order ⊢
    have ar (a) (ha : a ∈ [block,recEntries,params,motives,minors,pre,prefixWithMotives]) :=
      v.exprArrays a (‹s.allStored .exprArray _› _ ha)
    exact ⟨fs,len.trans (ar block (by simp)).2.1,(ar minors (by simp)).2.1 ▸ order,flags zero.symm⟩

end VLean.AdmissionSoundness
