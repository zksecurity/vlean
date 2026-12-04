import Proof.AdmissionSoundness.FamilyRules

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Only these published messages advance the two folds of the sealed block.
def GroupProviders (s : Store) (j : Inputs s) : Prop :=
  ∀ g i offset ax rec er hash, j.available (.familyGroupChain g i offset ax rec er hash) →
    ∃ pubs, Admission s j pubs ∧
      (⟨1,.fixed,.familyGroupChain g i offset ax rec er hash⟩ : Publication) ∈ pubs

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

-- The predecessor digest is the actual lookup made by this constructor.
-- Keep it when tracing back so a different chain with the same length
-- cannot contribute an unrelated rule.
structure CtorPosition (s : Store) (j : Inputs s) (f : FamilyContext) (idx : Nat) where
  slot : Cell
  fields : Cell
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
  binderBounds : ∀ d a, .fvar d a ∈ s.terms f.pre ++ s.terms fields → a.lbr = 0
  equation : (∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b) →
    ∀ names index, Function.Injective index → term names index (s.term rhs) =
      closeAt names index (s.terms f.pre ++ s.terms fields)
        (ConLeche.Expr.mkAppN (term names index (s.term minor))
          ((s.terms fields ++ s.terms calls).map (term names index)))
  stored : s.stored .slot slot
  universes : (s.slot slot).u = (s.slot f.ind).u
  addressAt : ∃ ordinal root, ordinal.val = idx ∧
    (s.slot slot).address = s.tagged .addrMember [1,f.i,ordinal] [root]
  ruleAt : ∃ (ordinal : Cell) (rhsHash : Digest), ordinal.val = idx ∧ j.available (.exprHash rhs rhsHash) ∧
    (⟨1,.free,.recItem f.recursor ordinal
      (s.tagged .recRule [(s.exprArray fields).len] [(s.slot slot).address,rhsHash])⟩ : Publication) ∈ pubs

-- Keep the output of this constructor's own sealed row. A zero final
-- recursion flag implies that this prefix and this field chain are plain.
def CtorPosition.SealedPlain {s : Store} {j : Inputs s} {f : FamilyContext} {i : Nat}
    (c : CtorPosition s j f i) : Prop :=
  c.recursive = 0 ∧ ∃ q ax er nl spec rules,
    (⟨1,.free,.familyChain f q ax 0 er nl spec rules⟩ : Publication) ∈ c.pubs

set_option maxHeartbeats 2000000 in
private theorem ctorPred {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : CtorProviders s j) {f : FamilyContext} {n ax rec er nl : Cell} {spec rules : Digest}
    (read : j.available (.familyChain f n ax rec er nl spec rules)) (hn : 0 < n.val) :
    ∃ prev pax prec per pnl ps pr, n.val = prev.val + 1 ∧
      j.available (.familyChain f prev pax prec per pnl ps pr) ∧
      ∃ c : CtorPosition s j f prev.val, rec = 0 → prec = 0 ∧ c.SealedPlain := by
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
        ⟨k,fields,rhs,minor,_,row,?_,?_,?_,?_,calls,isRec,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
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
      · refine ⟨ctorIndex,rhsDigest,rfl,‹j.read (.exprHash rhs rhsDigest)›.1,?_⟩
        simp [‹f = _›,‹recRuleHash = _›]
      · intro zero
        change bitOr prevRecursive isRec = 0 at zero
        change prevRecursive = 0 ∧ isRec = 0 ∧ _
        have both : prevRecursive = 0 ∧ isRec = 0 := by
          rcases ‹IsBit prevRecursive› with h | h <;> rcases ‹IsBit isRec› with k | k <;>
            simp +decide [bitOr,h,k] at zero ⊢
        refine ⟨both.1,both.2,ctorIndex+1,ax,prevErasable * erasable,prevNullary * bit ((s.exprArray fields).len = 0),spec,rules,?_⟩
        simp [zero]

-- Every ordinal below the tail of the authenticated constructor fold has
-- an actual family_ctor row carrying its slot, RHS, minor and CtorData.
theorem ctorPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : CtorProviders s j) {f : FamilyContext} {n ax rec er nl : Cell} {spec rules : Digest}
    (read : j.available (.familyChain f n ax rec er nl spec rules)) :
    ∀ i < n.val, ∃ c : CtorPosition s j f i, rec = 0 → c.SealedPlain := by
  generalize he : n.val = count
  induction count generalizing n ax rec er nl spec rules with
  | zero => omega
  | succ count ih =>
    obtain ⟨p,_,_,_,_,_,_,hp,prev,pos,flags⟩ := ctorPred v providers read (by omega)
    have h : p.val = count := by omega
    intro i hi
    by_cases last : i = p.val
    · subst i; exact ⟨pos,fun zero => (flags zero).2⟩
    · obtain ⟨c,hc⟩ := ih prev h i (by omega)
      exact ⟨c,fun zero => hc (flags zero).1⟩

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
theorem groupPositions {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {n o ax rec er : Cell} {digest : Digest}
    (read : j.available (.familyGroupChain g n o ax rec er digest)) :
    ∃ fs, fs.length = n.val ∧ MemberOrder s j g fs o.val ∧
      (rec = 0 → ∀ f ∈ fs, ∀ i < (s.terms f.ctors).length,
        ∃ c : CtorPosition s j f i, c.SealedPlain) := by
  generalize he : n.val = count
  induction count using Nat.strongRecOn generalizing n o ax rec er digest with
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
      have constructors := ctorPositions v ctors ‹j.read (.familyChain ..)›.1
      refine ⟨fs ++ [family],by simp [len,← he,step],?_,?_⟩
      · rw [endOffset,ct.2.1,← countEq]
        apply MemberOrder.snoc ordered
        refine ⟨by rw [hf,len],by rw [hf],by simp [hf,hg],by simp [hf,hg],
          ⟨_,provider,by simp⟩,?_⟩
        rw [countEq,← ct.2.1]
        intro i hi
        exact ⟨(ctorPositions v ctors ‹j.read (.familyChain ..)›.1 i hi).choose⟩
      · intro flag f h i hi
        have both : groupPrevRecursive = 0 ∧ recursive = 0 := by
          rcases ‹IsBit groupPrevRecursive› with h | h <;> rcases ‹IsBit recursive› with k | k <;>
            simp +decide [bitOr,h,k] at flag ⊢
        rcases List.mem_append.mp h with early | last
        · exact plain both.1 f early i hi
        · obtain rfl := List.mem_singleton.mp last
          rw [countEq,← ct.2.1] at hi
          obtain ⟨c,hc⟩ := constructors i hi
          exact ⟨c,hc both.2⟩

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
