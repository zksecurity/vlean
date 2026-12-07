import Proof.Families.DeterministicNullary

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem slotAt {xs : List Expr} {x : Expr} {r : Nat → Nat} {n len j : Nat}
    (slots : xs.map (r ∘ localDepth) = List.range' n len) (atX : xs[j]? = some x) :
    r (localDepth x) = n + j := by
  have bound : j < len := by
    have := (List.getElem?_eq_some_iff.mp atX).1
    have count := congrArg List.length slots
    simp at count
    omega
  have eq := congrArg (fun l : List Nat => l[j]?) slots
  have lt : j < (List.range' n len).length := by simpa using bound
  rw [List.getElem?_map,atX,List.getElem?_eq_getElem lt] at eq
  exact Option.some.inj (by simpa using eq)

/-- All minors and equations line up in declaration order when every constructor
is nullary. The flag equality is supplied independently by the block sort. -/
theorem IndexedFrame.nullaryDeterminism {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedFrame roles ann Γ b m) (b₁ : IndexedFrame roles' ann' Γ' b' m')
    (n n' : Names) (counts : m.ctors.length = m'.ctors.length)
    (fields : ∀ j (jA : j < m.ctors.length) (jB : j < m'.ctors.length),
      m.ctors[j].numFields = 0 ∧ m'.ctors[j].numFields = 0)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    (u : b.numUniverses = b'.numUniverses) (p : b.numParams = b'.numParams)
    (idx : m.numIndices = m'.numIndices) (large : b.large = b'.large)
    (seq : ∃ k l, PiTail m.former.type k (.sort l))
    (seq' : ∃ k l, PiTail m'.former.type k (.sort l))
    (formerName : n.constant m.former.index = n'.constant m'.former.index)
    (ctorIdentity : ∀ j (jA : j < m.ctors.length) (jB : j < m'.ctors.length),
      n.constant m.ctors[j].index = n'.constant m'.ctors[j].index ∧
        (m.ctors[j].translate n (familyFormals b.numUniverses)).type =
        (m'.ctors[j].translate n' (familyFormals b'.numUniverses)).type)
    (formerType : (m.former.translate n (familyFormals b.numUniverses)).type =
      (m'.former.translate n' (familyFormals b'.numUniverses)).type)
    (rc : m.recursor.type.fvb = 0) (rc' : m'.recursor.type.fvb = 0)
    (rr : ∀ c ∈ m.ctors, c.rhs.fvb = 0) (rr' : ∀ c ∈ m'.ctors, c.rhs.fvb = 0) :
    (m.recursor.translate n b.recFormals).type = (m'.recursor.translate n' b'.recFormals).type ∧
      m.ctors.map (blockRule b n) = m'.ctors.map (blockRule b' n') := by
  let ns := declarationNames n b.recFormals
  let ns' := declarationNames n' b'.recFormals
  obtain ⟨r,ir,ap,ai,ad,am,amins⟩ := a.positioned n
  obtain ⟨r',ir',bp,bi,bd,bm,bmins⟩ := b₁.positioned n'
  have len : a.prefixVars.length = b₁.prefixVars.length := by
    simp [IndexedFrame.prefixVars,a.former.paramCount,b₁.former.paramCount,a.minorCount,b₁.minorCount,counts,p]
  have positions : (a.params ++ a.indices).map (r ∘ localDepth) =
      (b₁.params ++ b₁.indices).map (r' ∘ localDepth) := by
    rw [List.map_append,List.map_append,ap,ai,bp,bi,p,len,idx]
  obtain ⟨pars,ind,_⟩ := a.alignFormer b₁ n n' r r' wrappers p seq seq' formerType positions
  change a.params.map (term ns r) = b₁.params.map (term ns' r') at pars
  change a.indices.map (term ns r) = b₁.indices.map (term ns' r') at ind
  have major := a.alignMajor b₁ n n' r r' formerName u pars ind
  have motiveType := a.alignMotive b₁ n n' r r' ir ir' large u major ind
  have mot : term ns r a.motive = term ns' r' b₁.motive := by
    change ConLeche.Expr.fvar (r a.motiveDepth) (term ns r a.motiveType) = _
    change _ = ConLeche.Expr.fvar (r' b₁.motiveDepth) (term ns' r' b₁.motiveType)
    rw [ad,bd,p,motiveType]
  have majorVar : term ns r a.major = term ns' r' b₁.major := by
    change ConLeche.Expr.fvar (r a.majorDepth) (term ns r a.majorType) =
      ConLeche.Expr.fvar (r' b₁.majorDepth) (term ns' r' b₁.majorType)
    rw [am,bm,len,idx,major]
  have aligned (j : Nat) (hj : j < m.ctors.length) (hj' : j < m'.ctors.length) :
      ∃ (minor minor' : Expr), a.minors[j]? = some minor ∧ b₁.minors[j]? = some minor' ∧
        term ns r minor = term ns' r' minor' ∧ CloseLam Abs minor a.prefixVars m.ctors[j].rhs ∧
        CloseLam Abs minor' b₁.prefixVars m'.ctors[j].rhs := by
    let c := m.ctors[j]
    let c' := m'.ctors[j]
    obtain ⟨fj,fj'⟩ := fields j hj hj'
    obtain ⟨ctorName,ctorType⟩ := ctorIdentity j hj hj'
    obtain ⟨minor,d,A,shifted,pds,is,hit,mvar,mtype,shift,oa,rhs⟩ := a.nullaryRule ⟨j,hj⟩ fj
    obtain ⟨minor',d',A',shifted',pds',is',hit',mvar',mtype',shift',ob,rhs'⟩ :=
      b₁.nullaryRule ⟨j,hj'⟩ fj'
    have dp : r d = b.numParams+1+j := slotAt amins (show a.minors[j]? = some (.fvar d A) by rw [← mvar]; exact hit)
    have dp' : r' d' = b'.numParams+1+j := slotAt bmins (show b₁.minors[j]? = some (.fvar d' A') by rw [← mvar']; exact hit')
    have sh : term ns r shifted = term ns' r' shifted' :=
      (translatedShift b n r shift).trans (ctorType.trans (translatedShift b' n' r' shift').symm)
    have np : a.params.length = b₁.params.length := a.former.paramCount.trans (p.trans b₁.former.paramCount.symm)
    obtain ⟨_,_,endTy⟩ := OpensWith.translateUnique (n := ns) (n' := ns') wrappers oa
      (by simpa only [np] using ob) sh (ap.trans (p ▸ bp).symm)
      (by rw [List.take_length,np,List.take_length]; exact pars)
    have result : is.map (term ns r) = is'.map (term ns' r') := by
      have read := congrArg ConLeche.Expr.getAppArgs endTy
      unfold apps at read
      simp only [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN,term,ConLeche.Expr.getAppArgs,
        List.nil_append,List.map_append,pars] at read
      exact List.append_cancel_left read
    have strippedCt : term ns r (.const c.index (universes b.numUniverses b.large.toNat)) =
        term ns' r' (.const c'.index (universes b'.numUniverses b'.large.toNat)) := by
      change ConLeche.Expr.const (n.constant c.index) ((universes b.numUniverses b.large.toNat).map (level ns)) =
        ConLeche.Expr.const (n'.constant c'.index) ((universes b'.numUniverses b'.large.toNat).map (level ns'))
      rw [show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n,
        show (universes b'.numUniverses b'.large.toNat).map (level ns') = _ from selectedFormals b' n',u,ctorName]
    have minorEq : term ns r minor = term ns' r' minor' := by
      rw [mvar,mvar']
      change ConLeche.Expr.fvar (r d) (term ns r A) = ConLeche.Expr.fvar (r' d') (term ns' r' A')
      rw [dp,dp',p,mtype,mtype']
      change ConLeche.Expr.fvar _ (.app (term ns r (apps a.motive is))
        (term ns r (apps (.const c.index (universes b.numUniverses b.large.toNat)) a.params))) =
        ConLeche.Expr.fvar _ (.app (term ns' r' (apps b₁.motive is'))
          (term ns' r' (apps (.const c'.index (universes b'.numUniverses b'.large.toNat)) b₁.params)))
      unfold apps
      simp only [RecursorProof.translateApps,mot,result,strippedCt,pars]
    exact ⟨minor,minor',hit,hit',minorEq,rhs,rhs'⟩
  have minors : a.minors.map (term ns r) = b₁.minors.map (term ns' r') := by
    apply List.ext_getElem (by simp [a.minorCount,b₁.minorCount,counts])
    intro j ha hb
    have hj : j < m.ctors.length := by simpa [a.minorCount] using ha
    have hj' : j < m'.ctors.length := by simpa [b₁.minorCount] using hb
    obtain ⟨minor,minor',atA,atB,same,_,_⟩ := aligned j hj hj'
    rw [List.getElem_map,List.getElem_map]
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp atA
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp atB
    exact same
  refine ⟨a.alignRecursor b₁ n n' r r' ir ir' rc rc' pars ind minors mot majorVar,?_⟩
  have pre : a.prefixVars.map (term ns r) = b₁.prefixVars.map (term ns' r') := by
    simp only [IndexedFrame.prefixVars,List.map_append,List.map_cons,pars,mot,minors]
  apply List.ext_getElem (by simp [counts])
  intro j ha hb
  have hj : j < m.ctors.length := by simpa using ha
  have hj' : j < m'.ctors.length := by simpa using hb
  obtain ⟨minor,minor',_,_,same,body,body'⟩ := aligned j hj hj'
  obtain ⟨name,_⟩ := ctorIdentity j hj hj'
  obtain ⟨nf,nf'⟩ := fields j hj hj'
  have rhs := closeLamUnique ir ir' body body' same pre (rr _ (List.getElem_mem hj)) (rr' _ (List.getElem_mem hj'))
  simp only [List.getElem_map,blockRule,name,nf,nf']
  change ConLeche.RecRule.mk _ 0 .plain (term ns id m.ctors[j].rhs) =
    ConLeche.RecRule.mk _ 0 .plain (term ns' id m'.ctors[j].rhs)
  rw [rhs]

private theorem positiveAtZero (u : Level) : positive u = decide (0 < value (fun _ => 0) u) := by
  induction u with
  | zero => rfl
  | param => rfl
  | succ a ih => simp [positive,value]
  | max a b ih kh =>
    have eq : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) ↔
      0 < value (fun _ => 0) a ∨ 0 < value (fun _ => 0) b := by omega
    simp [positive,value,ih,kh,eq,Bool.decide_or]
  | imax a b ih kh =>
    by_cases zero : value (fun _ => 0) b = 0
    · simp [positive,value,kh,zero]
    · have h : 0 < value (fun _ => 0) b := Nat.pos_of_ne_zero zero
      have pos : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) := by omega
      simp [positive,value,kh,zero,h,pos]

/-- The nonrecursive nullary case, including Bool and Eq. Indices and field
counts follow from the translated identity; no candidate recursor data is an
input to the comparison. -/
theorem IndexedMember.nullaryDeterminism {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedMember roles ann Γ b m) (b₁ : IndexedMember roles' ann' Γ' b' m')
    (n n' : Names) (counts : m.ctors.length = m'.ctors.length)
    (nullary : ∀ c ∈ m'.ctors, c.numFields = 0)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    (u : b.numUniverses = b'.numUniverses) (p : b.numParams = b'.numParams)
    (seq : ∃ k l, PiTail m.former.type k (.sort l))
    (seq' : ∃ k l, PiTail m'.former.type k (.sort l))
    (formerName : n.constant m.former.index = n'.constant m'.former.index)
    (ctorIdentity : ∀ j (jA : j < m.ctors.length) (jB : j < m'.ctors.length),
      n.constant m.ctors[j].index = n'.constant m'.ctors[j].index ∧
        (m.ctors[j].translate n (familyFormals b.numUniverses)).type =
        (m'.ctors[j].translate n' (familyFormals b'.numUniverses)).type)
    (formerType : (m.former.translate n (familyFormals b.numUniverses)).type =
      (m'.former.translate n' (familyFormals b'.numUniverses)).type)
    (rc : m.recursor.type.fvb = 0) (rc' : m'.recursor.type.fvb = 0)
    (rr : ∀ c ∈ m.ctors, c.rhs.fvb = 0) (rr' : ∀ c ∈ m'.ctors, c.rhs.fvb = 0) :
    (m.recursor.translate n b.recFormals).type = (m'.recursor.translate n' b'.recFormals).type ∧
      m.ctors.map (blockRule b n) = m'.ctors.map (blockRule b' n') := by
  obtain ⟨x⟩ := a.frame
  obtain ⟨y⟩ := b₁.frame
  have idx : m.numIndices = m'.numIndices := by
    obtain ⟨k,l,tail⟩ := seq
    obtain ⟨k',l',tail'⟩ := seq'
    have h := (namedPiCount_of tail rfl (declarationNames n (familyFormals b.numUniverses))).symm.trans
      ((congrArg namedPiCount formerType).trans
        (namedPiCount_of tail' rfl (declarationNames n' (familyFormals b'.numUniverses))))
    have l := a.binderCount tail
    have r := b₁.binderCount tail'
    omega
  have fields (j : Nat) (hj : j < m.ctors.length) (hj' : j < m'.ctors.length) :
      m.ctors[j].numFields = 0 ∧ m'.ctors[j].numFields = 0 := by
    obtain ⟨k,z,tail,last⟩ := ctorSpine m.ctors[j].type
    obtain ⟨k',z',tail',last'⟩ := ctorSpine m'.ctors[j].type
    obtain ⟨_,_,_,_,ctor⟩ := x.constructors ⟨j,hj⟩
    obtain ⟨_,_,_,_,ctor'⟩ := y.constructors ⟨j,hj'⟩
    have same := (namedPiCount_of tail last (declarationNames n (familyFormals b.numUniverses))).symm.trans
      ((congrArg namedPiCount (ctorIdentity j hj hj').2).trans
        (namedPiCount_of tail' last' (declarationNames n' (familyFormals b'.numUniverses))))
    have la := ctor.fieldCount tail last
    have lb := ctor'.fieldCount tail' last'
    have pa := x.former.paramCount
    have pb := y.former.paramCount
    have zero := nullary _ (List.getElem_mem hj')
    refine ⟨?_,zero⟩
    change x.params.length + m.ctors[j].numFields = k at la
    change y.params.length + m'.ctors[j].numFields = k' at lb
    omega
  have large : b.large = b'.large := by
    by_cases one : m.ctors.length = 1
    · obtain ⟨c,cs⟩ := List.length_eq_one_iff.mp one
      obtain ⟨c',cs'⟩ := List.length_eq_one_iff.mp (counts.symm.trans one)
      have zeros := fields 0 (by omega) (by omega)
      exact (a.singletonNullaryLarge cs (by simpa [cs] using zeros.1)).trans
        (b₁.singletonNullaryLarge cs' (by simpa [cs'] using zeros.2)).symm
    · let ns := declarationNames n b.recFormals
      let ns' := declarationNames n' b'.recFormals
      obtain ⟨r,_,xp,xi,_,_,_⟩ := x.positioned n
      obtain ⟨r',_,yp,yi,_,_,_⟩ := y.positioned n'
      have size : x.prefixVars.length = y.prefixVars.length := by
        simp [IndexedFrame.prefixVars,x.former.paramCount,y.former.paramCount,x.minorCount,y.minorCount,p,counts]
      have slots : (x.params ++ x.indices).map (r ∘ localDepth) =
          (y.params ++ y.indices).map (r' ∘ localDepth) := by
        rw [List.map_append,List.map_append,xp,xi,yp,yi,p,idx,size]
      obtain ⟨_,_,results⟩ := x.alignFormer y n n' r r' wrappers p seq seq' formerType slots
      have level : (level ns x.blockLevel).eval (fun _ => 0) = (level ns' y.blockLevel).eval (fun _ => 0) :=
        (x.former.sameLevel.eval ns _).symm.trans
          ((congrArg (ConLeche.Level.eval (fun _ => 0)) results).trans (y.former.sameLevel.eval ns' _))
      rw [readLevel,readLevel] at level
      have positiveEq : positive x.blockLevel = positive y.blockLevel := by
        rw [positiveAtZero,positiveAtZero,level]
      have other : m'.ctors.length ≠ 1 := counts ▸ one
      have empty : m.ctors.isEmpty = m'.ctors.isEmpty := by
        cases a : m.ctors <;> cases b : m'.ctors <;> simp_all
      rw [x.eliminates.large,y.eliminates.large,positiveEq,empty,
        beq_eq_false_iff_ne.mpr one,beq_eq_false_iff_ne.mpr other]
      rfl
  exact x.nullaryDeterminism y n n' counts fields wrappers u p idx large seq seq'
    formerName ctorIdentity formerType rc rc' rr rr'

end VLean.Core.Families
