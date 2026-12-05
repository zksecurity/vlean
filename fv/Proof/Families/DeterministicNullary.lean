import Proof.Families.DeterministicFrame
import Proof.Families.IndexedErasure

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem closeNil {A B : Expr} (h : ClosePi Abs A [] B) : B = A := by
  generalize eq : ([] : List Expr) = xs at h
  cases h with
  | close_pi_nil => rfl
  | close_pi_snoc => simp at eq

/-- For a fieldless constructor, the complete raw opening uses only the
former's shared parameters. Its minor and equation need no new binders. -/
theorem IndexedFrame.nullaryRule {roles ann Γ b m} (a : IndexedFrame roles ann Γ b m)
    (j : Fin m.ctors.length) (zero : m.ctors[j].numFields = 0) :
    ∃ (minor : Expr) (d : Nat) (A : Expr) (shifted : Expr) (pds indices : List Expr),
      a.minors[j.val]? = some minor ∧
      minor = .fvar d A ∧
      A = .app (apps a.motive indices) (apps (.const m.ctors[j].index (universes b.numUniverses b.large.toNat)) a.params) ∧
      LInst m.ctors[j].type (universes b.numUniverses b.large.toNat) shifted ∧
      Opens ann (withTypes Γ b roles b.formers) true a.params.length shifted a.params pds
        (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (a.params ++ indices)) ∧
      CloseLam Abs minor a.prefixVars m.ctors[j].rhs := by
  obtain ⟨minor,flag,hit,_,cert⟩ := a.constructors j
  obtain ⟨shifted,fields,pds,domains,indices,d,A,_,opening,_,mn,_⟩ := cert.shape
  have empty := List.length_eq_zero_iff.mp (opening.fieldCount.trans zero)
  have size := opening.telescope.domainCount
  rw [empty,List.append_nil,List.length_append,opening.paramCount] at size
  have dom : domains = [] := List.length_eq_zero_iff.mp (by omega)
  have mt := mn.typeShape
  rw [empty,List.append_nil] at mt
  have body : A = .app (apps a.motive indices) (apps (.const m.ctors[j].index (universes b.numUniverses b.large.toNat)) a.params) := closeNil mt
  refine ⟨minor,d,A,shifted,pds,indices,hit,mn.localExpr,body,opening.shift,?_,?_⟩
  · simpa only [empty,dom,List.append_nil] using opening.telescope
  · simpa only [empty,List.append_nil,apps,List.foldl_nil,IndexedFrame.prefixVars,IndexedFrame.motive] using mn.equationBody

private theorem slotZero {xs : List Expr} {x : Expr} {r : Nat → Nat} {n : Nat}
    (slots : xs.map (r ∘ localDepth) = List.range' n xs.length) (first : xs[0]? = some x) :
    r (localDepth x) = n := by
  have eq := congrArg (fun l : List Nat => l[0]?) slots
  have lt := (List.getElem?_eq_some_iff.mp first).1
  cases xs with
  | nil => contradiction
  | cons y ys =>
    obtain rfl := Option.some.inj first
    exact Option.some.inj eq

/-- A singleton fieldless declaration, including Eq, has a unique named
recursor and unique named reduction equation at syntactic former types.
Different allocated constants and choices of binder depths are allowed. -/
theorem IndexedFrame.singletonNullaryDeterminism {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : IndexedFrame roles ann Γ b m) (b₁ : IndexedFrame roles' ann' Γ' b' m')
    (aa : IndexedMember roles ann Γ b m) (bb : IndexedMember roles' ann' Γ' b' m')
    (n n' : Names) {c c' : Constructor}
    (ctors : m.ctors = [c]) (ctors' : m'.ctors = [c']) (fields : c.numFields = 0) (fields' : c'.numFields = 0)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    (u : b.numUniverses = b'.numUniverses) (p : b.numParams = b'.numParams)
    (idx : m.numIndices = m'.numIndices)
    (seq : ∃ k l, PiTail m.former.type k (.sort l))
    (seq' : ∃ k l, PiTail m'.former.type k (.sort l))
    (formerName : n.constant m.former.index = n'.constant m'.former.index)
    (ctorName : n.constant c.index = n'.constant c'.index)
    (formerType : (m.former.translate n (familyFormals b.numUniverses)).type =
      (m'.former.translate n' (familyFormals b'.numUniverses)).type)
    (ctorType : (c.translate n (familyFormals b.numUniverses)).type =
      (c'.translate n' (familyFormals b'.numUniverses)).type)
    (rc : m.recursor.type.fvb = 0) (rc' : m'.recursor.type.fvb = 0)
    (rr : c.rhs.fvb = 0) (rr' : c'.rhs.fvb = 0) :
    (m.recursor.translate n b.recFormals).type = (m'.recursor.translate n' b'.recFormals).type ∧
      blockRule b n c = blockRule b' n' c' := by
  let ns := declarationNames n b.recFormals
  let ns' := declarationNames n' b'.recFormals
  have large := (aa.singletonNullaryLarge ctors fields).trans (bb.singletonNullaryLarge ctors' fields').symm
  obtain ⟨r,ir,ap,ai,ad,am,amins⟩ := a.positioned n
  obtain ⟨r',ir',bp,bi,bd,bm,bmins⟩ := b₁.positioned n'
  have len : a.prefixVars.length = b₁.prefixVars.length := by
    simp [IndexedFrame.prefixVars,a.former.paramCount,b₁.former.paramCount,a.minorCount,b₁.minorCount,ctors,ctors',p]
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
  let j : Fin m.ctors.length := ⟨0,by simp [ctors]⟩
  let j' : Fin m'.ctors.length := ⟨0,by simp [ctors']⟩
  have sameC : m.ctors[j] = c := by simp [j,ctors]
  have sameC' : m'.ctors[j'] = c' := by simp [j',ctors']
  obtain ⟨minor,d,A,shifted,pds,is,hit,mvar,mtype,shift,oa,rhs⟩ := a.nullaryRule j (sameC.symm ▸ fields)
  obtain ⟨minor',d',A',shifted',pds',is',hit',mvar',mtype',shift',ob,rhs'⟩ :=
    b₁.nullaryRule j' (sameC'.symm ▸ fields')
  rw [sameC] at mtype shift rhs
  rw [sameC'] at mtype' shift' rhs'
  have dp : r d = b.numParams+1 := by rw [mvar] at hit; exact slotZero (by rwa [a.minorCount]) hit
  have dp' : r' d' = b'.numParams+1 := by rw [mvar'] at hit'; exact slotZero (by rwa [b₁.minorCount]) hit'
  have sh : term ns r shifted = term ns' r' shifted' :=
    (translatedShift b n r shift).trans (ctorType.trans (translatedShift b' n' r' shift').symm)
  have np : a.params.length = b₁.params.length := a.former.paramCount.trans (p.trans b₁.former.paramCount.symm)
  obtain ⟨_,_,endTy⟩ := Opens.translateUnique (n := ns) (n' := ns') wrappers oa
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
  have atA : a.minors = [minor] := by
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (a.minorCount.trans (by simp [ctors]))
    rw [hv] at hit
    exact hv.trans (congrArg (fun x => [x]) (Option.some.inj hit))
  have atB : b₁.minors = [minor'] := by
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (b₁.minorCount.trans (by simp [ctors']))
    rw [hv] at hit'
    exact hv.trans (congrArg (fun x => [x]) (Option.some.inj hit'))
  have minors : a.minors.map (term ns r) = b₁.minors.map (term ns' r') := by
    simp only [atA,atB,List.map_cons,List.map_nil,minorEq]
  refine ⟨a.alignRecursor b₁ n n' r r' ir ir' rc rc' pars ind minors mot majorVar,?_⟩
  have pre : a.prefixVars.map (term ns r) = b₁.prefixVars.map (term ns' r') := by
    simp only [IndexedFrame.prefixVars,List.map_append,List.map_cons,pars,mot,minors]
  have body := closeLamUnique ir ir' rhs rhs' minorEq pre rr rr'
  change ConLeche.RecRule.mk (n.constant c.index) c.numFields .plain (term ns id c.rhs) =
    ConLeche.RecRule.mk (n'.constant c'.index) c'.numFields .plain (term ns' id c'.rhs)
  rw [ctorName,fields,fields',body]

private def namedPiCount : ConLeche.Expr → Nat
  | .forallE _ B => namedPiCount B + 1
  | _ => 0

private theorem namedPiCount_of {e z : Expr} {k : Nat} (h : PiTail e k z)
    (last : z.isPi = false) (n : Names) : namedPiCount (term n id e) = k := by
  induction h with
  | pi_tail_nil t =>
    cases t <;> try rfl
    contradiction
  | pi_tail_step _ _ _ _ _ ih => exact congrArg (· + 1) (ih last)

private theorem ctorSpine (e : Expr) : ∃ k z, PiTail e k z ∧ z.isPi = false := by
  induction e <;> try exact ⟨0,_,.pi_tail_nil _,rfl⟩
  case pi A B _ ih =>
    obtain ⟨k,z,h,last⟩ := ih
    exact ⟨k+1,z,.pi_tail_step _ _ _ _ h,last⟩

theorem IndexedMember.singletonNullaryDeterminism {roles ann Γ b m roles' ann' Γ' b' m'}
    (aa : IndexedMember roles ann Γ b m) (bb : IndexedMember roles' ann' Γ' b' m')
    (n n' : Names) {c c' : Constructor}
    (ctors : m.ctors = [c]) (ctors' : m'.ctors = [c']) (fields' : c'.numFields = 0)
    (wrappers : ∀ i j, n.constant i = n'.constant j → ann i = ann' j)
    (u : b.numUniverses = b'.numUniverses) (p : b.numParams = b'.numParams)
    (seq : ∃ k l, PiTail m.former.type k (.sort l))
    (seq' : ∃ k l, PiTail m'.former.type k (.sort l))
    (formerName : n.constant m.former.index = n'.constant m'.former.index)
    (ctorName : n.constant c.index = n'.constant c'.index)
    (formerType : (m.former.translate n (familyFormals b.numUniverses)).type =
      (m'.former.translate n' (familyFormals b'.numUniverses)).type)
    (ctorType : (c.translate n (familyFormals b.numUniverses)).type =
      (c'.translate n' (familyFormals b'.numUniverses)).type)
    (rc : m.recursor.type.fvb = 0) (rc' : m'.recursor.type.fvb = 0)
    (rr : c.rhs.fvb = 0) (rr' : c'.rhs.fvb = 0) :
    (m.recursor.translate n b.recFormals).type = (m'.recursor.translate n' b'.recFormals).type ∧
      blockRule b n c = blockRule b' n' c' := by
  obtain ⟨a⟩ := aa.frame
  obtain ⟨b₁⟩ := bb.frame
  have idx : m.numIndices = m'.numIndices := by
    obtain ⟨k,l,tail⟩ := seq
    obtain ⟨k',l',tail'⟩ := seq'
    have h := (namedPiCount_of tail rfl (declarationNames n (familyFormals b.numUniverses))).symm.trans
      ((congrArg namedPiCount formerType).trans
        (namedPiCount_of tail' rfl (declarationNames n' (familyFormals b'.numUniverses))))
    have x := aa.binderCount tail
    have y := bb.binderCount tail'
    omega
  have fields : c.numFields = 0 := by
    let j : Fin m.ctors.length := ⟨0,by simp [ctors]⟩
    let j' : Fin m'.ctors.length := ⟨0,by simp [ctors']⟩
    obtain ⟨minor,flag,_,_,cert⟩ := a.constructors j
    obtain ⟨minor',flag',_,_,cert'⟩ := b₁.constructors j'
    have cEq : m.ctors[j] = c := by simp [j,ctors]
    have cEq' : m'.ctors[j'] = c' := by simp [j',ctors']
    rw [cEq] at cert
    rw [cEq'] at cert'
    obtain ⟨k,z,tail,last⟩ := ctorSpine c.type
    obtain ⟨k',z',tail',last'⟩ := ctorSpine c'.type
    have h := (namedPiCount_of tail last (declarationNames n (familyFormals b.numUniverses))).symm.trans
      ((congrArg namedPiCount ctorType).trans
        (namedPiCount_of tail' last' (declarationNames n' (familyFormals b'.numUniverses))))
    have x := cert.fieldCount tail last
    have y := cert'.fieldCount tail' last'
    have xa := a.former.paramCount
    have xb := b₁.former.paramCount
    omega
  exact a.singletonNullaryDeterminism b₁ aa bb n n' ctors ctors' fields fields' wrappers u p idx seq seq'
    formerName ctorName formerType ctorType rc rc' rr rr'

end VLean.Core.Families
