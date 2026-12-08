import Proof.Families.DirectShapeProof

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness

private theorem prefixUnique (n n' : Names) {t e z t' e' z' : Expr} {k : Nat}
    (a : LamPrefix t e k z) (b : LamPrefix t' e' k z')
    (types : term n id t = term n' id t') (body : term n id z = term n' id z') :
    term n id e = term n' id e' := by
  induction a generalizing t' e' with
  | lam_prefix_nil => cases b; exact body
  | lam_prefix_step A B e z k a ih =>
    cases b with
    | lam_prefix_step A' B' e' z' k' next =>
      obtain ⟨domain,rest⟩ := ConLeche.Expr.forallE.inj types
      change ConLeche.Expr.lam (term n id A) (term n id e) =
        ConLeche.Expr.lam (term n' id A') (term n' id e')
      rw [domain,ih next rest body]

private theorem foldTranslated (n n' : Names) {ds ds' : List Expr} {e e' : Expr}
    (domains : ds.map (term n id) = ds'.map (term n' id)) (result : term n id e = term n' id e') :
    term n id (ds.foldr Expr.pi e) = term n' id (ds'.foldr Expr.pi e') := by
  induction ds generalizing ds' with
  | nil =>
    cases ds' with
    | nil => exact result
    | cons => contradiction
  | cons a ds ih =>
    cases ds' with
    | nil => contradiction
    | cons b ds' =>
      obtain ⟨h,hs⟩ := List.cons.inj domains
      change ConLeche.Expr.forallE (term n id a) (term n id (ds.foldr Expr.pi e)) =
        ConLeche.Expr.forallE (term n' id b) (term n' id (ds'.foldr Expr.pi e'))
      rw [h,ih hs]

/-- A direct enumeration's minor types and equations are determined by the
ordered constructor identity, independent of the equation-check witnesses. -/
theorem DirectMember.nullaryDeterminism {roles ann Γ b m roles' ann' Γ' b' m'}
    (a : DirectMember roles ann Γ b m) (a' : DirectMember roles' ann' Γ' b' m')
    (n n' : Names) (counts : m.ctors.length = m'.ctors.length)
    (nullary : ∀ c ∈ m'.ctors, c.numFields = 0)
    (u : b.numUniverses = b'.numUniverses)
    (formerName : n.constant m.former.index = n'.constant m'.former.index)
    (formerType : (m.former.translate n (familyFormals b.numUniverses)).type =
      (m'.former.translate n' (familyFormals b'.numUniverses)).type)
    (ctorIdentity : ∀ j (jA : j < m.ctors.length) (jB : j < m'.ctors.length),
      n.constant m.ctors[j].index = n'.constant m'.ctors[j].index ∧
        (m.ctors[j].translate n (familyFormals b.numUniverses)).type =
        (m'.ctors[j].translate n' (familyFormals b'.numUniverses)).type) :
    (m.recursor.translate n b.recFormals).type = (m'.recursor.translate n' b'.recFormals).type ∧
      m.ctors.map (blockRule b n) = m'.ctors.map (blockRule b' n') := by
  obtain ⟨l,minors,sort,flag,⟨size,rt,_⟩,rows⟩ := a.shape
  obtain ⟨l',minors',sort',flag',⟨size',rt',_⟩,rows'⟩ := a'.shape
  let ns := declarationNames n b.recFormals
  let ns' := declarationNames n' b'.recFormals
  have large : b.large = b'.large := by
    change term (declarationNames n (familyFormals b.numUniverses)) id m.former.type =
      term (declarationNames n' (familyFormals b'.numUniverses)) id m'.former.type at formerType
    rw [sort,sort'] at formerType
    have same := congrArg (ConLeche.Level.eval (fun _ => 0)) (ConLeche.Expr.sort.inj formerType)
    rcases flag with ⟨pos,yes,_⟩ | ⟨zero,large,_⟩ <;> rcases flag' with ⟨pos',yes',_⟩ | ⟨zero',large',_⟩
    · exact yes.trans yes'.symm
    · have h := positiveEval (declarationNames n (familyFormals b.numUniverses)) (fun _ => 0) pos
      have z := zeroEval (declarationNames n' (familyFormals b'.numUniverses)) (fun _ => 0) zero'
      omega
    · have z := zeroEval (declarationNames n (familyFormals b.numUniverses)) (fun _ => 0) zero
      have h := positiveEval (declarationNames n' (familyFormals b'.numUniverses)) (fun _ => 0) pos'
      omega
    · rw [large,large',counts]
  have args (j : Nat) (hj : j < m.ctors.length) (hj' : j < m'.ctors.length) :
      ∃ (ty ty' : Expr),
        minors[j]? = some ty ∧ minors'[j]? = some ty' ∧ term ns id ty = term ns' id ty' ∧
        m.ctors[j].numFields = 0 ∧
        LamPrefix m.recursor.type m.ctors[j].rhs (m.ctors.length+1) (directMinorBody m.ctors.length j none) ∧
        LamPrefix m'.recursor.type m'.ctors[j].rhs (m'.ctors.length+1) (directMinorBody m'.ctors.length j none) := by
    have jm : j < minors.length := by rw [size]; exact hj
    have jm' : j < minors'.length := by rw [size']; exact hj'
    let c := m.ctors[j]
    let c' := m'.ctors[j]
    let ty := minors[j]
    let ty' := minors'[j]
    obtain ⟨f,s,h,body⟩ := (rows j c ty (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem jm)).shape
    obtain ⟨f',s',h',body'⟩ := (rows' j c' ty' (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem jm')).shape
    obtain ⟨name,identity⟩ := ctorIdentity j hj hj'
    have nof' := nullary c' (List.getElem_mem hj')
    cases s' with
    | field _ _ count _ _ _ _ _ _ _ =>
      change c'.numFields = 1 at count
      omega
    | nullary _ tyRaw' =>
      cases s with
      | field domain shifted count tyRaw _ _ _ _ _ _ =>
        change term _ id c.type = term _ id c'.type at identity
        rw [tyRaw,tyRaw'] at identity
        contradiction
      | nullary count _ =>
        refine ⟨ty,ty',List.getElem?_eq_getElem jm,List.getElem?_eq_getElem jm',?_,count,body,body'⟩
        rw [h,h']
        change ConLeche.Expr.app (.bvar j)
          (.const (n.constant c.index) ((universes b.numUniverses b.large.toNat).map (level ns))) =
          .app (.bvar j) (.const (n'.constant c'.index) ((universes b'.numUniverses b'.large.toNat).map (level ns')))
        rw [show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n,
          show (universes b'.numUniverses b'.large.toNat).map (level ns') = _ from selectedFormals b' n',u,name]
  have domains : minors.map (term ns id) = minors'.map (term ns' id) := by
    apply List.ext_getElem (by simp [size,size',counts])
    intro j ha hb
    have hj : j < m.ctors.length := by simpa [size] using ha
    have hj' : j < m'.ctors.length := by simpa [size'] using hb
    obtain ⟨ty,ty',atL,atR,same,_⟩ := args j hj hj'
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp atL
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp atR
    simpa only [List.getElem_map] using same
  have major : term ns id (directMajor b m) = term ns' id (directMajor b' m') := by
    change ConLeche.Expr.const (n.constant m.former.index)
      ((universes b.numUniverses b.large.toNat).map (level ns)) = .const (n'.constant m'.former.index)
      ((universes b'.numUniverses b'.large.toNat).map (level ns'))
    rw [show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n,
      show (universes b'.numUniverses b'.large.toNat).map (level ns') = _ from selectedFormals b' n',u,formerName]
  have result : term ns id (directResult b m) = term ns' id (directResult b' m') := by
    simp only [directResult,term,counts,major]
  have motive : term ns id (directMotive b m) = term ns' id (directMotive b' m') := by
    have fs : b.recFormals = b'.recFormals := by simp [Block.recFormals,u,large]
    change ConLeche.Expr.forallE (term ns id (directMajor b m))
      (.sort (level ns (if b.large then .param 0 else .zero))) =
      .forallE (term ns' id (directMajor b' m'))
        (.sort (level ns' (if b'.large then .param 0 else .zero)))
    rw [major,large]
    cases flag : b'.large <;> simp [flag,level,ns,ns',declarationNames,fs]
  have sameType : term ns id m.recursor.type = term ns' id m'.recursor.type := by
    rw [rt,rt']
    change ConLeche.Expr.forallE (term ns id (directMotive b m)) _ =
      .forallE (term ns' id (directMotive b' m')) _
    rw [motive,foldTranslated ns ns' domains result]
  refine ⟨sameType,?_⟩
  apply List.ext_getElem (by simp [counts])
  intro j hu hu'
  have hj : j < m.ctors.length := by simpa using hu
  have hj' : j < m'.ctors.length := by simpa using hu'
  obtain ⟨_,_,_,_,_,nf,read,read'⟩ := args j hj hj'
  have n'F := nullary _ (List.getElem_mem hj')
  have c := (ctorIdentity j hj hj').1
  have pre : LamPrefix m'.recursor.type m'.ctors[j].rhs (m.ctors.length+1) (directMinorBody m'.ctors.length j none) := by
    rwa [counts]
  have body : term ns id m.ctors[j].rhs = term ns' id m'.ctors[j].rhs :=
    prefixUnique ns ns' read pre sameType (by simp [directMinorBody,counts,term])
  simp only [List.getElem_map,blockRule,c,nf,n'F]
  change ConLeche.RecRule.mk _ 0 .plain (term ns id m.ctors[j].rhs) =
    ConLeche.RecRule.mk _ 0 .plain (term ns' id m'.ctors[j].rhs)
  rw [body]

end VLean.Core.Families
