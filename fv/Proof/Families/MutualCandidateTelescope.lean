import Proof.Families.MutualCrest
import Proof.Families.MutualFormerBounds
import Proof.Families.RecursiveCandidateTelescope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem mapZipIdxFst {α β : Type _} (f : α × Nat → β) (g : α → β) (h : ∀ x, f x = g x.1)
    (l : List α) (k : Nat) : (l.zipIdx k).map f = l.map g := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons,h,ih]

theorem mutualBlock_memberNames (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) :
    (mutualBlock b n normalized result).memberNames = blockFormerNames b n := by
  simp only [mutualBlock,ConLeche.BlockShape.memberNames,blockFormerNames,List.map_map]
  exact mapZipIdxFst _ (fun m : Member => n.constant m.former.index) (fun _ => rfl) _ _

theorem mutualBlock_k (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) :
    (mutualBlock b n normalized result).k = b.members.length := by
  simp [mutualBlock,ConLeche.BlockShape.k]

variable {V : Type _} [ConLeche.SetTheory V]

private theorem MutualOpening.candidateInputs {b : Block} {L : MutualLayout} {i : Nat} {member : Member}
    {c : Constructor} {cl : MutualConstructorLayout} {G : Context} {n : Names}
    (o : MutualOpening b L i member c cl G n)
    (inj : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (np : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    {E : ConLeche.Env}
    (refs : (c.toConstant.translate n (familyFormals b.numUniverses)).type.constsResolve E = true) :
    let p := mutualBlock b n normalized result
    blkCtor p i j = (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) ∧
      ((blkCtor p i j).1.type.stripPis (p.nP + (blkCtor p i j).2)).isSome = true ∧
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p i j).1.type = some (blkCrest p i j) ∧
      ((blkCrest p i j).stripPis (blkCtor p i j).2).isSome = true ∧
      (blkCrest p i j).constsResolve E = true ∧
      (blkCrest p i j).nestOcc p.memberNames 0 0 = false := by
  intro p
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have mem : b.members[i] = member := (List.getElem?_eq_some_iff.mp o.memberAt).2
  have jlt : j < b.members[i].ctors.length := by
    rw [mem]; exact (List.getElem?_eq_some_iff.mp atCtor).1
  have cAt : b.members[i].ctors[j] = c := by
    have := (List.getElem?_eq_some_iff.mp atCtor).2
    simp only [mem]; exact this
  have ctorHit : blkCtor p i j = (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) := by
    have := mutualBlock_ctorAt b n normalized result ⟨i,lt⟩ ⟨j,jlt⟩
    simp only [Fin.getElem_fin] at this
    rw [cAt] at this
    exact this
  have names : p.memberNames = blockFormerNames b n := mutualBlock_memberNames b n normalized result
  have lps : p.lps = familyFormals b.numUniverses := mutualBlock_lps b n normalized result (by omega)
  have nP : p.nP = b.numParams := rfl
  obtain ⟨crest,ds,canonical,raw,clear⟩ := o.canonical inj distinct np
  have actual : blkCrest p i j = crest := by
    unfold blkCrest
    rw [ctorHit,names,lps,nP]
    change (ConLeche.nestCanonCrest (blockFormerNames b n)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) b.numParams
      (c.toConstant.translate n (familyFormals b.numUniverses)).type).getD default = crest
    rw [canonical]; rfl
  refine ⟨ctorHit,?_,?_,?_,?_,?_⟩
  · rw [ctorHit,nP]
    change ((c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + c.numFields)).isSome = true
    rw [← np,o.stored]; rfl
  · rw [ctorHit,actual,names,lps,nP]; exact canonical
  · rw [ctorHit,actual,raw]; rfl
  · rw [actual]
    exact nestCanonCrest_constsResolve refs canonical
  · rw [actual,names]; exact clear

/-- At each candidate of the mutual block, the canonical field telescope of
constructor `j` of member `i` equals the raw field telescope of the checked
constructor, read in any model that agrees off the block's former names. -/
theorem MutualOpening.candidateTelescope {b : Block} {L : MutualLayout} {i : Nat} {member : Member}
    {c : Constructor} {cl : MutualConstructorLayout} {G : Context} {n : Names}
    (o : MutualOpening b L i member c cl G n)
    (inj : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (np : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (agree : AgreeOff E (blockFormerNames b n) M M')
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) (len : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (M' (n.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp.holeVal φ ps X k)
    (closed : (c.toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false)
    (refs : (c.toConstant.translate n (familyFormals b.numUniverses)).type.constsResolve E = true) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    d.fields φ i j ps (d.toLfp.holes φ ps X) =
      evalTele M' φ ConLeche.σ₀ (d.nF i j) (pushList ps ConLeche.ρ₀)
        (piBody b.numParams (c.toConstant.translate n (familyFormals b.numUniverses)).type) := by
  let p := mutualBlock b n normalized result
  obtain ⟨ctorHit,raw,canonical,crest,crestRefs,clear⟩ :=
    o.candidateInputs inj distinct np normalized result j atCtor refs
  have names : p.memberNames = blockFormerNames b n := mutualBlock_memberNames b n normalized result
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have lps : p.lps = familyFormals b.numUniverses := mutualBlock_lps b n normalized result (by omega)
  have typeHit : (blkCtor p i j).1.type = (c.toConstant.translate n (familyFormals b.numUniverses)).type :=
    congrArg (fun entry => entry.1.type) ctorHit
  change (BlockData.ofRun M p isorts).fields φ i j ps
    ((BlockData.ofRun M p isorts).toLfp.holes φ ps X) = _
  conv => rhs; rw [← typeHit]
  exact candidateCanonicalTelescope (p := p) (c := i) (j := j) isorts (names ▸ agree) len
    (fun k hk => by
      rw [mutualBlock_k] at hk
      have name : p.memberNames.getD k .anonymous = n.constant b.members[k].former.index := by
        rw [names]; simp [blockFormerNames,List.getD_eq_getElem?_getD,hk]
      rw [name,lps]
      exact read k hk)
    (by rw [typeHit]; exact closed) raw canonical crest crestRefs clear

theorem MutualOpening.candidateFieldCount {b : Block} {L : MutualLayout} {i : Nat} {member : Member}
    {c : Constructor} {cl : MutualConstructorLayout} {G : Context} {n : Names}
    (o : MutualOpening b L i member c cl G n)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    (isorts : List (List ConLeche.Level)) (M : ConLeche.Name → List Nat → V) :
    (BlockData.ofRun M (mutualBlock b n normalized result) isorts).nF i j = c.numFields := by
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have mem : b.members[i] = member := (List.getElem?_eq_some_iff.mp o.memberAt).2
  have jlt : j < b.members[i].ctors.length := by
    rw [mem]; exact (List.getElem?_eq_some_iff.mp atCtor).1
  have cAt : b.members[i].ctors[j] = c := by
    have := (List.getElem?_eq_some_iff.mp atCtor).2
    simp only [mem]; exact this
  have := mutualBlock_ctorAt b n normalized result ⟨i,lt⟩ ⟨j,jlt⟩
  simp only [Fin.getElem_fin] at this
  rw [cAt] at this
  change (blkCtor (mutualBlock b n normalized result) i j).2 = _
  rw [this]

/-- The field bound checked on the raw constructor transfers to the
operator's canonical field telescope at the same candidate. -/
theorem MutualOpening.candidateFields {b : Block} {L : MutualLayout} {i : Nat} {member : Member}
    {c : Constructor} {cl : MutualConstructorLayout} {G : Context} {n : Names}
    (o : MutualOpening b L i member c cl G n)
    (inj : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (np : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (agree : AgreeOff E (blockFormerNames b n) M M')
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) (len : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (M' (n.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp.holeVal φ ps X k)
    (closed : (c.toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false)
    (refs : (c.toConstant.translate n (familyFormals b.numUniverses)).type.constsResolve E = true)
    (small : TeleIn ((BlockData.ofRun M (mutualBlock b n normalized result) isorts).w φ)
      (evalTele M' φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀)
        (piBody b.numParams (c.toConstant.translate n (familyFormals b.numUniverses)).type))) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    TeleIn (d.w φ) (d.fields φ i j ps (d.toLfp.holes φ ps X)) := by
  let p := mutualBlock b n normalized result
  obtain ⟨ctorHit,raw,canonical,crest,crestRefs,clear⟩ :=
    o.candidateInputs inj distinct np normalized result j atCtor refs
  have names : p.memberNames = blockFormerNames b n := mutualBlock_memberNames b n normalized result
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have lps : p.lps = familyFormals b.numUniverses := mutualBlock_lps b n normalized result (by omega)
  change TeleIn ((BlockData.ofRun M p isorts).w φ)
    ((BlockData.ofRun M p isorts).fields φ i j ps ((BlockData.ofRun M p isorts).toLfp.holes φ ps X))
  apply candidateCanonicalFields (p := p) (c := i) (j := j) isorts (names ▸ agree) len
  · intro k hk
    rw [mutualBlock_k] at hk
    have name : p.memberNames.getD k .anonymous = n.constant b.members[k].former.index := by
      rw [names]; simp [blockFormerNames,List.getD_eq_getElem?_getD,hk]
    rw [name,lps]
    exact read k hk
  · rw [ctorHit]; exact closed
  · exact raw
  · exact canonical
  · exact crest
  · exact crestRefs
  · exact clear
  · rw [ctorHit]; exact small

end VLean.Core.Families
