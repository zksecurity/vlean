import Proof.Families.MutualCandidateTelescope
import Proof.Families.RecursiveCandidateTotal

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

private theorem MutualOpening.candidateInputsTotal {b : Block} {L : MutualLayout} {i : Nat} {member : Member}
    {c : Constructor} {cl : MutualConstructorLayout} {G : Context} {n : Names}
    (o : MutualOpening b L i member c cl G n)
    (inj : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (np : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
 :
    let p := mutualBlock b n normalized result
    blkCtor p i j = (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) ∧
      ((blkCtor p i j).1.type.stripPis (p.nP + (blkCtor p i j).2)).isSome = true ∧
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p i j).1.type = some (blkCrest p i j) ∧
      ((blkCrest p i j).stripPis (blkCtor p i j).2).isSome = true ∧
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
  refine ⟨ctorHit,?_,?_,?_,?_⟩
  · rw [ctorHit,nP]
    change ((c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + c.numFields)).isSome = true
    rw [← np,o.stored]; rfl
  · rw [ctorHit,actual,names,lps,nP]; exact canonical
  · rw [ctorHit,actual,raw]; rfl
  · rw [actual,names]; exact clear

/-- Total agreement away from every former name (and on the literal guards)
transfers the canonical field reading of constructor `j` of member `i`, with
no reference-resolution premise on the stored constructor type. -/
theorem MutualOpening.candidateTelescopeTotal {b : Block} {L : MutualLayout} {i : Nat} {member : Member}
    {c : Constructor} {cl : MutualConstructorLayout} {G : Context} {n : Names}
    (o : MutualOpening b L i member c cl G n)
    (inj : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (np : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    (isorts : List (List ConLeche.Level)) {M M' : ConLeche.Name → List Nat → V}
    (agree : ∀ c, (blockFormerNames b n).contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) (len : ps.length = b.numParams)
    (read : ∀ k (hk : k < b.members.length),
      appList (M' (n.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
        (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp.holeVal φ ps X k)
    (closed : (c.toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false) :
    let d := BlockData.ofRun M (mutualBlock b n normalized result) isorts
    d.fields φ i j ps (d.toLfp.holes φ ps X) =
      evalTele M' φ ConLeche.σ₀ (d.nF i j) (pushList ps ConLeche.ρ₀)
        (piBody b.numParams (c.toConstant.translate n (familyFormals b.numUniverses)).type) := by
  let p := mutualBlock b n normalized result
  obtain ⟨ctorHit,raw,canonical,crest,clear⟩ :=
    o.candidateInputsTotal inj distinct np normalized result j atCtor
  have names : p.memberNames = blockFormerNames b n := mutualBlock_memberNames b n normalized result
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have lps : p.lps = familyFormals b.numUniverses := mutualBlock_lps b n normalized result (by omega)
  have typeHit : (blkCtor p i j).1.type = (c.toConstant.translate n (familyFormals b.numUniverses)).type :=
    congrArg (fun entry => entry.1.type) ctorHit
  change (BlockData.ofRun M p isorts).fields φ i j ps
    ((BlockData.ofRun M p isorts).toLfp.holes φ ps X) = _
  conv => rhs; rw [← typeHit]
  exact candidateCanonicalTelescopeTotal (p := p) (c := i) (j := j) isorts (names ▸ agree) literals len
    (fun k hk => by
      rw [mutualBlock_k] at hk
      have name : p.memberNames.getD k .anonymous = n.constant b.members[k].former.index := by
        rw [names]; simp [blockFormerNames,List.getD_eq_getElem?_getD,hk]
      rw [name,lps]
      exact read k hk)
    (by rw [typeHit]; exact closed) raw canonical crest clear

end VLean.Core.Families
