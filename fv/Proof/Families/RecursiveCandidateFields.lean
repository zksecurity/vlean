import Proof.Families.CandidateCrest
import Proof.Families.RecursiveCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The bound read from the checked constructor is a bound for the
operator's canonical field telescope at the same candidate. -/
theorem candidateCanonicalFields {p : ConLeche.BlockShape} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} (agree : AgreeOff E p.memberNames M M')
    {c j : Nat} {φ : ConLeche.Name → Nat} {ps : List V} {X : Nat → V}
    (len : ps.length = p.nP)
    (read : ∀ i, i < p.k → appList (M' (p.memberNames.getD i .anonymous) (p.lps.map φ)) ps =
      (BlockData.ofRun M p isorts).toLfp.holeVal φ ps X i)
    (closed : (blkCtor p c j).1.type.hasFvar = false)
    (raw : ((blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)).isSome = true)
    (canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP
      (blkCtor p c j).1.type = some (blkCrest p c j))
    (crest : ((blkCrest p c j).stripPis (blkCtor p c j).2).isSome = true)
    (refs : (blkCrest p c j).constsResolve E = true)
    (clear : (blkCrest p c j).nestOcc p.memberNames 0 0 = false)
    (small : TeleIn ((BlockData.ofRun M p isorts).w φ)
      (evalTele M' φ ConLeche.σ₀ (blkCtor p c j).2 (pushList ps ConLeche.ρ₀)
        (piBody p.nP (blkCtor p c j).1.type))) :
    TeleIn ((BlockData.ofRun M p isorts).w φ)
      ((BlockData.ofRun M p isorts).fields φ c j ps ((BlockData.ofRun M p isorts).toLfp.holes φ ps X)) := by
  let d := BlockData.ofRun M p isorts
  have names : d.names.length = d.k := by simp [d,BlockData.ofRun,BlockData.ofStored,
    ConLeche.BlockShape.memberNames,ConLeche.BlockShape.k]
  have equal := candidateFieldTelescope (d := d) names φ ps X len read closed raw canonical crest
  change evalTele M' φ ConLeche.σ₀ (blkCtor p c j).2 (pushList ps ConLeche.ρ₀)
    (piBody p.nP (blkCtor p c j).1.type) =
    evalTele M' φ (crestVal ps (d.toLfp.holes φ ps X)) (blkCtor p c j).2 ConLeche.ρ₀ (blkCrest p c j) at equal
  rw [equal] at small
  have transfer := evalTele_congr_off (φ := φ)
    (σ := crestVal ps (d.toLfp.holes φ ps X)) agree (blkCtor p c j).2 ConLeche.ρ₀ refs clear
  rw [← transfer] at small
  exact small

/-- The constructor opening produced from the recursive rule supplies the
canonical field equation used by the fixed-point operator. -/
theorem RecursiveOpening.candidateFields {b : Block} {member : Member} {c : Constructor} {G : Context}
    {params : List Expr} {w : Level} {n : Names} (o : RecursiveOpening b member c G params w n)
    (inj : Function.Injective n.constant) (np : params.length = b.numParams)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (agree : AgreeOff E [n.constant member.former.index] M M')
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) (len : ps.length = b.numParams)
    (read : appList (M' (n.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
      (BlockData.ofRun M (singleBlock b member n normal result) isorts).toLfp.holeVal φ ps X 0)
    (closed : (c.toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false)
    (refs : (c.toConstant.translate n (familyFormals b.numUniverses)).type.constsResolve E = true)
    (small : TeleIn (result.eval φ) (evalTele M' φ ConLeche.σ₀ c.numFields
      (pushList ps ConLeche.ρ₀) (piBody b.numParams (c.toConstant.translate n (familyFormals b.numUniverses)).type))) :
    let d := BlockData.ofRun M (singleBlock b member n normal result) isorts
    TeleIn (d.w φ) (d.fields φ 0 j ps (d.toLfp.holes φ ps X)) := by
  let p := singleBlock b member n normal result
  have ctorHit : blkCtor p 0 j = (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) := by
    simp [p,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,atCtor]
  obtain ⟨crest,ds,canonical,raw,clear⟩ := o.canonical inj np
  have actual : blkCrest p 0 j = crest := by
    unfold blkCrest
    rw [ctorHit]
    change (ConLeche.nestCanonCrest [n.constant member.former.index]
      ((familyFormals b.numUniverses).map ConLeche.Level.param) b.numParams
      (c.toConstant.translate n (familyFormals b.numUniverses)).type).getD default = crest
    rw [canonical]; rfl
  change TeleIn ((BlockData.ofRun M p isorts).w φ)
    ((BlockData.ofRun M p isorts).fields φ 0 j ps ((BlockData.ofRun M p isorts).toLfp.holes φ ps X))
  apply candidateCanonicalFields (p := p) (c := 0) (j := j) isorts agree len
  · intro i hi
    have zero : i = 0 := by change i < 1 at hi; omega
    subst i
    exact read
  · simpa only [ctorHit] using closed
  · rw [ctorHit]
    change ((c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + c.numFields)).isSome = true
    rw [← np,o.stored]; rfl
  · rw [ctorHit,actual]; exact canonical
  · rw [ctorHit,actual,raw]; rfl
  · rw [actual]
    exact nestCanonCrest_constsResolve refs canonical
  · rw [actual]; exact clear
  · rw [ctorHit]; exact small

end VLean.Core.Families
