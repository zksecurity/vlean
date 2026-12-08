import Proof.Families.MutualCallData
import Proof.Families.MutualCandidateRead
import Proof.Families.RecursiveCallCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- An actual recursive-field row of constructor `j` of member `i` produces
a generated call at its target member whose arguments fit that member and
whose source lies in the candidate fibre of the target hole. -/
theorem MutualCallInfo.lands {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth)
    {L i member c cl names} (opening : MutualOpening b L i member c cl Γ names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams) (sameParams : params = L.params)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (walkedHit : cl.walked[info.position]? =
      some (closeArguments info.arguments info.argumentDomains info.terminal))
    (domainHit : cl.domains[info.position]? = some info.domain)
    (valid : info.position < c.numFields)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (M : ConLeche.Name → List Nat → V) (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat)
    (ps fs : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (reading : MutualCandidateReading opening M normalized result isorts φ ps X)
    (sized : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (j : Nat) (atCtor : member.ctors[j]? = some c)
    (fits : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      FitsS (d.fields φ i j ps (d.toLfp.holes φ ps X)) fs) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let q := info.generated opening M φ ps fs
    q.t = info.targetIndex ∧
      (∀ values, FitsS q.tele values → FitsS (d.ids q.t φ ps) (q.is values) ∧
        q.x values = appList (fs.getD info.position empty) values) ∧
      fs.getD info.position empty ∈ˢ piTele q.tele
        (fun values => appList ((d.toLfp.holes φ ps X).getD q.t empty) (q.is values)) := by
  intro d q
  have arity : d.nF i j = c.numFields := opening.candidateFieldCount normalized result j atCtor isorts M
  let Dom := fun k prior hs => eval M φ (blockFrame d.nP d.k ps hs prior) ConLeche.ρ₀
    (opening.walkedTerm (cl.walked.getD k (.sort .zero)))
  have same := reading.fields injective distinct numParams closed count j atCtor
  have normalizedFit : FitsS (teleOfDom Dom (d.toLfp.holes φ ps X) 0 c.numFields []) fs := by
    have out := same.fitsS_iff.mp fits
    rwa [arity] at out
  have length : fs.length = c.numFields := normalizedFit.length_eq
  have prefixFit := teleOfDomPrefix Dom (d.toLfp.holes φ ps X) c.numFields 0 [] fs normalizedFit info.position
  have prefixFits := reading.prefixFit injective numParams closed count (fs.take info.position)
    (by simp [List.length_take,length]; omega) prefixFit
  have prefixLength : (fs.take info.position).length = info.position := by
    simp [List.length_take,length,Nat.le_of_lt valid]
  rw [prefixLength] at prefixFits
  have indexFits := info.generatedIndexFit opening injective distinct numParams sameParams annotation minimum
    walkedHit domainHit valid reading.model reading.agreements φ reading.formed reading.shared
    M normalized result isorts reading.away reading.literals ps fs X count reading.parameters sized prefixFits
  refine ⟨rfl,fun values fit => ⟨indexFits values fit,rfl⟩,?_⟩
  have field := teleOfDomField Dom (d.toLfp.holes φ ps X) c.numFields 0 [] fs normalizedFit info.position valid
  have selected : cl.walked.getD info.position (.sort .zero) =
      closeArguments info.arguments info.argumentDomains info.terminal := by
    simp [List.getD_eq_getElem?_getD,walkedHit]
  simp only [Nat.zero_add,List.nil_append] at field
  change fs.getD info.position empty ∈ˢ evalF M φ
    (opening.walkedTerm (cl.walked.getD info.position (.sort .zero)))
      (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) (fs.take info.position)) at field
  rw [selected,show d.nP = L.params.length from numParams.symm,
    show d.k = b.members.length from mutualBlockData_k M b names normalized result isorts,
    info.generatedDomain opening injective distinct sameParams annotation minimum walkedHit] at field
  exact field

end VLean.Core.Families
