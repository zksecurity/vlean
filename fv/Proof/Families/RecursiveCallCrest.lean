import Proof.Families.RecursiveCallData
import Proof.Families.RecursiveCandidateReading

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Read a field from a fitting dependent telescope without requiring
any equality between the values of earlier recursive fields. -/
theorem teleOfDomField (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ n level prior fs, FitsS (teleOfDom Dom hs level n prior) fs → ∀ i, i < n →
      fs.getD i empty ∈ˢ Dom (level+i) (prior ++ fs.take i) hs := by
  intro n
  induction n with
  | zero => intro level prior fs fit i bound; omega
  | succ n ih =>
    intro level prior fs fit i bound
    cases fs with
    | nil => exact False.elim (Nat.noConfusion fit.length_eq)
    | cons x fs =>
      cases i with
      | zero => simpa [List.getD,teleOfDom] using fit.1
      | succ i =>
        have read := ih (level+1) (prior ++ [x]) fs fit.2 i (by omega)
        simpa [List.getD_eq_getElem?_getD,List.take_succ_cons,List.append_assoc,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using read

theorem teleOfDomPrefix (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ n level prior fs, FitsS (teleOfDom Dom hs level n prior) fs → ∀ i,
      TelePrefixFits (teleOfDom Dom hs level n prior) (fs.take i) := by
  intro n
  induction n with
  | zero =>
    intro level prior fs fit i
    have empty : fs = [] := List.length_eq_zero_iff.mp fit.length_eq
    subst fs; simp [TelePrefixFits]
  | succ n ih =>
    intro level prior fs fit i
    cases fs with
    | nil => exact False.elim (Nat.noConfusion fit.length_eq)
    | cons x fs =>
      cases i with
      | zero => trivial
      | succ i => exact ⟨fit.1,ih _ _ _ fit.2 i⟩

/-- An actual recursive-field row produces a generated call whose
arguments fit the callee and whose source lies in the candidate fibre. -/
theorem RecursiveCallInfo.lands {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    {ctor level names} (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (annotation : opening.annotation = ann) (minimum : opening.minimumDepth = depth)
    (walkedHit : opening.walkedDomains[info.position]? =
      some (closeArguments info.arguments info.argumentDomains info.terminal))
    (domainHit : opening.fieldDomains[info.position]? = some info.domain)
    (valid : info.position < ctor.numFields)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (M : ConLeche.Name → List Nat → V) (normal : ConLeche.Expr) (result : ConLeche.Level)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat)
    (ps fs : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (reading : RecursiveCandidateReading opening M normal result isorts φ ps X)
    (sized : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (j : Nat) (atCtor : member.ctors[j]? = some ctor)
    (fits : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      FitsS (d.fields φ 0 j ps (d.toLfp.holes φ ps X)) fs) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    let q := info.generated opening M φ ps fs
    q.t = 0 ∧
      (∀ values, FitsS q.tele values → FitsS (d.ids 0 φ ps) (q.is values) ∧
        q.x values = appList (fs.getD info.position empty) values) ∧
      fs.getD info.position empty ∈ˢ piTele q.tele
        (fun values => appList ((d.toLfp.holes φ ps X).getD 0 empty) (q.is values)) := by
  intro d q
  have atEntry : blkCtor (singleBlock b member names normal result) 0 j =
      (ctor.toConstant.translate names (familyFormals b.numUniverses),ctor.numFields) := by
    simp [singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,atCtor]
  have arity : d.nF 0 j = ctor.numFields := congrArg Prod.snd atEntry
  let Dom := fun i prior hs => evalF M φ
    (opening.walkedTerm (opening.walkedDomains.getD i (.sort .zero)))
      (blockFrame d.nP d.k ps hs prior)
  have same := reading.fields injective numParams closed count j atCtor
  have normalized : FitsS (teleOfDom Dom (d.toLfp.holes φ ps X) 0 ctor.numFields []) fs := by
    have out := same.fitsS_iff.mp fits
    rwa [arity] at out
  have length : fs.length = ctor.numFields := normalized.length_eq
  have prefixFit := teleOfDomPrefix Dom (d.toLfp.holes φ ps X) ctor.numFields 0 [] fs normalized info.position
  have prefixFits := reading.prefixFit injective numParams closed count (fs.take info.position)
    (by simp [List.length_take,length]; omega) prefixFit
  have prefixLength : (fs.take info.position).length = info.position := by simp [List.length_take,length,Nat.le_of_lt valid]
  rw [prefixLength] at prefixFits
  have indexFits := info.generatedIndexFit opening injective numParams annotation minimum walkedHit domainHit valid
    reading.model reading.agreements φ reading.formed reading.shared M normal result isorts
    reading.away reading.literals ps fs X count reading.parameters sized prefixFits
  refine ⟨rfl,fun values fit => ⟨indexFits values fit,rfl⟩,?_⟩
  have field := teleOfDomField Dom (d.toLfp.holes φ ps X) ctor.numFields 0 [] fs normalized info.position valid
  have selected : opening.walkedDomains.getD info.position (.sort .zero) =
      closeArguments info.arguments info.argumentDomains info.terminal := by
    simp [List.getD_eq_getElem?_getD,walkedHit]
  simp only [Nat.zero_add,List.nil_append] at field
  change fs.getD info.position empty ∈ˢ evalF M φ
    (opening.walkedTerm (opening.walkedDomains.getD info.position (.sort .zero)))
      (blockFrame d.nP d.k ps (d.toLfp.holes φ ps X) (fs.take info.position)) at field
  rw [selected,show d.nP = params.length from numParams.symm,show d.k = 1 from rfl,
    info.generatedDomain opening injective annotation minimum walkedHit valid] at field
  exact field

end VLean.Core.Families
