import Proof.TermAdmission.CertificatePrelude
import Proof.TermAdmission.NatLeReplayShape
import Proof.TermAdmission.HEqReplayShape
import Proof.TermAdmission.FalseReplayShape
import Proof.TermAdmission.StructuralFamilyReplay
import Proof.TermAdmission.ListReplay

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.CertificateIndexed
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open SmallBasis (FamilyReads replayFormer replayShape)
open ReservedNatLeShape (leName leReflName leStepName)

/-! ## Nat.le -/

namespace NatLe
def refNames : Names :=
  ⟨fun i => match i with
    | 0 => natName
    | 1 => natSuccName
    | 2 => leName
    | 3 => leReflName
    | 4 => leStepName
    | _ => leName.str "rec",
    .num .anonymous⟩

def reflCtor : Constructor :=
  ⟨⟨3,leReflName,ReservedNatLeShape.reflTypeAt 0 2⟩,0,ReservedNatLeShape.reflRhsAt 0 1 2 3 4⟩
def stepCtor : Constructor :=
  ⟨⟨4,leStepName,ReservedNatLeShape.stepTypeAt 0 1 2⟩,2,ReservedNatLeShape.stepRhsAt 0 1 2 3 4 5⟩
def refMember : Member :=
  ⟨⟨2,leName,ReservedNatLeShape.formerTypeAt 0⟩,1,[reflCtor,stepCtor],
    ⟨5,leName.str "rec",ReservedNatLeShape.recTypeAt 0 1 2 3 4⟩,false⟩
def refBlock : Block := ⟨0,1,[refMember],true,false⟩

set_option maxRecDepth 100000 in
theorem former : CertificatePrelude.environment.find? (refNames.constant 2) =
    some (replayFormer refBlock refMember refNames) := by decide +kernel

set_option maxRecDepth 100000 in
theorem reflInfo : CertificatePrelude.environment.find? (refNames.constant 3) =
    some (.ctorInfo (reflCtor.translate refNames (familyFormals 0)) 1 0 (refNames.constant 2)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem stepInfo : CertificatePrelude.environment.find? (refNames.constant 4) =
    some (.ctorInfo (stepCtor.translate refNames (familyFormals 0)) 1 2 (refNames.constant 2)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem recursorInfo : CertificatePrelude.environment.find? (refNames.constant 5) =
    some (indexedRecursorInfo refBlock refMember refNames) := by decide +kernel

theorem checked : FamilyReads refBlock refMember refNames CertificatePrelude.environment := by
  refine ⟨former,?_,recursorInfo⟩
  intro j
  obtain ⟨j,h⟩ := j
  match j, h with
  | 0, _ => exact reflInfo
  | 1, _ => exact stepInfo

theorem recReads {E : Env} (keep : Keeps CertificatePrelude.environment E) :
    RecReads E.find? (indexedRecursorInfo refBlock refMember refNames) := by
  unfold indexedRecursorInfo
  apply recReads_of_rules
  intro j r hit
  match j with
  | 0 =>
    have same : blockRule refBlock refNames reflCtor = r := Option.some.inj hit
    subst r
    exact ruleReadsB_of_firstReads (keep _ _ reflInfo) (by decide +kernel)
  | 1 =>
    have same : blockRule refBlock refNames stepCtor = r := Option.some.inj hit
    subst r
    exact ruleReadsB_of_firstReads (keep _ _ stepInfo) (by decide +kernel)
  | k + 2 => contradiction

open ReservedNatLeShape in
/-- The step constructor's own family occurs in a field domain, so no nonrecursive arm admits it. -/
theorem recursive {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block} {m : Member}
    {prior : List Core.Admission.Declaration} {refl step : Constructor} {nat sc : Nat}
    (family : IndexedMember roles ann before b m) (ident : LeIdentity prior b m refl step nat sc)
    (plain : ann m.former.index ≠ some 2) : False := by
  obtain ⟨result,l,ps,is,pds,ids,minors,motiveDepth,majorDepth,shifted,terminal,motiveType,erasure,
    opening,elim,nm,ne,constructors,rec⟩ := family.shape
  have uni : universes b.numUniverses b.large.toNat = [] := by simp [universes,ident.universes]
  have ps1 : ps.length = 1 := opening.paramCount.trans ident.params
  have two : m.ctors.length = 2 := by rw [ident.ctors]; rfl
  obtain ⟨mR,mS,rfl⟩ : ∃ a c, minors = [a,c] := by
    match minors, nm.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  obtain ⟨eR,eS,rfl⟩ : ∃ a c, erasure = [a,c] := by
    match erasure, ne.trans two with
    | [a,c], _ => exact ⟨a,c,rfl⟩
  have cert := constructors 1 step mS eS (by simp [ident.ctors]) rfl rfl
  obtain ⟨_,shC,fieldsC,pdsC,domsC,riC,minorDepth,minorType,sortsC,openC,fsorts,minorC,_⟩ := cert
  have shiftC := openC.shift
  rw [ident.stepType,uni] at shiftC
  have shEqC := linstId shiftC (stepPlain nat sc m.former.index)
  have teleC := openC.telescope
  rw [shEqC,uni,ps1] at teleC
  obtain ⟨d,X,d2,d3,hxs,hds,hz⟩ := opensStepLe teleC plain
    (Core.Families.appsNotPi (by rfl) _)
  have size := openC.paramCount
  have len : pdsC.length = 1 := size.trans ps1
  obtain ⟨x0,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.singleton_append,List.cons.injEq] at hds
  obtain ⟨_,hdoms⟩ := hds
  have indep := openC.independentDomains
  have mem : leApp m.former.index (.fvar d X) (.fvar d2 (.const nat [])) ∈ [x0] ++ domsC := by
    rw [hdoms]; simp
  exact occursApp2 (indep _ mem)

open ReservedNatLeShape in
/-- Any admitted Nat.le block is recursive. -/
theorem isRec {prior : List Core.Admission.Declaration} {Γ Δ : Context} {b : Block} {m : Member}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (member : m ∈ b.members) (name : m.former.name = leName) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (inj : ∀ i j n, canonical prior i = some n → canonical prior j = some n → i = j)
    (plain : Reserved.annotations (canonical prior) m.former.index ≠ some 2) : b.recursive = true := by
  cases step with
  | nonrecursive m' family _ _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity family.single name new matched inj
    exact (recursive family ident plain).elim
  | empty m' family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity family.single name new matched inj
    have h := family.noConstructors
    rw [ident.ctors] at h
    contradiction
  | direct m' family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity family.single name new matched inj
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive m' family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst m'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity family.single name new matched inj
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | recursive m' family _ _ _ _ _ => exact family.recursive

open ReservedNatLeShape in
theorem records {prior : List Core.Admission.Declaration} {b : Block} {m : Member}
    {refl step : Constructor} {nat sc : Nat} {n : Names} (one : b.members = [m])
    (ident : LeIdentity prior b m refl step nat sc) (raw : LeRaw nat sc m refl step b)
    (isRec : b.recursive = true)
    (former : n.constant m.former.index = leName) (cr : n.constant refl.index = leReflName)
    (cs : n.constant step.index = leStepName) (rn : n.constant m.recursor.index = leName.str "rec")
    (nn : n.constant nat = natName) (sn : n.constant sc = natSuccName) :
    replayFormer b m n = replayFormer refBlock refMember refNames ∧
    ConstantInfo.ctorInfo (refl.translate n (familyFormals b.numUniverses)) b.numParams refl.numFields
      (n.constant m.former.index) =
      .ctorInfo (reflCtor.translate refNames (familyFormals 0)) 1 0 (refNames.constant 2) ∧
    ConstantInfo.ctorInfo (step.translate n (familyFormals b.numUniverses)) b.numParams step.numFields
      (n.constant m.former.index) =
      .ctorInfo (stepCtor.translate refNames (familyFormals 0)) 1 2 (refNames.constant 2) ∧
    indexedRecursorInfo b m n = indexedRecursorInfo refBlock refMember refNames := by
  have f : m.former.translate n (familyFormals b.numUniverses) =
      refMember.former.translate refNames (familyFormals 0) := by
    unfold Constant.translate
    rw [former,ident.universes,ident.former]
    simp [refMember,refNames,formerTypeAt,term,level,declarationNames,nn]
  have rc : refl.translate n (familyFormals b.numUniverses) = reflCtor.translate refNames (familyFormals 0) := by
    unfold Constant.translate
    rw [cr,ident.universes,ident.reflType]
    simp [reflCtor,refNames,reflTypeAt,leApp,term,level,declarationNames,nn,former,refMember]
  have sc' : step.translate n (familyFormals b.numUniverses) = stepCtor.translate refNames (familyFormals 0) := by
    unfold Constant.translate
    rw [cs,ident.universes,ident.stepType]
    simp [stepCtor,refNames,stepTypeAt,leApp,term,level,declarationNames,nn,sn,former,refMember]
  have lps : b.recFormals = refBlock.recFormals := by
    simp [Block.recFormals,raw.large,ident.universes,refBlock]
  have recVal : m.recursor.translate n b.recFormals =
      refMember.recursor.translate refNames refBlock.recFormals := by
    unfold Constant.translate
    rw [rn,lps,raw.recType]
    simp [refBlock,refMember,refNames,recTypeAt,motTAt,reflMinorTAt,stepMinorTAt,leApp,term,level,
      declarationNames,former,cr,cs,nn,sn]
  have prefixCount : b.recPrefix = refBlock.recPrefix := by
    simp [Block.recPrefix,Block.constructors,one,ident.ctors,ident.params,refBlock,refMember]
  have ruleR : blockRule b n refl = blockRule refBlock refNames reflCtor := by
    unfold blockRule
    rw [cr,raw.reflFields,lps,raw.reflRhs]
    simp [refBlock,reflCtor,refNames,reflRhsAt,motTAt,reflMinorTAt,stepMinorTAt,leApp,term,level,
      declarationNames,former,cr,cs,nn,sn]
  have ruleS : blockRule b n step = blockRule refBlock refNames stepCtor := by
    unfold blockRule
    rw [cs,raw.stepFields,lps,raw.stepRhs]
    simp [refBlock,stepCtor,refNames,stepRhsAt,motTAt,reflMinorTAt,stepMinorTAt,leApp,term,level,
      declarationNames,former,cr,cs,nn,sn,rn]
  refine ⟨?_,?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,rc,sc',ident.ctors,ident.params,raw.indices,isRec,refBlock,refMember,reflCtor,stepCtor]
  · rw [rc,ident.params,raw.reflFields,former]; rfl
  · rw [sc',ident.params,raw.stepFields,former]; rfl
  · simp [indexedRecursorInfo,prefixCount,recVal,raw.indices,raw.noK,ident.ctors,ruleR,ruleS,refMember]

open ReservedNatLeShape in
/-- The ordinary iota comparands of the recursive certificate. -/
theorem majors {prior : List Core.Admission.Declaration} {Γ Δ : Context} {b : Block} {m : Member} {n : Names}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (name : m.former.name = leName) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (inj : ∀ i j n, canonical prior i = some n → canonical prior j = some n → i = j)
    (isRec : b.recursive = true) : MajorReplay b m n := by
  cases step with
  | nonrecursive _ family => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | empty _ family => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | direct _ family => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | «mutual» _ family => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive m' family =>
    have same : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    obtain ⟨refl,step',nat,sc,ident⟩ := leIdentity one name new matched inj
    have := family.noParams
    rw [ident.params] at this
    exact absurd this (by decide)
  | recursive m' family =>
    have same : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    obtain ⟨frame⟩ := family.frame
    exact frame.comparands one n

end NatLe

end VLean.TermAdmission.CertificateIndexed
