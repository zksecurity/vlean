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

open ReservedNatLeShape in
/-- An authenticated Nat.le is already in the certificate prelude: its constructor, recursor and
iota records are read from the auxiliary environment. -/
theorem replayAt {V : Type _} [ConLeche.SetTheory V] {base : Env} {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs base) a
      base)
    (earlier : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (key : m.former.name = leName)
    (copies : Keeps CertificatePrelude.environment base) (keeps : Keeps base s.env) :
    let n := SmallBasis.auxiliaryNames xs base
    FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  intro n
  have copyKeep : Keeps CertificatePrelude.environment s.env := fun k ci hit => keeps k ci (copies k ci hit)
  have member : m ∈ b.members := by rw [one]; simp
  have fFresh : Fresh Γ m.former.index := fresh _ (formerEntry one)
  have plain := SmallBasis.freshFamilyAnnotations earlier fFresh
  have plain2 : Reserved.annotations (canonical prior) m.former.index ≠ some 2 := fun h => by
    rw [plain] at h; contradiction
  have inj := canonicalInj earlier
  have noValue (v q) : ¬ (withColumns Γ b (Reserved.roles (canonical prior))).1.constValue
      m.former.index v q := by
    intro old
    obtain ⟨u,t,p,typed⟩ := (owned earlier).1.constValue _ _ _ old
    exact fFresh u t p typed
  have rcr := isRec step member key new matched inj plain2
  obtain ⟨_,recName,refl,step',nat,sc,ident,raw⟩ :=
    leRawOfStep step rcr member key new matched inj plain2 noValue
  have rk : m.recursor.name = leName.str "rec" := by rw [recName,key]
  have ctors := ident.ctors
  have present (e : Entry) (mem : e ∈ b.entries) :
      (base.find? e.constant.name).isSome = true := by
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (base.find? m.former.name).isSome = true
      rw [key]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ former⟩
    · rcases j with ⟨_ | _ | k,bound⟩
      · have eq : m.ctors[0] = refl := by simp [ctors]
        change (base.find? m.ctors[0].name).isSome = true
        rw [eq,ident.reflName]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ reflInfo⟩
      · have eq : m.ctors[1] = step' := by simp [ctors]
        change (base.find? m.ctors[1].name).isSome = true
        rw [eq,ident.stepName]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ stepInfo⟩
      · simp [ctors] at bound; omega
    · change (base.find? m.recursor.name).isSome = true
      rw [rk]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ recursorInfo⟩
  have named := reservedFamilyNames hist suffix step matched base present
  have fKey : n.constant m.former.index = leName := (named _ (formerEntry one)).trans key
  have ctorMem {j : Nat} {c : Constructor} (h : m.ctors[j]? = some c) : n.constant c.index = c.name :=
    named _ (List.mem_append_left b.recursors (List.mem_append_right b.formers (ctorEntryAt one h)))
  have cr : n.constant refl.index = leReflName :=
    (ctorMem (j := 0) (by rw [ctors]; rfl)).trans ident.reflName
  have cs : n.constant step'.index = leStepName :=
    (ctorMem (j := 1) (by rw [ctors]; rfl)).trans ident.stepName
  have rn : n.constant m.recursor.index = leName.str "rec" := (named _ (recEntry one)).trans rk
  have past : prior <:+ xs := (List.suffix_cons _ _).trans suffix
  have nn : n.constant nat = natName :=
    historyNamesOnPrefix hist past _ ident.natName (List.mem_append_left _ (by decide))
  have sn : n.constant sc = natSuccName :=
    historyNamesOnPrefix hist past _ ident.succName (List.mem_append_left _ (by decide))
  obtain ⟨fInfo,rInfo,sInfo,recInfo⟩ := records one ident raw rcr fKey cr cs rn nn sn
  have reads : FamilyReads b m n s.env := by
    refine ⟨?_,?_,?_⟩
    · rw [fKey,fInfo]; exact copyKeep _ _ checked.former
    · intro j
      rcases j with ⟨_ | _ | k,bound⟩
      · have eq : m.ctors[0] = refl := by simp [ctors]
        rw [Fin.getElem_fin,eq,cr,rInfo]; exact copyKeep _ _ reflInfo
      · have eq : m.ctors[1] = step' := by simp [ctors]
        rw [Fin.getElem_fin,eq,cs,sInfo]; exact copyKeep _ _ stepInfo
      · simp [ctors] at bound; omega
    · rw [rn,recInfo]; exact copyKeep _ _ recursorInfo
  refine ⟨reads,majors step one key new matched inj rcr,?_⟩
  intro F preserved
  rw [recInfo]
  exact recReads (fun k ci hit => preserved k ci (keeps k ci (copies k ci hit)))


theorem replay {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs CertificatePrelude.environment) a
      CertificatePrelude.environment)
    (earlier : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (key : m.former.name = leName)
    (keeps : Keeps CertificatePrelude.environment s.env) :
    let n := SmallBasis.auxiliaryNames xs CertificatePrelude.environment
    FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  exact replayAt hist suffix s earlier fresh new step matched one key (fun _ _ h => h) keeps

end NatLe

/-! ## HEq -/

namespace HEq
open ReservedHEqShape

def refNames : Names :=
  ⟨fun i => match i with
    | 0 => heqName
    | 1 => heqReflName
    | _ => heqName.str "rec",
    .num .anonymous⟩

def refCtor : Constructor := ⟨⟨1,heqReflName,reflTypeAt 0⟩,0,reflRhsAt 0 1⟩
def refMember : Member :=
  ⟨⟨0,heqName,formerTypeAt⟩,2,[refCtor],⟨2,heqName.str "rec",recTypeAt 0 1⟩,true⟩
def refBlock : Block := ⟨1,2,[refMember],false,true⟩

set_option maxRecDepth 100000 in
theorem former : CertificatePrelude.environment.find? (refNames.constant 0) =
    some (replayFormer refBlock refMember refNames) := by decide +kernel

set_option maxRecDepth 100000 in
theorem ctorInfo : CertificatePrelude.environment.find? (refNames.constant 1) =
    some (.ctorInfo (refCtor.translate refNames (familyFormals 1)) 2 0 (refNames.constant 0)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem recursorInfo : CertificatePrelude.environment.find? (refNames.constant 2) =
    some (indexedRecursorInfo refBlock refMember refNames) := by decide +kernel

theorem checked : FamilyReads refBlock refMember refNames CertificatePrelude.environment := by
  refine ⟨former,?_,recursorInfo⟩
  intro j
  obtain ⟨j,h⟩ := j
  match j, h with
  | 0, _ => exact ctorInfo

theorem recReads {E : Env} (keep : Keeps CertificatePrelude.environment E) :
    RecReads E.find? (indexedRecursorInfo refBlock refMember refNames) := by
  unfold indexedRecursorInfo
  apply recReads_of_rules
  intro j r hit
  match j with
  | 0 =>
    have same : blockRule refBlock refNames refCtor = r := Option.some.inj hit
    subst r
    exact ruleReadsB_of_firstReads (keep _ _ ctorInfo) (by decide +kernel)
  | k + 1 => contradiction

theorem records {b : Block} {m : Member} {c : Constructor} {n : Names} (one : b.members = [m])
    (ident : HEqIdentity b m c) (raw : HEqRaw m c b) (noRec : b.recursive = false)
    (former : n.constant m.former.index = heqName) (cn : n.constant c.index = heqReflName)
    (rn : n.constant m.recursor.index = heqName.str "rec") :
    replayFormer b m n = replayFormer refBlock refMember refNames ∧
    ConstantInfo.ctorInfo (c.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index) =
      .ctorInfo (refCtor.translate refNames (familyFormals 1)) 2 0 (refNames.constant 0) ∧
    indexedRecursorInfo b m n = indexedRecursorInfo refBlock refMember refNames := by
  have f : m.former.translate n (familyFormals b.numUniverses) =
      refMember.former.translate refNames (familyFormals 1) := by
    unfold Constant.translate
    rw [former,ident.universes,ident.former]
    simp [refMember,refNames,formerTypeAt,sortU,term,level,declarationNames,familyFormals]
  have cv : c.translate n (familyFormals b.numUniverses) = refCtor.translate refNames (familyFormals 1) := by
    unfold Constant.translate
    rw [cn,ident.universes,ident.ctorType]
    simp [refCtor,refNames,reflTypeAt,heqApp,sortU,term,level,declarationNames,familyFormals,former]
  have lps : b.recFormals = refBlock.recFormals := by
    simp [Block.recFormals,raw.large,ident.universes,refBlock]
  have recVal : m.recursor.translate n b.recFormals =
      refMember.recursor.translate refNames refBlock.recFormals := by
    unfold Constant.translate
    rw [rn,lps,raw.recType]
    simp [refBlock,refMember,refNames,recTypeAt,motTAt,reflMinorTAt,heqApp,sortV,term,level,declarationNames,
      Block.recFormals,familyFormals,former,cn]
  have prefixCount : b.recPrefix = refBlock.recPrefix := by
    simp [Block.recPrefix,Block.constructors,one,ident.ctors,ident.params,refBlock,refMember]
  have rule : blockRule b n c = blockRule refBlock refNames refCtor := by
    unfold blockRule
    rw [cn,raw.fields,lps,raw.rhs]
    simp [refBlock,refCtor,refNames,reflRhsAt,motTAt,reflMinorTAt,heqApp,sortV,term,level,declarationNames,
      Block.recFormals,familyFormals,former,cn]
  refine ⟨?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,cv,ident.ctors,ident.params,raw.indices,noRec,raw.fields,refBlock,refMember,refCtor]
  · rw [cv,ident.params,raw.fields,former]; rfl
  · simp [indexedRecursorInfo,prefixCount,recVal,raw.indices,raw.isK,ident.ctors,rule,refMember]

/-- The ordinary iota comparands. -/
theorem majors {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context} {b : Block} {m : Member}
    {c : Constructor} (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (ident : HEqIdentity b m c) (noRec : b.recursive = false) (n : Names) : MajorReplay b m n := by
  cases step with
  | nonrecursive m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    obtain ⟨o⟩ := family.frame
    exact o.comparands one n
  | recursive _ family => exact Bool.noConfusion (family.recursive.symm.trans noRec)
  | directRecursive _ family => exact Bool.noConfusion (family.recursive.symm.trans noRec)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    have h := family.noConstructors
    rw [ident.ctors] at h
    contradiction
  | direct m' family =>
    have h := family.noParams
    rw [ident.params] at h
    contradiction

/-- An authenticated HEq is already in the certificate prelude. -/
theorem replayAt {V : Type _} [ConLeche.SetTheory V] {base : Env} {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs base) a
      base)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (key : m.former.name = heqName)
    (copies : Keeps CertificatePrelude.environment base) (keeps : Keeps base s.env) :
    let n := SmallBasis.auxiliaryNames xs base
    FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  intro n
  have copyKeep : Keeps CertificatePrelude.environment s.env := fun k ci hit => keeps k ci (copies k ci hit)
  have member : m ∈ b.members := by rw [one]; simp
  obtain ⟨_,noRec,recName,c,ident,raw⟩ := heqRawOfStep step member key new matched
  have rk : m.recursor.name = heqName.str "rec" := by rw [recName,key]
  have ctors := ident.ctors
  have present (e : Entry) (mem : e ∈ b.entries) :
      (base.find? e.constant.name).isSome = true := by
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (base.find? m.former.name).isSome = true
      rw [key]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ former⟩
    · have eq : m.ctors[j] = c := by simp [ctors]
      change (base.find? m.ctors[j].name).isSome = true
      rw [eq,ident.ctorName]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ ctorInfo⟩
    · change (base.find? m.recursor.name).isSome = true
      rw [rk]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ recursorInfo⟩
  have named := reservedFamilyNames hist suffix step matched base present
  have fKey : n.constant m.former.index = heqName := (named _ (formerEntry one)).trans key
  have cMem : c ∈ m.ctors := by simp [ctors]
  have cKey : n.constant c.index = heqReflName := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp cMem
    have mem := List.mem_append_left b.recursors (List.mem_append_right b.formers (ctorEntryAt one hj))
    exact (named _ mem).trans ident.ctorName
  have rKey : n.constant m.recursor.index = heqName.str "rec" := (named _ (recEntry one)).trans rk
  obtain ⟨fInfo,cInfo,recInfo⟩ := records one ident raw noRec fKey cKey rKey
  have reads : FamilyReads b m n s.env := by
    refine ⟨?_,?_,?_⟩
    · rw [fKey,fInfo]; exact copyKeep _ _ checked.former
    · intro j
      have eq : m.ctors[j] = c := by simp [ctors]
      rw [eq,cKey,cInfo]; exact copyKeep _ _ ctorInfo
    · rw [rKey,recInfo]; exact copyKeep _ _ recursorInfo
  refine ⟨reads,majors step one ident noRec n,?_⟩
  intro F preserved
  rw [recInfo]
  exact recReads (fun k ci hit => preserved k ci (keeps k ci (copies k ci hit)))


theorem replay {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs CertificatePrelude.environment) a
      CertificatePrelude.environment)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (key : m.former.name = heqName)
    (keeps : Keeps CertificatePrelude.environment s.env) :
    let n := SmallBasis.auxiliaryNames xs CertificatePrelude.environment
    FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  exact replayAt hist suffix s fresh new step matched one key (fun _ _ h => h) keeps

end HEq

/-! ## False -/

namespace False
open ConLeche (falseName)

def refNames : Names := ⟨fun i => if i = 0 then falseName else falseName.str "rec",.num .anonymous⟩
def refMember : Member :=
  ⟨⟨0,falseName,.sort .zero⟩,0,[],
    ⟨1,falseName.str "rec",.pi (.pi (.const 0 []) (.sort (.param 0))) (.pi (.const 0 []) (.app (.bvar 1) (.bvar 0)))⟩,
    false⟩
def refBlock : Block := ⟨0,0,[refMember],false,true⟩

set_option maxRecDepth 100000 in
theorem former : CertificatePrelude.environment.find? (refNames.constant 0) =
    some (replayFormer refBlock refMember refNames) := by decide +kernel

set_option maxRecDepth 100000 in
theorem recursorInfo : CertificatePrelude.environment.find? (refNames.constant 1) =
    some (indexedRecursorInfo refBlock refMember refNames) := by decide +kernel

theorem checked : FamilyReads refBlock refMember refNames CertificatePrelude.environment :=
  ⟨former,fun j => (Nat.not_lt_zero _ j.isLt).elim,recursorInfo⟩

theorem recReads {E : Env} (keep : Keeps CertificatePrelude.environment E) :
    RecReads E.find? (indexedRecursorInfo refBlock refMember refNames) := by
  unfold indexedRecursorInfo
  apply recReads_of_rules
  intro j r hit
  contradiction

open FalseReplay in
/-- The ordinary iota comparands and the closed recursor type of an admitted False. -/
theorem arms {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context} {b : Block} {m : Member}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m]) (idn : Identity b m) (n : Names) :
    MajorReplay b m n ∧ m.recursor.type.fvb = 0 := by
  cases step with
  | nonrecursive m' family _ _ _ types _ =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    obtain ⟨o⟩ := family.frame
    exact ⟨o.comparands one n,(types _ (recEntry one)).1⟩
  | empty m' family _ _ _ types =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    have indexed := family.toIndexed ann (by rw [idn.arity,idn.type]; exact ⟨rfl,rfl,by decide⟩)
    obtain ⟨o⟩ := indexed.frame
    exact ⟨o.comparands one n,(types _ (recEntry one)).1⟩
  | recursive m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,flags,_,_,_,_,count,flag,_,_⟩ := family.shape
    have empty : flags = [] := List.length_eq_zero_iff.mp (by simpa [idn.ctors] using count)
    rw [empty,family.recursive] at flag
    contradiction
  | direct m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    have h := family.nonempty
    rw [idn.ctors] at h
    contradiction
  | directRecursive m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    have h := family.nonempty
    rw [idn.ctors] at h
    contradiction
  | «mutual» _ family =>
    have h := family.several
    rw [one] at h
    simp at h

open FalseReplay in
/-- An authenticated False is already in the certificate prelude. -/
theorem replayAt {V : Type _} [ConLeche.SetTheory V] {base : Env} {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs base) a
      base)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (key : m.former.name = falseName)
    (copies : Keeps CertificatePrelude.environment base) (keeps : Keeps base s.env) :
    let n := SmallBasis.auxiliaryNames xs base
    FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  intro n
  have copyKeep : Keeps CertificatePrelude.environment s.env := fun k ci hit => keeps k ci (copies k ci hit)
  have idn := identity one key matched
  obtain ⟨majors,closed⟩ := arms step one idn n
  obtain ⟨recName,noRec,large,indices,noK,recType⟩ := shape step one idn n closed
  have rk : m.recursor.name = falseName.str "rec" := by rw [recName,key]
  have present (e : Entry) (mem : e ∈ b.entries) :
      (base.find? e.constant.name).isSome = true := by
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (base.find? m.former.name).isSome = true
      rw [key]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ former⟩
    · have h0 : m.ctors.length = 0 := by rw [idn.ctors]; rfl
      have := j.isLt
      omega
    · change (base.find? m.recursor.name).isSome = true
      rw [rk]; exact Option.isSome_iff_exists.mpr ⟨_,copies _ _ recursorInfo⟩
  have named := reservedFamilyNames hist suffix step matched base present
  have fKey : n.constant m.former.index = falseName := (named _ (formerEntry one)).trans key
  have rKey : n.constant m.recursor.index = falseName.str "rec" := (named _ (recEntry one)).trans rk
  have f : m.former.translate n (familyFormals b.numUniverses) =
      refMember.former.translate refNames (familyFormals 0) := by
    unfold Constant.translate
    rw [fKey,idn.arity,idn.type]
    simp [refMember,refNames,term,level,declarationNames,familyFormals]
  have lps : b.recFormals = refBlock.recFormals := by
    simp [Block.recFormals,large,idn.arity,refBlock]
  have recVal : m.recursor.translate n b.recFormals =
      refMember.recursor.translate refNames refBlock.recFormals := by
    apply SmallBasis.constantValEq
    · simp [Constant.translate,rKey,refMember,refNames]
    · simp [Constant.translate,lps]
    · rw [recType]
      simp [Constant.translate,eliminator,refMember,refNames,refBlock,term,level,declarationNames,
        Block.recFormals,familyFormals,motiveFormal,fKey]
  have prefixCount : b.recPrefix = refBlock.recPrefix := by
    simp [Block.recPrefix,Block.constructors,one,idn.ctors,idn.params,refBlock,refMember]
  have fInfo : replayFormer b m n = replayFormer refBlock refMember refNames := by
    simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,idn.ctors,idn.params,indices,noRec,refBlock,refMember]
  have recInfo : indexedRecursorInfo b m n = indexedRecursorInfo refBlock refMember refNames := by
    simp [indexedRecursorInfo,prefixCount,recVal,indices,noK,idn.ctors,refMember]
  have reads : FamilyReads b m n s.env := by
    refine ⟨?_,?_,?_⟩
    · rw [fKey,fInfo]; exact copyKeep _ _ checked.former
    · intro j
      have h0 : m.ctors.length = 0 := by rw [idn.ctors]; rfl
      have := j.isLt
      omega
    · rw [rKey,recInfo]; exact copyKeep _ _ recursorInfo
  refine ⟨reads,majors,?_⟩
  intro F preserved
  rw [recInfo]
  exact recReads (fun k ci hit => preserved k ci (keeps k ci (copies k ci hit)))


theorem replay {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs CertificatePrelude.environment) a
      CertificatePrelude.environment)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (key : m.former.name = falseName)
    (keeps : Keeps CertificatePrelude.environment s.env) :
    let n := SmallBasis.auxiliaryNames xs CertificatePrelude.environment
    FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  exact replayAt hist suffix s fresh new step matched one key (fun _ _ h => h) keeps

end False

end VLean.TermAdmission.CertificateIndexed
