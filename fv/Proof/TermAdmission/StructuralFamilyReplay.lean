import Proof.TermAdmission.StructuralPrelude
import Proof.TermAdmission.StructuralFamilyIdentity
import Proof.TermAdmission.CanonicalProjectionReplay
import Proof.TermAdmission.PublicFamilyInstallation

set_option autoImplicit false
namespace VLean.TermAdmission.StructuralShape
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open SmallBasis (FamilyReads replayFormer replayShape)

def StructurePin.fields : StructurePin → Nat
  | .punit => 0
  | .pprod => 2
  | .classNat => 1

def StructurePin.recType (pin : StructurePin) (nt f c : Nat) : Expr :=
  match pin with
  | .punit => punitRecAt f c
  | .pprod => pprodRecAt f c
  | .classNat => ofNatRecAt nt f c

def StructurePin.ctorBody (pin : StructurePin) (nt f c : Nat) : Expr :=
  match pin with
  | .punit => punitRhsAt f c
  | .pprod => pprodRhsAt f c
  | .classNat => ofNatRhsAt nt f c

structure StructureShape (pin : StructurePin) (b : Block) (m : Member) (c : Constructor) (nt : Nat) : Prop where
  recName : m.recursor.name = m.former.name.str "rec"
  noRec : b.recursive = false
  large : b.large = true
  indices : m.numIndices = 0
  noK : m.isK = false
  fields : c.numFields = pin.fields
  recType : m.recursor.type = pin.recType nt m.former.index c.index
  body : c.rhs = pin.ctorBody nt m.former.index c.index

theorem StructureIdentity.shape {pin prior b m c nt} (i : StructureIdentity pin prior b m c nt)
    {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m]) :
    StructureShape pin b m c nt := by
  obtain ⟨ctors,u,p,_,_,f,ct⟩ := i
  cases pin with
  | punit =>
    have plain := punitNonrecursive step one ctors u p f ct
    obtain ⟨a,b,c,d,e,g,h⟩ := punitOfStep step one plain ctors u p f ct
    exact ⟨a,plain,b,c,d,e,g,h⟩
  | pprod =>
    have plain := pprodNonrecursive step one ctors u p f ct
    obtain ⟨a,b,c,d,e,g,h⟩ := pprodOfStep step one plain ctors u p f ct
    exact ⟨a,plain,b,c,d,e,g,h⟩
  | classNat =>
    have plain := ofNatNonrecursive step one ctors u p f ct
    obtain ⟨a,b,c,d,e,g,h⟩ := ofNatOfStep step one plain ctors u p f ct
    exact ⟨a,plain,b,c,d,e,g,h⟩

private def StructurePin.refNames (pin : StructurePin) : Names :=
  ⟨fun i => match i with
    | 0 => pin.name
    | 1 => pin.ctor
    | 2 => pin.name.str "rec"
    | _ => natName,
    .num .anonymous⟩

private def StructurePin.refCtor (pin : StructurePin) : Constructor :=
  ⟨⟨1,pin.ctor,pin.ctorType 3 0⟩,pin.fields,pin.ctorBody 3 0 1⟩

private def StructurePin.refMember (pin : StructurePin) : Member :=
  ⟨⟨0,pin.name,pin.formerType 3⟩,0,[pin.refCtor],⟨2,pin.name.str "rec",pin.recType 3 0 1⟩,false⟩

private def StructurePin.refBlock (pin : StructurePin) : Block :=
  ⟨pin.arity,pin.params,[pin.refMember],false,true⟩

private def StructurePin.ctorInfo (pin : StructurePin) : ConstantInfo :=
  .ctorInfo (pin.refCtor.translate pin.refNames (familyFormals pin.arity)) pin.params pin.fields pin.name

private theorem StructurePin.checked (pin : StructurePin) :
    FamilyReads pin.refBlock pin.refMember pin.refNames StructuralPrelude.environment := by
  constructor
  · cases pin <;> rfl
  · intro j
    have eq : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
    obtain ⟨j,h⟩ := j
    simp only at eq
    subst j
    cases pin <;> rfl
  · cases pin <;> rfl

private theorem StructurePin.checkedTable (pin : StructurePin) :
    HasStructureTable pin.refNames StructuralPrelude.environment pin.refBlock pin.refMember := by
  intro c eq
  have same : pin.refCtor = c := List.singleton_inj.mp eq
  subst c
  cases pin <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem StructurePin.recReads (pin : StructurePin) {E : Env} (keep : Keeps StructuralPrelude.environment E) :
    RecReads E.find? (indexedRecursorInfo pin.refBlock pin.refMember pin.refNames) := by
  unfold indexedRecursorInfo
  apply recReads_of_rules
  intro j r hit
  cases j with
  | zero =>
    have same : blockRule pin.refBlock pin.refNames pin.refCtor = r := Option.some.inj hit
    subst r
    have ctor : StructuralPrelude.environment.find? pin.ctor = some pin.ctorInfo := by cases pin <;> rfl
    cases pin <;>
      exact ruleReadsB_of_firstReads (keep _ _ ctor) (by decide +kernel)
  | succ k => contradiction

private theorem samePrefix {pin b m c nt prior} (one : b.members = [m])
    (i : StructureIdentity pin prior b m c nt) :
    b.recPrefix = pin.refBlock.recPrefix := by
  simp [Block.recPrefix,Block.constructors,one,i.ctors,i.params,StructurePin.refBlock,StructurePin.refMember]

private theorem records {pin b m c nt prior} {n : Names} (one : b.members = [m])
    (i : StructureIdentity pin prior b m c nt) (shape : StructureShape pin b m c nt)
    (former : n.constant m.former.index = pin.name) (ctor : n.constant c.index = pin.ctor)
    (recName : n.constant m.recursor.index = pin.name.str "rec")
    (nat : pin = .classNat → n.constant nt = natName) :
    replayFormer b m n = replayFormer pin.refBlock pin.refMember pin.refNames ∧
    ConstantInfo.ctorInfo (c.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index) = pin.ctorInfo ∧
    indexedRecursorInfo b m n = indexedRecursorInfo pin.refBlock pin.refMember pin.refNames := by
  have f : m.former.translate n (familyFormals b.numUniverses) =
      pin.refMember.former.translate pin.refNames (familyFormals pin.arity) := by
    unfold Constant.translate
    rw [former,i.arity,i.formerType]
    cases pin <;>
      simp [StructurePin.refMember,StructurePin.refNames,StructurePin.formerType,ofNatFormer,pprodFormer,
        term,level,declarationNames,nat]
  have cval : c.translate n (familyFormals b.numUniverses) =
      pin.refCtor.translate pin.refNames (familyFormals pin.arity) := by
    unfold Constant.translate
    rw [ctor,i.arity,i.ctorType]
    cases pin <;>
      simp [StructurePin.refCtor,StructurePin.refNames,StructurePin.ctorType,ofNatCtor,pprodCtor,
        term,level,declarationNames,former,nat]
  have lps : b.recFormals = pin.refBlock.recFormals := by
    simp [Block.recFormals,shape.large,i.arity,StructurePin.refBlock]
  have recVal : m.recursor.translate n b.recFormals =
      pin.refMember.recursor.translate pin.refNames pin.refBlock.recFormals := by
    unfold Constant.translate
    rw [recName,lps,shape.recType]
    cases pin <;>
      simp [StructurePin.refBlock,StructurePin.refMember,StructurePin.refNames,StructurePin.recType,
        punitRecAt,pprodRecAt,ofNatRecAt,pprodMot,pprodMin,pprodMaj,ofNatMot,ofNatMin,ofNatMaj,term,level,declarationNames,former,ctor,nat]
  have rule : blockRule b n c = blockRule pin.refBlock pin.refNames pin.refCtor := by
    unfold blockRule
    rw [ctor,shape.fields,lps,shape.body]
    cases pin <;>
      simp [StructurePin.refBlock,StructurePin.refCtor,StructurePin.refNames,StructurePin.ctorBody,
        punitRhsAt,pprodRhsAt,ofNatRhsAt,pprodMot,pprodMin,ofNatMot,ofNatMin,term,level,declarationNames,former,ctor,nat]
  refine ⟨?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,cval,i.ctors,i.params,shape.noRec,shape.indices,shape.fields,
      StructurePin.refBlock,StructurePin.refMember,StructurePin.refCtor]
  · rw [cval,i.params,shape.fields,former]
    rfl
  · simp [indexedRecursorInfo,samePrefix one i,recVal,shape.indices,shape.noK,i.ctors,rule,
      StructurePin.refMember]

private theorem StructureIdentity.majors {pin prior b m c nt} (i : StructureIdentity pin prior b m c nt)
    {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (shape : StructureShape pin b m c nt) (n : Names) : MajorReplay b m n := by
  cases step with
  | nonrecursive m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    obtain ⟨o⟩ := family.frame
    exact o.comparands one n
  | recursive _ family => exact Bool.noConfusion (family.recursive.symm.trans shape.noRec)
  | directRecursive _ family => exact Bool.noConfusion (family.recursive.symm.trans shape.noRec)
  | «mutual» _ family =>
    have := family.several
    rw [one] at this
    simp at this
  | empty m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    have h := family.noConstructors
    rw [i.ctors] at h
    contradiction
  | direct m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans one)
    subst m'
    cases pin with
    | punit =>
      obtain ⟨l,_,s,elim,_⟩ := family.shape
      rw [i.formerType] at s
      obtain rfl := Expr.sort.inj s
      rcases elim with ⟨pos,_⟩ | ⟨zero,_⟩
      · cases pos
      · cases zero
    | pprod => have h := family.noParams; rw [i.params] at h; contradiction
    | classNat => have h := family.noParams; rw [i.params] at h; contradiction

/-- Reuse an singleton block once its constructor and recursor
records, and any projection table, match the actual step. -/
theorem finishFamilyReplayWithRoles {V : Type _} [ConLeche.SetTheory V] {prior Γ Δ b n a m base}
    (s : HistoryModel V prior Γ n a base)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical prior) b = true)
    (allowed : ∀ e ∈ b.entries, StageRole n e (Reserved.roles (canonical prior) b e.position))
    (one : b.members = [m]) (reads : FamilyReads b m n s.env)
    (projections : m.numIndices = 0 ∧ HasStructureTable n s.env b m ∧
      (∀ j : Fin m.ctors.length,
        ((m.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
          (b.numParams + m.ctors[j].numFields)).isSome = true) ∨
      0 < m.numIndices ∨ m.ctors.length ≠ 1)
    (majors : MajorReplay b m n) (pinned : PinnedNames (.family b :: prior) n)
    (iota : ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n)) :
    ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize n b := by
  have nd : (b.entries.map (·.constant.index)).Nodup := by cases step <;> assumption
  let roles := Reserved.roles (canonical prior)
  let after := published roles Γ b
  have owners := (owned history).1
  have stored := reads.stores one
  have staged := stagedAgreementsWithPins (roles := roles) (es := b.entries) s.agreements owners
    (fun _ => id) fresh allowed (fun e mem => by
      obtain ⟨ci,hit,nd,len,ty,_⟩ := stored e mem
      exact ⟨ci,hit,len,nd,ty⟩)
  have source : SingleSource Γ b m := ⟨one,fresh,owners⟩
  have projs := match projections with
    | .inl ⟨indexFree,tbl,spine⟩ => SmallBasis.replayStructureAgreements source reads s.model.wf tbl
        indexFree spine staged
    | .inr noStructure => source.replayProjections noStructure staged
  obtain ⟨proj,bodiesAgree,eta⟩ := projs
  obtain ⟨rec,domain,K⟩ := source.replayRecursors reads.former reads.ctors reads.recursor
    s.interprets.2.1 (singleIndices one nd) majors staged
  have envAg : EnvironmentAgreement after.1 n s.env :=
    ⟨staged.environment.primitiveLookup,staged.environment.boolCtorLookup,staged.environment.natCtorLookup,
     staged.environment.stringLookup,staged.environment.stringHead,staged.environment.natLookup,
     staged.environment.typeLookup,staged.environment.definitionLookup⟩
  have ag : Agreements after.1 after.2 n s.env :=
    ⟨envAg,proj,bodiesAgree,eta,rec,domain,K,⟨staged.quotientLift.liftLookup,staged.quotientLift.mkLookup⟩,
     ⟨staged.quotientInd.indLookup⟩⟩
  obtain ⟨ex⟩ := s.reuseFamilyExtension history fresh new matched step
    ⟨s.env,(familyResult step).symm ▸ ag,stored,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩ pinned
  refine ⟨ex,FamilyIotaReads.ofSingle ex.after.model.normalize one
    (ex.keep _ _ reads.recursor) ?_⟩
  exact iota _ ex.keep

/-- Reuse an ordinary singleton block once its constructor and recursor
records, and any projection table, match the actual step. -/
theorem finishFamilyReplay {V : Type _} [ConLeche.SetTheory V] {prior Γ Δ b n a m base}
    (s : HistoryModel V prior Γ n a base)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (reads : FamilyReads b m n s.env)
    (projections : m.numIndices = 0 ∧ HasStructureTable n s.env b m ∧
      (∀ j : Fin m.ctors.length,
        ((m.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
          (b.numParams + m.ctors[j].numFields)).isSome = true) ∨
      0 < m.numIndices ∨ m.ctors.length ≠ 1)
    (majors : MajorReplay b m n) (pinned : PinnedNames (.family b :: prior) n)
    (iota : ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n)) :
    ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize n b :=
  finishFamilyReplayWithRoles s history fresh new step (fun e mem p => (ordinary e mem p).elim)
    (fun e _ _ hit => by rw [noReservedRoles ordinary e.position] at hit; contradiction)
    one reads projections majors pinned iota

/-- Reuse an ordinary structure once its constructor, recursor and
projection records have been matched against the actual step. -/
theorem finishStructureReplay {V : Type _} [ConLeche.SetTheory V] {prior Γ Δ b n a m base}
    (s : HistoryModel V prior Γ n a base)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (indexFree : m.numIndices = 0)
    (reads : FamilyReads b m n s.env) (tbl : HasStructureTable n s.env b m)
    (spine : ∀ j : Fin m.ctors.length,
      ((m.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
        (b.numParams + m.ctors[j].numFields)).isSome = true)
    (majors : MajorReplay b m n) (pinned : PinnedNames (.family b :: prior) n)
    (iota : ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n)) :
    ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize n b :=
  finishFamilyReplay s history fresh new step ordinary one reads (.inl ⟨indexFree,tbl,spine⟩) majors pinned iota

/-- Publish an authenticated structure already in the checker-verified
auxiliary. The constructor, recursor, and projection table are all replayed. -/
theorem replayAt {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base} {pin : StructurePin}
    (copies : Keeps StructuralPrelude.environment base) (copiedTables : KeepsTables StructuralPrelude.environment base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs base) a base)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (key : m.former.name = pin.name)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keeps : Keeps base s.env)
    (keptTables : KeepsTables base s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (SmallBasis.auxiliaryNames xs base) b := by
  let n := SmallBasis.auxiliaryNames xs base
  have keep : Keeps StructuralPrelude.environment s.env := fun k ci hit => keeps k ci (copies k ci hit)
  have presentBase {k : Name} (hit : (StructuralPrelude.environment.find? k).isSome = true) :
      (base.find? k).isSome = true := by
    obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit
    exact Option.isSome_iff_exists.mpr ⟨ci,copies k ci loc⟩
  have tablesKeep : KeepsTables StructuralPrelude.environment s.env := fun k hit =>
    (keptTables k (presentBase hit)).trans (copiedTables k hit)
  obtain ⟨c,nt,i⟩ := structureIdentity history one key new matched
  have shape := i.shape step one
  have rk : m.recursor.name = pin.name.str "rec" := by rw [shape.recName,key]
  have present (e : Entry) (mem : e ∈ b.entries) : (base.find? e.constant.name).isSome = true := by
    apply presentBase
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (StructuralPrelude.environment.find? m.former.name).isSome = true
      rw [key]; cases pin <;> rfl
    · have eq : m.ctors[j] = c := by simp [i.ctors]
      change (StructuralPrelude.environment.find? m.ctors[j].name).isSome = true
      rw [eq,i.ctorName]; cases pin <;> rfl
    · change (StructuralPrelude.environment.find? m.recursor.name).isSome = true
      rw [rk]; cases pin <;> rfl
  have named := reservedFamilyNames hist suffix step matched base present
  have fKey : n.constant m.former.index = pin.name := (named _ (formerEntry one)).trans key
  have cMem : c ∈ m.ctors := by simp [i.ctors]
  have cKey : n.constant c.index = pin.ctor := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp cMem
    have mem := List.mem_append_left b.recursors
      (List.mem_append_right b.formers (ctorEntryAt one hj))
    exact (named _ mem).trans i.ctorName
  have rKey : n.constant m.recursor.index = pin.name.str "rec" := (named _ (recEntry one)).trans rk
  have ntKey : pin = .classNat → n.constant nt = natName := fun h =>
    historyNamesOnPrefix hist ((List.suffix_cons _ _).trans suffix) _ (i.natKey h)
      (List.mem_append_left _ (by decide))
  obtain ⟨fInfo,cInfo,rInfo⟩ := records one i shape fKey cKey rKey ntKey
  have refCtor := pin.checked.ctors ⟨0,by simp [StructurePin.refMember]⟩
  have reads : FamilyReads b m n s.env := by
    constructor
    · rw [fKey,fInfo]
      exact keep _ _ pin.checked.former
    · intro j
      have eq : m.ctors[j] = c := by simp [i.ctors]
      rw [eq,cKey,cInfo]
      exact keep _ _ refCtor
    · rw [rKey,rInfo]
      exact keep _ _ pin.checked.recursor
  have cv := (ConstantInfo.ctorInfo.inj (show _ = ConstantInfo.ctorInfo _ _ _ _ from cInfo)).1
  have tbl : HasStructureTable n s.env b m := by
    intro d ds
    have eq : c = d := List.singleton_inj.mp (i.ctors.symm.trans ds)
    subst d
    obtain ⟨table,t,si,ct,pr,fi,lp,body⟩ := pin.checkedTable pin.refCtor rfl
    refine ⟨table,?_,si.trans fKey.symm,ct.trans cKey.symm,pr.trans i.params.symm,
      fi.trans shape.fields.symm,lp.trans (congrArg familyFormals i.arity).symm,?_⟩
    · have live : (StructuralPrelude.environment.find? pin.name).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨_,pin.checked.former⟩
      rw [fKey,tablesKeep _ live]
      exact t
    · rw [cv]; exact body
  have spine (j : Fin m.ctors.length) :
      ((m.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
        (b.numParams + m.ctors[j].numFields)).isSome = true := by
    have eq : m.ctors[j] = c := by simp [i.ctors]
    rw [eq,cv,i.params,shape.fields]
    cases pin <;> rfl
  have pinned : PinnedNames (.family b :: prior) n := fun _ _ hit live =>
    historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ live)
  apply finishStructureReplay s history fresh new step ordinary one shape.indices reads tbl spine
    (i.majors step one shape n) pinned
  intro F preserved
  rw [rInfo]
  exact pin.recReads (fun k ci hit => preserved k ci (keep _ _ hit))

/-- Publish an authenticated structure already in the checker-verified
auxiliary. The constructor, recursor, and projection table are all replayed. -/
theorem replay {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m} {pin : StructurePin}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs StructuralPrelude.environment)
      a StructuralPrelude.environment)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (key : m.former.name = pin.name)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keep : Keeps StructuralPrelude.environment s.env)
    (tablesKeep : KeepsTables StructuralPrelude.environment s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (SmallBasis.auxiliaryNames xs StructuralPrelude.environment) b :=
  replayAt (fun _ _ h => h) (fun _ _ => rfl) hist suffix s history fresh new step ordinary one key matched keep tablesKeep

end VLean.TermAdmission.StructuralShape
