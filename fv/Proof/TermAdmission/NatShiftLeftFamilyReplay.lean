import Proof.TermAdmission.NatShiftLeftPrelude
import Proof.TermAdmission.StructuralFamilyReplay
import Proof.TermAdmission.SingletonIdentity

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftLeftPrelude
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open SmallBasis (FamilyReads replayFormer replayShape)
open StructuralShape

inductive MulPin where
  | mul | hetero
  deriving DecidableEq

def MulPin.name : MulPin → Name
  | .mul => .str .anonymous "Mul"
  | .hetero => .str .anonymous "HMul"

private def outParamName : Name := .str .anonymous "outParam"

def MulPin.template (p : MulPin) : SingletonTemplate :=
  match p with
  | .mul => ⟨p.name,p.name.str "mk",1,1,none,fun _ => mulFormer,fun _ => mulCtor⟩
  | .hetero => ⟨p.name,p.name.str "mk",3,3,some outParamName,hmulFormer,hmulCtor⟩

private def MulPin.recType (p : MulPin) : Nat → Nat → VLean.Expr :=
  match p with
  | .mul => mulRecAt
  | .hetero => hmulRecAt

private def MulPin.ctorBody (p : MulPin) : Nat → Nat → VLean.Expr :=
  match p with
  | .mul => mulRhsAt
  | .hetero => hmulRhsAt

private theorem MulPin.raw {pin : MulPin} {prior : List Core.Admission.Declaration} {Γ : Context}
    {b : Block} {m : Member} (history : Admits prior Γ) (one : b.members = [m])
    (key : m.former.name = pin.name) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ c dep, SingletonRaw pin.template prior b m c dep := by
  apply pin.template.raw history one (key.trans (show pin.name = pin.template.name from by cases pin <;> rfl)) new matched
  · cases pin <;> rfl
  · cases pin <;> decide
  · intro k h
    cases pin with
    | mul => contradiction
    | hetero =>
      have r : outParamName = k := Option.some.inj h
      subst k
      decide
  · intro k h
    cases pin with
    | mul => contradiction
    | hetero =>
      have r : outParamName = k := Option.some.inj h
      subst k
      rfl
  · intro f dep; cases pin <;> rfl
  · intro f dep; cases pin <;> rfl

private structure MulShape (pin : MulPin) (b : Block) (m : Member) (c : Constructor) : Prop where
  recName : m.recursor.name = m.former.name.str "rec"
  noRec : b.recursive = false
  large : b.large = true
  indices : m.numIndices = 0
  noK : m.isK = false
  fields : c.numFields = 1
  recType : m.recursor.type = pin.recType m.former.index c.index
  body : c.rhs = pin.ctorBody m.former.index c.index

private theorem mulShapeFromRaw {pin prior b m c dep} (i : SingletonRaw (MulPin.template pin) prior b m c dep)
    {roles : Roles} {Γ Δ : Context}
    (step : FamilyStep roles (Reserved.annotations (canonical prior)) Γ b Δ) (one : b.members = [m]) :
    MulShape pin b m c := by
  cases pin with
  | mul =>
    have plain := mulNonrecursive step one i.ctors i.arity i.params i.formerType i.ctorType
    obtain ⟨a,b,c,d,e,g,h⟩ := mulOfStep step one plain i.ctors i.arity i.params i.formerType i.ctorType
    exact ⟨a,plain,b,c,d,e,g,h⟩
  | hetero =>
    have wrapper : Reserved.annotations (canonical prior) dep = some 1 := by
      unfold Reserved.annotations
      rw [i.dependency outParamName rfl]
      rfl
    have plain := hmulNonrecursive step one i.ctors i.arity i.params wrapper i.formerType i.ctorType
    obtain ⟨a,b,c,d,e,g,h⟩ := hmulOfStep step one plain i.ctors i.arity i.params wrapper i.formerType i.ctorType
    exact ⟨a,plain,b,c,d,e,g,h⟩

private def MulPin.refNames (pin : MulPin) : Names :=
  ⟨fun i => match i with
    | 0 => pin.name
    | 1 => pin.name.str "mk"
    | 2 => pin.name.str "rec"
    | _ => outParamName,
    .num .anonymous⟩

private def MulPin.refCtor (pin : MulPin) : Constructor :=
  ⟨⟨1,pin.name.str "mk",pin.template.constructorType 3 0⟩,1,pin.ctorBody 0 1⟩

private def MulPin.refMember (pin : MulPin) : Member :=
  ⟨⟨0,pin.name,pin.template.formerType 3⟩,0,[pin.refCtor],⟨2,pin.name.str "rec",pin.recType 0 1⟩,false⟩

private def MulPin.refBlock (pin : MulPin) : Block :=
  ⟨pin.template.arity,pin.template.params,[pin.refMember],false,true⟩

private def MulPin.ctorInfo (pin : MulPin) : ConstantInfo :=
  .ctorInfo (pin.refCtor.translate pin.refNames (familyFormals pin.template.arity)) pin.template.params 1 pin.name

private theorem MulPin.checked (pin : MulPin) :
    FamilyReads pin.refBlock pin.refMember pin.refNames environment := by
  constructor
  · cases pin <;> rfl
  · intro j
    have eq : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
    obtain ⟨j,h⟩ := j
    simp only at eq
    subst j
    cases pin <;> rfl
  · cases pin <;> rfl

private theorem MulPin.checkedTable (pin : MulPin) :
    HasStructureTable pin.refNames environment pin.refBlock pin.refMember := by
  intro c eq
  have same : pin.refCtor = c := List.singleton_inj.mp eq
  subst c
  cases pin <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem MulPin.recReads (pin : MulPin) {E : Env} (keep : Keeps environment E) :
    RecReads E.find? (indexedRecursorInfo pin.refBlock pin.refMember pin.refNames) := by
  unfold indexedRecursorInfo
  apply recReads_of_rules
  intro j r hit
  cases j with
  | zero =>
    have same : blockRule pin.refBlock pin.refNames pin.refCtor = r := Option.some.inj hit
    subst r
    have ctor : environment.find? (pin.name.str "mk") = some pin.ctorInfo := by cases pin <;> rfl
    cases pin <;>
      exact ruleReadsB_of_firstReads (keep _ _ ctor) (by decide +kernel)
  | succ k => contradiction

private theorem samePrefix {pin : MulPin} {b m c dep prior} (one : b.members = [m])
    (i : SingletonRaw pin.template prior b m c dep) :
    b.recPrefix = pin.refBlock.recPrefix := by
  simp [Block.recPrefix,Block.constructors,one,i.ctors,i.params,MulPin.refBlock,MulPin.refMember]

private theorem records {pin : MulPin} {b m c dep prior} {n : Names} (one : b.members = [m])
    (i : SingletonRaw pin.template prior b m c dep) (shape : MulShape pin b m c)
    (former : n.constant m.former.index = pin.name) (ctor : n.constant c.index = pin.name.str "mk")
    (recName : n.constant m.recursor.index = pin.name.str "rec")
    (depKey : pin = .hetero → n.constant dep = outParamName) :
    replayFormer b m n = replayFormer pin.refBlock pin.refMember pin.refNames ∧
    ConstantInfo.ctorInfo (c.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index) = pin.ctorInfo ∧
    indexedRecursorInfo b m n = indexedRecursorInfo pin.refBlock pin.refMember pin.refNames := by
  have f : m.former.translate n (familyFormals b.numUniverses) =
      pin.refMember.former.translate pin.refNames (familyFormals pin.template.arity) := by
    unfold Constant.translate
    rw [former,i.arity,i.formerType]
    cases pin <;>
      simp [MulPin.refMember,MulPin.refNames,MulPin.template,mulFormer,hmulFormer,hmulOut,
        term,level,declarationNames,depKey]
  have cval : c.translate n (familyFormals b.numUniverses) =
      pin.refCtor.translate pin.refNames (familyFormals pin.template.arity) := by
    unfold Constant.translate
    rw [ctor,i.arity,i.ctorType]
    cases pin <;>
      simp [MulPin.refCtor,MulPin.refNames,MulPin.template,mulCtor,hmulCtor,hmulOut,
        term,level,declarationNames,former,depKey]
  have lps : b.recFormals = pin.refBlock.recFormals := by
    simp [Block.recFormals,shape.large,i.arity,MulPin.refBlock]
  have recVal : m.recursor.translate n b.recFormals =
      pin.refMember.recursor.translate pin.refNames pin.refBlock.recFormals := by
    unfold Constant.translate
    rw [recName,lps,shape.recType]
    cases pin <;>
      simp [MulPin.refBlock,MulPin.refMember,MulPin.refNames,MulPin.recType,mulRecAt,hmulRecAt,
        ReservedListShape.tySort,ReservedListShape.motT,ReservedListShape.famAt,mulMin,hMot,hMin,hMaj,
        term,level,declarationNames,former,ctor]
  have rule : blockRule b n c = blockRule pin.refBlock pin.refNames pin.refCtor := by
    unfold blockRule
    rw [ctor,shape.fields,lps,shape.body]
    cases pin <;>
      simp [MulPin.refBlock,MulPin.refCtor,MulPin.refNames,MulPin.ctorBody,mulRhsAt,hmulRhsAt,
        ReservedListShape.tySort,ReservedListShape.motT,ReservedListShape.famAt,mulMin,hMot,hMin,
        term,level,declarationNames,former,ctor]
  refine ⟨?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,cval,i.ctors,i.params,shape.noRec,shape.indices,shape.fields,
      MulPin.refBlock,MulPin.refMember,MulPin.refCtor]
  · rw [cval,i.params,shape.fields,former]
    rfl
  · simp [indexedRecursorInfo,samePrefix one i,recVal,shape.indices,shape.noK,i.ctors,rule,MulPin.refMember]

private theorem majors {pin : MulPin} {prior b m c dep} (i : SingletonRaw pin.template prior b m c dep)
    {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m]) (shape : MulShape pin b m c)
    (n : Names) : MajorReplay b m n := by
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
    have h := family.noParams
    rw [i.params] at h
    cases pin <;> contradiction

/-- Reuse authenticated Mul and HMul entries at their actual history slots. -/
theorem replayMul {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m} {pin : MulPin}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs environment) a environment)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (one : b.members = [m]) (key : m.former.name = pin.name)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keep : Keeps environment s.env) (tablesKeep : KeepsTables environment s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (SmallBasis.auxiliaryNames xs environment) b := by
  let n := SmallBasis.auxiliaryNames xs environment
  obtain ⟨c,dep,i⟩ := pin.raw history one key new matched
  have shape := mulShapeFromRaw i step one
  have cn : c.name = pin.name.str "mk" := i.ctorName.trans (by cases pin <;> rfl)
  have rk : m.recursor.name = pin.name.str "rec" := by rw [shape.recName,key]
  have present (e : Entry) (mem : e ∈ b.entries) : (environment.find? e.constant.name).isSome = true := by
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (environment.find? m.former.name).isSome = true
      rw [key]; cases pin <;> rfl
    · have eq : m.ctors[j] = c := by simp [i.ctors]
      change (environment.find? m.ctors[j].name).isSome = true
      rw [eq,cn]; cases pin <;> rfl
    · change (environment.find? m.recursor.name).isSome = true
      rw [rk]; cases pin <;> rfl
  have named := reservedFamilyNames hist suffix step matched environment present
  have fKey : n.constant m.former.index = pin.name := (named _ (formerEntry one)).trans key
  have cMem : c ∈ m.ctors := by simp [i.ctors]
  have cKey : n.constant c.index = pin.name.str "mk" := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp cMem
    have mem := List.mem_append_left b.recursors
      (List.mem_append_right b.formers (ctorEntryAt one hj))
    exact (named _ mem).trans cn
  have rKey : n.constant m.recursor.index = pin.name.str "rec" := (named _ (recEntry one)).trans rk
  have depKey : pin = .hetero → n.constant dep = outParamName := by
    intro eq
    subst pin
    exact historyNamesOnPrefix hist ((List.suffix_cons _ _).trans suffix) _
      (i.dependency outParamName rfl) (List.mem_append_left _ (by decide))
  obtain ⟨fInfo,cInfo,rInfo⟩ := records one i shape fKey cKey rKey depKey
  have refCtor := pin.checked.ctors ⟨0,by simp [MulPin.refMember]⟩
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
    · have live : (environment.find? pin.name).isSome = true :=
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
    (majors i step one shape n) pinned
  intro F preserved
  rw [rInfo]
  exact pin.recReads (fun k ci hit => preserved k ci (keep _ _ hit))

end VLean.TermAdmission.NatShiftLeftPrelude
