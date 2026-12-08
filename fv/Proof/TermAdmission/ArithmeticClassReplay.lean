import Proof.TermAdmission.StructuralFamilyReplay
import Proof.TermAdmission.SingletonIdentity

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open SmallBasis (FamilyReads replayFormer replayShape)
open StructuralShape

/- The arithmetic typeclasses have only two shapes, independently of
their spelling. The same source readback also works for HPow. -/
inductive ArithmeticClassPin where
  | mul | add | sub | div | mod
  | hmul | hadd | hsub | hdiv | hmod | hpow
  deriving DecidableEq

def ArithmeticClassPin.name : ArithmeticClassPin → Name
  | .mul => .str .anonymous "Mul"
  | .add => .str .anonymous "Add"
  | .sub => .str .anonymous "Sub"
  | .div => .str .anonymous "Div"
  | .mod => .str .anonymous "Mod"
  | .hmul => .str .anonymous "HMul"
  | .hadd => .str .anonymous "HAdd"
  | .hsub => .str .anonymous "HSub"
  | .hdiv => .str .anonymous "HDiv"
  | .hmod => .str .anonymous "HMod"
  | .hpow => .str .anonymous "HPow"

def ArithmeticClassPin.heterogeneous : ArithmeticClassPin → Bool
  | .mul | .add | .sub | .div | .mod => false
  | .hmul | .hadd | .hsub | .hdiv | .hmod | .hpow => true

private def outParamName : Name := .str .anonymous "outParam"

def ArithmeticClassPin.template (p : ArithmeticClassPin) : SingletonTemplate :=
  if p.heterogeneous then
    ⟨p.name,p.name.str "mk",3,3,some outParamName,hmulFormer,hmulCtor⟩
  else
    ⟨p.name,p.name.str "mk",1,1,none,fun _ => mulFormer,fun _ => mulCtor⟩

private def ArithmeticClassPin.recType (p : ArithmeticClassPin) : Nat → Nat → VLean.Expr :=
  if p.heterogeneous then hmulRecAt else mulRecAt

private def ArithmeticClassPin.ctorBody (p : ArithmeticClassPin) : Nat → Nat → VLean.Expr :=
  if p.heterogeneous then hmulRhsAt else mulRhsAt

private theorem ArithmeticClassPin.raw {pin : ArithmeticClassPin} {prior : List Core.Admission.Declaration} {Γ : Context}
    {b : Block} {m : Member} (history : Admits prior Γ) (one : b.members = [m])
    (key : m.former.name = pin.name) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ c dep, SingletonRaw pin.template prior b m c dep := by
  apply pin.template.raw history one (key.trans (show pin.name = pin.template.name from by cases pin <;> rfl)) new matched
  · cases pin <;> rfl
  · cases pin <;> decide
  · intro k h
    cases pin
    all_goals first
    | contradiction
    | have r : outParamName = k := Option.some.inj h
      subst k
      decide
  · intro k h
    cases pin
    all_goals first
    | contradiction
    | have r : outParamName = k := Option.some.inj h
      subst k
      rfl
  · intro f dep; cases pin <;> rfl
  · intro f dep; cases pin <;> rfl

private structure ArithmeticClassShape (pin : ArithmeticClassPin) (b : Block) (m : Member) (c : Constructor) : Prop where
  recName : m.recursor.name = m.former.name.str "rec"
  noRec : b.recursive = false
  large : b.large = true
  indices : m.numIndices = 0
  noK : m.isK = false
  fields : c.numFields = 1
  recType : m.recursor.type = pin.recType m.former.index c.index
  body : c.rhs = pin.ctorBody m.former.index c.index

private theorem classShapeFromRaw {pin prior b m c dep} (i : SingletonRaw (ArithmeticClassPin.template pin) prior b m c dep)
    {roles : Roles} {Γ Δ : Context}
    (step : FamilyStep roles (Reserved.annotations (canonical prior)) Γ b Δ) (one : b.members = [m]) :
    ArithmeticClassShape pin b m c := by
  cases pin
  all_goals first
  | have plain := mulNonrecursive step one i.ctors i.arity i.params i.formerType i.ctorType
    obtain ⟨a,b,c,d,e,g,h⟩ := mulOfStep step one plain i.ctors i.arity i.params i.formerType i.ctorType
    exact ⟨a,plain,b,c,d,e,g,h⟩
  | have wrapper : Reserved.annotations (canonical prior) dep = some 1 := by
      unfold Reserved.annotations
      rw [i.dependency outParamName rfl]
      rfl
    have plain := hmulNonrecursive step one i.ctors i.arity i.params wrapper i.formerType i.ctorType
    obtain ⟨a,b,c,d,e,g,h⟩ := hmulOfStep step one plain i.ctors i.arity i.params wrapper i.formerType i.ctorType
    exact ⟨a,plain,b,c,d,e,g,h⟩

def ArithmeticClassPin.refNames (pin : ArithmeticClassPin) : Names :=
  ⟨fun i => match i with
    | 0 => pin.name
    | 1 => pin.name.str "mk"
    | 2 => pin.name.str "rec"
    | _ => outParamName,
    .num .anonymous⟩

def ArithmeticClassPin.refCtor (pin : ArithmeticClassPin) : Constructor :=
  ⟨⟨1,pin.name.str "mk",pin.template.constructorType 3 0⟩,1,pin.ctorBody 0 1⟩

def ArithmeticClassPin.refMember (pin : ArithmeticClassPin) : Member :=
  ⟨⟨0,pin.name,pin.template.formerType 3⟩,0,[pin.refCtor],⟨2,pin.name.str "rec",pin.recType 0 1⟩,false⟩

def ArithmeticClassPin.refBlock (pin : ArithmeticClassPin) : Block :=
  ⟨pin.template.arity,pin.template.params,[pin.refMember],false,true⟩

def ArithmeticClassPin.ctorInfo (pin : ArithmeticClassPin) : ConstantInfo :=
  .ctorInfo (pin.refCtor.translate pin.refNames (familyFormals pin.template.arity)) pin.template.params 1 pin.name

/-- The modeled prelude contains exactly the compiler-generated
records and projection table of this class. -/
structure ArithmeticClassPin.Reads (pin : ArithmeticClassPin) (E : Env) : Prop where
  family : FamilyReads pin.refBlock pin.refMember pin.refNames E
  structureTable : HasStructureTable pin.refNames E pin.refBlock pin.refMember

theorem ArithmeticClassPin.Reads.extend {pin : ArithmeticClassPin} {E F : Env}
    (read : pin.Reads E) (keep : Keeps E F) (tables : KeepsTables E F) : pin.Reads F := by
  refine ⟨⟨keep _ _ read.family.former,fun j => keep _ _ (read.family.ctors j),
    keep _ _ read.family.recursor⟩,?_⟩
  intro c cs
  obtain ⟨tbl,stored,rest⟩ := read.structureTable c cs
  have hit := Option.isSome_iff_exists.mpr ⟨_,read.family.former⟩
  exact ⟨tbl,(tables _ hit).trans stored,rest⟩

theorem ArithmeticClassPin.Reads.ctor {pin : ArithmeticClassPin} {E : Env} (read : pin.Reads E) :
    E.find? (pin.name.str "mk") = some pin.ctorInfo := by
  cases pin <;> exact read.family.ctors ⟨0,by decide⟩

/-- Test the finite records used by the readback lemma. This does not
run a model checker or compare only a constant name. -/
def ArithmeticClassPin.readsOK (pin : ArithmeticClassPin) (E : Env) : Bool :=
  (E.find? pin.name == some (replayFormer pin.refBlock pin.refMember pin.refNames)) &&
  (E.find? (pin.name.str "mk") == some pin.ctorInfo) &&
  (E.find? (pin.name.str "rec") == some (indexedRecursorInfo pin.refBlock pin.refMember pin.refNames)) &&
  match E.findTable? pin.name with
  | none => false
  | some t =>
    t.structName == pin.name && t.ctor == pin.name.str "mk" &&
    t.numParams == pin.template.params && t.numFields == 1 &&
    t.levelParams == familyFormals pin.template.arity &&
    structProjBodies t.structName t.numParams t.numFields pin.ctorInfo.type == some t.bodies

theorem ArithmeticClassPin.reads_of_OK {pin : ArithmeticClassPin} {E : Env}
    (ok : pin.readsOK E = true) : pin.Reads E := by
  obtain ⟨⟨⟨former,ctor⟩,recursor⟩,tbl⟩ :=
    by simpa only [ArithmeticClassPin.readsOK,Bool.and_eq_true,beq_iff_eq] using ok
  constructor
  · constructor
    · exact former
    · intro j
      have eq : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
      obtain ⟨j,h⟩ := j
      simp only at eq
      subst j
      cases pin <;> exact ctor
    · exact recursor
  · intro c h
    have same : pin.refCtor = c := List.singleton_inj.mp h
    subst c
    cases hit : E.findTable? pin.name with
    | none => rw [hit] at tbl; contradiction
    | some t =>
      rw [hit] at tbl
      have ht : t.structName = pin.name ∧ t.ctor = pin.name.str "mk" ∧
          t.numParams = pin.template.params ∧ t.numFields = 1 ∧
          t.levelParams = familyFormals pin.template.arity ∧
          structProjBodies t.structName t.numParams t.numFields pin.ctorInfo.type = some t.bodies :=
        by simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using tbl
      exact ⟨t,hit,ht⟩

private theorem ArithmeticClassPin.recReads (pin : ArithmeticClassPin) {E F : Env}
    (read : pin.Reads E) (keep : Keeps E F) :
    RecReads F.find? (indexedRecursorInfo pin.refBlock pin.refMember pin.refNames) := by
  unfold indexedRecursorInfo
  apply recReads_of_rules
  intro j r hit
  cases j with
  | zero =>
    have same : blockRule pin.refBlock pin.refNames pin.refCtor = r := Option.some.inj hit
    subst r
    have ctor : E.find? (pin.name.str "mk") = some pin.ctorInfo :=
      read.ctor
    cases pin <;> exact ruleReadsB_of_firstReads (keep _ _ ctor) (by decide +kernel)
  | succ k => contradiction

private theorem samePrefix {pin : ArithmeticClassPin} {b m c dep prior} (one : b.members = [m])
    (i : SingletonRaw pin.template prior b m c dep) :
    b.recPrefix = pin.refBlock.recPrefix := by
  simp [Block.recPrefix,Block.constructors,one,i.ctors,i.params,ArithmeticClassPin.refBlock,ArithmeticClassPin.refMember]

private theorem records {pin : ArithmeticClassPin} {b m c dep prior} {n : Names} (one : b.members = [m])
    (i : SingletonRaw pin.template prior b m c dep) (shape : ArithmeticClassShape pin b m c)
    (former : n.constant m.former.index = pin.name) (ctor : n.constant c.index = pin.name.str "mk")
    (recName : n.constant m.recursor.index = pin.name.str "rec")
    (depKey : pin.heterogeneous = true → n.constant dep = outParamName) :
    replayFormer b m n = replayFormer pin.refBlock pin.refMember pin.refNames ∧
    ConstantInfo.ctorInfo (c.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index) = pin.ctorInfo ∧
    indexedRecursorInfo b m n = indexedRecursorInfo pin.refBlock pin.refMember pin.refNames := by
  have f : m.former.translate n (familyFormals b.numUniverses) =
      pin.refMember.former.translate pin.refNames (familyFormals pin.template.arity) := by
    unfold Constant.translate
    rw [former,i.arity,i.formerType]
    cases pin <;>
      simp [ArithmeticClassPin.refMember,ArithmeticClassPin.refNames,ArithmeticClassPin.template,ArithmeticClassPin.heterogeneous,mulFormer,hmulFormer,hmulOut,
        term,level,declarationNames] <;> exact depKey rfl
  have cval : c.translate n (familyFormals b.numUniverses) =
      pin.refCtor.translate pin.refNames (familyFormals pin.template.arity) := by
    unfold Constant.translate
    rw [ctor,i.arity,i.ctorType]
    cases pin <;>
      simp [ArithmeticClassPin.refCtor,ArithmeticClassPin.refNames,ArithmeticClassPin.template,ArithmeticClassPin.heterogeneous,mulCtor,hmulCtor,hmulOut,
        term,level,declarationNames,former] <;> exact depKey rfl
  have lps : b.recFormals = pin.refBlock.recFormals := by
    simp [Block.recFormals,shape.large,i.arity,ArithmeticClassPin.refBlock]
  have recVal : m.recursor.translate n b.recFormals =
      pin.refMember.recursor.translate pin.refNames pin.refBlock.recFormals := by
    unfold Constant.translate
    rw [recName,lps,shape.recType]
    cases pin <;>
      simp [ArithmeticClassPin.refBlock,ArithmeticClassPin.refMember,ArithmeticClassPin.refNames,ArithmeticClassPin.recType,ArithmeticClassPin.heterogeneous,mulRecAt,hmulRecAt,
        ReservedListShape.tySort,ReservedListShape.motT,ReservedListShape.famAt,mulMin,hMot,hMin,hMaj,
        term,level,declarationNames,former,ctor]
  have rule : blockRule b n c = blockRule pin.refBlock pin.refNames pin.refCtor := by
    unfold blockRule
    rw [ctor,shape.fields,lps,shape.body]
    cases pin <;>
      simp [ArithmeticClassPin.refBlock,ArithmeticClassPin.refCtor,ArithmeticClassPin.refNames,ArithmeticClassPin.ctorBody,ArithmeticClassPin.heterogeneous,mulRhsAt,hmulRhsAt,
        ReservedListShape.tySort,ReservedListShape.motT,ReservedListShape.famAt,mulMin,hMot,hMin,
        term,level,declarationNames,former,ctor]
  refine ⟨?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      f,cval,i.ctors,i.params,shape.noRec,shape.indices,shape.fields,
      ArithmeticClassPin.refBlock,ArithmeticClassPin.refMember,ArithmeticClassPin.refCtor]
  · rw [cval,i.params,shape.fields,former]
    rfl
  · simp [indexedRecursorInfo,samePrefix one i,recVal,shape.indices,shape.noK,i.ctors,rule,ArithmeticClassPin.refMember]

private theorem majors {pin : ArithmeticClassPin} {prior b m c dep} (i : SingletonRaw pin.template prior b m c dep)
    {roles : Roles} {ann : Nat → Option Nat} {Γ Δ : Context}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m]) (shape : ArithmeticClassShape pin b m c)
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

/-- Replay an authenticated arithmetic typeclass at its real history slots. -/
theorem replayArithmeticClass {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m} {pin : ArithmeticClassPin}
    {environment : Env} (read : pin.Reads environment)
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
  have shape := classShapeFromRaw i step one
  have cn : c.name = pin.name.str "mk" := i.ctorName.trans (by cases pin <;> rfl)
  have rk : m.recursor.name = pin.name.str "rec" := by rw [shape.recName,key]
  have present (e : Entry) (mem : e ∈ b.entries) : (environment.find? e.constant.name).isSome = true := by
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (environment.find? m.former.name).isSome = true
      rw [key]; exact Option.isSome_iff_exists.mpr ⟨_,read.family.former⟩
    · have eq : m.ctors[j] = c := by simp [i.ctors]
      change (environment.find? m.ctors[j].name).isSome = true
      rw [eq,cn]
      exact Option.isSome_iff_exists.mpr ⟨_,read.ctor⟩
    · change (environment.find? m.recursor.name).isSome = true
      rw [rk]; exact Option.isSome_iff_exists.mpr ⟨_,read.family.recursor⟩
  have named := reservedFamilyNames hist suffix step matched environment present
  have fKey : n.constant m.former.index = pin.name := (named _ (formerEntry one)).trans key
  have cMem : c ∈ m.ctors := by simp [i.ctors]
  have cKey : n.constant c.index = pin.name.str "mk" := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp cMem
    have mem := List.mem_append_left b.recursors
      (List.mem_append_right b.formers (ctorEntryAt one hj))
    exact (named _ mem).trans cn
  have rKey : n.constant m.recursor.index = pin.name.str "rec" := (named _ (recEntry one)).trans rk
  have depKey : pin.heterogeneous = true → n.constant dep = outParamName := by
    intro eq
    have isDep : pin.template.dependency = some outParamName := by simp [ArithmeticClassPin.template,eq]
    exact historyNamesOnPrefix hist ((List.suffix_cons _ _).trans suffix) _
      (i.dependency outParamName isDep) (List.mem_append_left _ (by decide))
  obtain ⟨fInfo,cInfo,rInfo⟩ := records one i shape fKey cKey rKey depKey
  have refCtor := read.family.ctors ⟨0,by simp [ArithmeticClassPin.refMember]⟩
  have reads : FamilyReads b m n s.env := by
    constructor
    · rw [fKey,fInfo]
      exact keep _ _ read.family.former
    · intro j
      have eq : m.ctors[j] = c := by simp [i.ctors]
      rw [eq,cKey,cInfo]
      exact keep _ _ refCtor
    · rw [rKey,rInfo]
      exact keep _ _ read.family.recursor
  have cv := (ConstantInfo.ctorInfo.inj (show _ = ConstantInfo.ctorInfo _ _ _ _ from cInfo)).1
  have tbl : HasStructureTable n s.env b m := by
    intro d ds
    have eq : c = d := List.singleton_inj.mp (i.ctors.symm.trans ds)
    subst d
    obtain ⟨table,t,si,ct,pr,fi,lp,body⟩ := read.structureTable pin.refCtor rfl
    refine ⟨table,?_,si.trans fKey.symm,ct.trans cKey.symm,pr.trans i.params.symm,
      fi.trans shape.fields.symm,lp.trans (congrArg familyFormals i.arity).symm,?_⟩
    · have live : (environment.find? pin.name).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨_,read.family.former⟩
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
  exact pin.recReads read (fun k ci hit => preserved k ci (keep _ _ hit))

end VLean.TermAdmission
