import Proof.Families.NestedRosePublicTyping
import Proof.Families.NestedPublicRunObstruction

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.NamingObstruction
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (BlockPass BlockShape CheckM ConstantInfo Env MemberShape TargetMajor
  ClassCtor pureOps readBlock checkBlockPass reduceMembers blockIsRec mkFEnv consBlockCtors
  checkBlockRec blockNestedBit)

/-- The former numerical fallback for this unprotected two-step history.
The rule itself still carries the declared names `Rose.rec` and `Rose.rec_1`. -/
def internal : Names := ⟨fun i => .num .anonymous (1+i), .num .anonymous⟩

def listInputAt (n : Names) : List ConstantInfo :=
  let b := Example.ListFamily.blockAt listName
  let m := Example.ListFamily.memberAt listName
  let head := n.constant 0
  [.indInfo (m.former.translate n (familyFormals 1)) {},
    .ctorInfo ((Example.ListFamily.nilCtorAt listName).toConstant.translate n (familyFormals 1)) 1 0 head,
    .ctorInfo ((Example.ListFamily.consCtorAt listName).toConstant.translate n (familyFormals 1)) 1 2 head,
    .recInfo (m.recursor.translate n b.recFormals) b.recPrefix b.recPrefix m.isK
      (m.ctors.map (blockRule b n))]

/-- Store the renaming of the earlier list's four public records. This is
not a claim that the executable checker rechecks numerically named blocks. -/
def prefixEnvAt (n : Names) : Env :=
  let d := ConLeche.Declaration.indDecl (listInputAt n) 1
  Env.empty.pushDelta (ConLeche.declConstants d) (ConLeche.declTables d)

def prefixEnv : Env := prefixEnvAt internal

def input : List ConstantInfo := NestedPublicBridge.records block internal

def shape : BlockShape := (readBlock 0 input).toOption.getD default

def reduced : CheckM (List MemberShape) := reduceMembers (pureOps .verified) prefixEnv shape.nP shape.members

def members : List MemberShape := reduced.toOption.getD []

def pass : CheckM (BlockPass Env) :=
  let p := { shape with members }
  checkBlockPass (pureOps .verified) prefixEnv p (blockIsRec p)

def result : BlockPass Env := pass.toOption.getD {
  env₁ := .empty, p := default, kinds := [], params := [],
  rd := default, cls := [], tbl := #[] }

def ctorEnv : Env := consBlockCtors result.p.nP result.p.ctorGroups result.env₁

def selection : CheckM (List TargetMajor) :=
  ConLeche.classesNfs (pureOps .verified) ctorEnv result.p (result.p.formers.map (·.type))
    result.tbl.toList result.cls

def selected : List TargetMajor := selection.toOption.getD []

def ctorRead : CheckM (List (List ClassCtor)) :=
  ConLeche.classesCtors (pureOps .verified) ctorEnv result.p (result.p.formers.map (·.type))
    result.rd selected 0 selected

def nameError : ConLeche.CheckError :=
  .invalid ("target rec: the block's recursor names are not the generated ones " ++ "(one T.rec per member)")

open ConLeche in
attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 8000000

theorem numericRecursorNames : internal.constant 6 = .num .anonymous 7 ∧
    internal.constant 7 = .num .anonymous 8 := ⟨by cbv,by cbv⟩

theorem shapeRead : readBlock 0 input = .ok shape := by cbv

theorem reductionSucceeds : reduced = .ok members := by cbv

theorem passSucceeds : pass = .ok result := by cbv

theorem selectsClasses : selection = .ok selected := by cbv

theorem selectedConstructors :
    selected.map (fun cls => cls.ctors.map (·.1.name)) =
      [[internal.constant 5], [internal.constant 1,internal.constant 2]] := by cbv

theorem readsConstructors : ctorRead = .ok (ctorRead.toOption.getD []) := by cbv

theorem agreement : NestedPublicBridge.BlockClassAgreement prefixEnv 0 input := by
  intro p ms q hp hm hq
  have eq := Except.ok.inj (hp.symm.trans shapeRead)
  subst p
  have eq := Except.ok.inj (hm.symm.trans reductionSucceeds)
  subst ms
  have eq := Except.ok.inj (hq.symm.trans passSucceeds)
  subst q
  exact VLean.Families.NestedClassAgreement.classAgreement_of_ctors selectsClasses readsConstructors

theorem rejectsNames : checkBlockRec (m := CheckM) (pureOps .verified)
    ctorEnv result.p (blockNestedBit result.p result.kinds) result.params
    result.tbl.toList result.rd result.cls input = .error nameError := by cbv

theorem noInternalInstallation : ¬NestedPublicBridge.PublicInstallation block internal prefixEnv := by
  rintro ⟨p,after,hp,run⟩
  have eq := Except.ok.inj (hp.symm.trans shapeRead)
  subst p
  exact VLean.Families.NestedPublicRun.noRunOfRecursorError reductionSucceeds passSucceeds rejectsNames ⟨after,run⟩

/-- Replacing the list prefix by a model-backed environment cannot fix the
pin. Reducing the formers preserves their names and never changes the
recursor records. -/
theorem noInternalInstallationAt (env : Env) :
    ¬NestedPublicBridge.PublicInstallation block internal env := by
  rintro ⟨p,installed,hread,run⟩
  have eq := Except.ok.inj (hread.symm.trans shapeRead)
  subst p
  obtain ⟨ms,hreduce,_,_,hrun⟩ := run
  obtain ⟨_,_,_,isRec,ei,pi,_,ctx,_,rd,classes,kinds,_,_,st,_,out,_,
    hinds,_,_,_,_,_,_,_,hrec,_,_,_,_,_⟩ := hrun
  obtain ⟨_,_,_,s,_,_,rfl,_,_,_,_⟩ := ConLeche.checkBlockInds_shape hinds
  have declared : ∀ m ∈ shape.members, m.declared = m.cvT := by
    intro m hm
    rw [show shape.members = [shape.members[0]?.getD default] by cbv] at hm
    rw [List.mem_singleton.mp hm]
    cbv
  have nm := (ConLeche.reduceMembers_inv declared hreduce).2.2.1
  obtain ⟨recRun⟩ := ConLeche.genRecCheck_run hrec
  have pin := (ConLeche.targetRecPins_inv recRun.pins).nameSet
  simp only [ConLeche.blockRecNameSetOk,
    ConLeche.BlockShape.withSort_recs,ConLeche.BlockShape.withSort_members,
    ConLeche.BlockShape.k,Bool.and_eq_true] at pin
  have wanted : (internal.constant 4).str "rec" ∈ ms.map (fun m => m.cvT.name.str "rec") := by
    have same := congrArg (List.map fun n : ConLeche.Name => n.str "rec") nm
    simp only [List.map_map,Function.comp_def] at same
    rw [same]
    cbv
    exact .head _
  have present := List.contains_iff_mem.mp (List.all_eq_true.mp pin.1.2 _ wanted)
  obtain ⟨rc,hrc,found⟩ := List.mem_map.mp present
  have before := (List.mem_filter.mp hrc).1
  have allNumeric : ∀ r ∈ shape.recs,
      r.cvR.name = .num .anonymous 7 ∨ r.cvR.name = .num .anonymous 8 := by
    intro r hr
    rw [show shape.recs = [shape.recs[0]?.getD default, shape.recs[1]?.getD default] by cbv] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · left; cbv
    · rw [List.mem_singleton.mp hr]; right; cbv
  have unequal : (internal.constant 4).str "rec" ≠ .num .anonymous 7 ∧
      (internal.constant 4).str "rec" ≠ .num .anonymous 8 := by
    constructor <;> intro h <;> cases h
  rcases allNumeric rc before with hn | hn
  · exact unequal.1 (found.symm.trans hn)
  · exact unequal.2 (found.symm.trans hn)

/-- The raw step works under the public names and passes K.53′ under the
internal names at the explicit list prefix. Its internal stream nevertheless
has no public installation at any prefix. -/
theorem obstruction : Core.Admission.Admits (.nested block :: history) after ∧
    NestedPublicBridge.PublicInstallation block names listEnv ∧
    NestedPublicBridge.BlockClassAgreement prefixEnv 0 input ∧
    (∀ env, ¬ NestedPublicBridge.PublicInstallation block internal env) :=
  ⟨PublicTyping.reaches,publicInstallation,agreement,noInternalInstallationAt⟩

/-- Concrete repair: keep every prefix name and the new former and constructor
names. Only the two new recursor indices need different representatives. -/
def suffixNames : Names :=
  { internal with constant := fun i =>
      if i = 6 then (internal.constant 4).str "rec"
      else if i = 7 then (internal.constant 4).str "rec_1"
      else internal.constant i }

theorem suffixNamesKeepPrefix (i : Nat) (old : i < 4) :
    suffixNames.constant i = internal.constant i := by
  have h₆ : i ≠ 6 := by omega
  have h₇ : i ≠ 7 := by omega
  simp [suffixNames,h₆,h₇]

def suffixInput : List ConstantInfo := NestedPublicBridge.records block suffixNames

def suffixShape : BlockShape := (readBlock 0 suffixInput).toOption.getD default

def suffixCheck : CheckM Env :=
  ConLeche.checkBlock (m := CheckM) (pureOps .verified) prefixEnv suffixInput suffixShape

theorem suffixInstallation : NestedPublicBridge.PublicInstallation block suffixNames prefixEnv := by
  have checked : suffixCheck = .ok (suffixCheck.toOption.getD .empty) := by cbv
  refine ⟨suffixShape, suffixCheck.toOption.getD .empty, by cbv, ?_⟩
  apply ConLeche.Semantics.blockRun_of _ checked
  intro m hm
  rw [show suffixShape.members = [suffixShape.members[0]?.getD default] by cbv] at hm
  rw [List.mem_singleton.mp hm]
  cbv

end VLean.FamilySoundness.NestedRose.NamingObstruction
