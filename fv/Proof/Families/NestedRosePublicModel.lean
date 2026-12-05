import Spec.FamilySoundness.NestedRoseDraft
import Proof.Families.SingleBlock
import Proof.Families.ListExample
import ConLeche.Model.IndTier

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model ConLeche.Sem

def names : Names :=
  ⟨fun i => [listName,listName.str "nil",listName.str "cons",listName.str "rec",
    roseName,roseName.str "node",roseName.str "rec",roseName.str "rec_1"].getD i .anonymous,
    fun _ => .anonymous⟩

def listRecords : List ConLeche.ConstantInfo :=
  let b := Example.ListFamily.blockAt listName
  let m := Example.ListFamily.memberAt listName
  [.indInfo (m.former.translate names (familyFormals 1)) {},
    .ctorInfo ((Example.ListFamily.nilCtorAt listName).toConstant.translate names (familyFormals 1)) 1 0 listName,
    .ctorInfo ((Example.ListFamily.consCtorAt listName).toConstant.translate names (familyFormals 1)) 1 2 listName,
    .recInfo (m.recursor.translate names b.recFormals) b.recPrefix b.recPrefix m.isK
      (m.ctors.map (blockRule b names))]

/-- These names and terms are the translation of the actual public witness
record. The checked install computes the specialized firing data. -/
def roseRecords : List ConLeche.ConstantInfo :=
  let b := block.original
  let lps := b.recFormals
  let r (rec : RecursorRecord) : ConLeche.ConstantInfo :=
    .recInfo (rec.constant.translate names lps)
      (block.recPrefix+rec.numIndices) block.recPrefix false
      (rec.rules.map fun row =>
        ⟨names.constant row.ctor,row.numFields,.plain,term (declarationNames names lps) id row.rhs⟩)
  [.indInfo ((⟨4,roseName,.sort one⟩ : Constant).translate names []) {},
    .ctorInfo ((⟨5,roseName.str "node",.pi children rose⟩ : Constant).translate names []) 0 1 roseName] ++
    block.recursors.map r

open ConLeche in
def checkList : Except CheckError Env :=
  checkDeclsPure .verified (pureOps .verified) [] [.indDecl listRecords 1]

def listEnv : ConLeche.Env := checkList.toOption.getD .empty

def roseShape : ConLeche.BlockShape := (ConLeche.readBlock 0 roseRecords).toOption.getD default

open ConLeche in
def checkRose : Except CheckError Env :=
  checkBlock (pureOps .verified) listEnv roseRecords roseShape

def roseEnv : ConLeche.Env := checkRose.toOption.getD .empty

open ConLeche in
attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 5000000 in
theorem listChecked : checkList = .ok listEnv := by cbv

set_option maxRecDepth 10000 in
theorem roseRead : ConLeche.readBlock 0 roseRecords = .ok roseShape := by cbv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 5000000 in
theorem roseChecked : checkRose = .ok roseEnv := by cbv

theorem publicRun : ConLeche.Semantics.BlockRun listEnv roseRecords roseShape roseEnv := by
  apply ConLeche.Semantics.blockRun_of _ roseChecked
  intro m hm
  change m ∈ [_] at hm
  obtain rfl := List.mem_singleton.mp hm
  rfl

theorem extendingModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (m : EnvModel V listEnv) (m' : EnvModel V roseEnv),
      ConLeche.Semantics.BlockRun listEnv roseRecords roseShape roseEnv ∧
      AgreeOn listEnv m.M m'.M ∧ LfpCover m' [] ∧ NatFacts roseEnv := by
  have inv := checkDeclsPure_inv (indTier (V := V)) listChecked
  obtain ⟨m, hm⟩ := inv.model
  obtain ⟨m', ha, hc, hnat⟩ := (indTier (V := V)).install m.normalize
    m.normalize_offBase (hm.ofLfpBlocks m.normalize_lfpBlocks) inv.nat roseRead
    (by intro c h; simp only [roseRecords, block, PublicBlock.recursors, List.map, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> decide)
    publicRun (ConLeche.Semantics.blockRun_envWF m.wf publicRun)
  exact ⟨m.normalize, m', publicRun, ha, hc, hnat⟩

end VLean.FamilySoundness.NestedRose
