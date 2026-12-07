import Proof.Families.NestedRoseNamingObstruction
import Proof.TermAdmission.NestedHistoryNames
import ConLeche.Semantics.Bridge.Sound

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.HistoryNames
open Core.Admission CoreSoundness
open ConLeche (BlockShape CheckM ConstantInfo Env checkDecl pureOps readBlock)

def chosen : Names := VLean.TermAdmission.historyNames (.nested block :: history) []

def prefixEnv : Env := NamingObstruction.prefixEnvAt chosen

def records : List ConstantInfo := NestedPublicBridge.records block chosen

def result : CheckM Env :=
  checkDecl .verified (pureOps .verified) [] prefixEnv (.indDecl records 0)

def installed : Env := result.toOption.getD .empty

open ConLeche in
attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 8000000

theorem namesMatch :
    chosen.constant 6 = (chosen.constant 4).str "rec" ∧
      chosen.constant 7 = (chosen.constant 4).str "rec_1" := ⟨by cbv,by cbv⟩

/-- The repaired common allocation works for the concrete Rose step.
The prefix consists of the earlier list records under the same allocation.
This tests the complete checker entry point, including its iota readback. -/
theorem checked : result = .ok installed := by cbv

theorem admittedAndInstalled :
    Admits (.nested block :: history) after ∧
    NestedPublicBridge.PublicInstallation block chosen prefixEnv := by
  refine ⟨PublicTyping.reaches,?_⟩
  change ∃ shape E, readBlock 0 records = .ok shape ∧ ConLeche.Semantics.BlockRun prefixEnv records shape E
  have run := (ConLeche.Semantics.checkDeclRun_ofEnvFactsK checked).2
  change ConLeche.Semantics.DeclIndRunDispatchK prefixEnv records 0 installed at run
  unfold ConLeche.Semantics.DeclIndRunDispatchK at run
  cases he : readBlock 0 records with
  | error =>
    have impossible : False := by simpa only [he] using run
    exact impossible.elim
  | ok p => exact ⟨p,installed,rfl,by simpa only [he] using run⟩

end VLean.FamilySoundness.NestedRose.HistoryNames
