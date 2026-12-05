import Proof.CoreSoundness.DataModel
import Proof.CoreSoundness.EtaWitness
import ConLeche.Model.BasisQuot

set_option autoImplicit false
namespace VLean.CoreSoundness.SharedWitnessModel
open ConLeche ConLeche.Model

def withEta : Env :=
  DataWitness.target.pushDelta EtaWitness.target.consts.reverse EtaWitness.target.tables

attribute [local cbv_eval] Std.HashMap.isEmpty_insert ConLeche.whnfCore_unfold ConLeche.whnf_unfold
  ConLeche.inferTypeCore_unfold ConLeche.inferTypeIO_unfold ConLeche.isDefEqCore_unfold

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2500000 in
set_option maxHeartbeats 3200000 in
private theorem etaAccepted :
    checkDecl .verified (pureOps .verified) [] DataWitness.target EtaWitness.block = .ok withEta := by
  cbv

def withQuot := withEta.consC quotA
def withMk := withQuot.consC quotMkA
def withLift := withMk.consC quotLiftA
def target := withLift.consC quotIndA

theorem modeled (V : Type _) [SetTheory V] : Nonempty (EnvModel V target) := by
  have inv := declStepS_check (indTier (V := V)) (DataWitness.folded V) etaAccepted
  obtain ⟨⟨m, _⟩, _, _⟩ := inv
  obtain ⟨q,_,_⟩ := declQuot consTransport (k := .type) m rfl rfl
  obtain ⟨mk,_,_⟩ := declQuot consTransport (k := .ctor) q rfl rfl
  obtain ⟨lift,_,_⟩ := declQuot consTransport (k := .lift) mk rfl rfl
  obtain ⟨ind,_,_⟩ := declQuot consTransport (k := .ind) lift rfl rfl
  exact ⟨ind⟩

end VLean.CoreSoundness.SharedWitnessModel
