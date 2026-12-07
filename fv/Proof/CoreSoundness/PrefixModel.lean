import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.WitnessData.Basics
import ConLeche.Model.Fold
import ConLeche.Model.Inductives.BlockFormers

set_option autoImplicit false
namespace VLean.CoreSoundness.PrefixModel
open VLean.Core ConLeche.Model
open ConLeche (Env ConstantVal Name BlockShape MemberShape)

def source (nat : Bool) : Environment := { Examples.natEnv with
  natAddress := fun c => nat && c == 0
  stringAddress := fun c => if !nat && c == 0 then some .stringType else none }
def names (name : Name) : Names := ⟨fun _ => name,fun i => .num .anonymous i⟩

theorem agrees {env : Env} (nat : Bool) {caps : ConLeche.IndCaps}
    (found : env.find? (if nat then ConLeche.natName else ConLeche.stringName) =
      some (.indInfo ⟨if nat then ConLeche.natName else ConLeche.stringName,[],.sort (.succ .zero)⟩ caps)) :
    CoreSoundness.Agreements (source nat) RecursorRows.emptyDeclarations
      (names (if nat then ConLeche.natName else ConLeche.stringName)) env := by
  apply emptyAgreement (s := source nat) _ (fun _ _ _ _ h => h.elim) (fun _ => rfl)
  constructor
  · intro _ _ _ k cls lo _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · rintro _ _ _ pin ⟨rfl,_⟩
    cases nat <;> first | rfl | cases pin
  · rintro _ _ _ pin ⟨addr,rfl,_⟩
    cases nat <;> cases addr <;> rfl
  · rintro _ _ _ addr ⟨rfl,_⟩
    cases nat <;> first | rfl | cases addr
  · rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨_,found,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; cases h

def natTarget := Env.empty.consC ConLeche.natI
def natModel (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V natTarget) :=
  ⟨EnvModel.consNat consTransport EnvModel.empty rfl rfl⟩

private def cv : ConstantVal := ⟨ConLeche.stringName,[],.sort (.succ .zero)⟩
private def bytes := ConLeche.Name.anonymous.str "ByteArray"
private def ctor : ConstantVal := ⟨ConLeche.stringName.str "ofByteArray",[],
  .forallE (.const bytes []) (.forallE (.app (.const (bytes.str "IsValidUTF8") []) (.bvar 0)) (.const ConLeche.stringName []))⟩
private def member : MemberShape := ⟨cv,cv,0,[(ctor,2)]⟩
private def shape : BlockShape := ⟨[member],[],0,.anonymous,.succ .zero,true,false⟩
private def staged := shape.withSort (.succ .zero)
def stringTarget := ConLeche.consBlockInds staged false [cv] 0 Env.empty

attribute [local cbv_eval] ConLeche.whnfCore_unfold ConLeche.whnf_unfold
  ConLeche.inferTypeCore_unfold ConLeche.inferTypeIO_unfold ConLeche.isDefEqCore_unfold
private theorem stage : ConLeche.checkBlockInds (ConLeche.pureOps .verified) Env.empty shape false =
    .ok (stringTarget,staged) := by cbv

theorem stringModel (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V stringTarget) := by
  obtain ⟨m,_,_⟩ := blockFormers_dummy (EnvModel.base (V := V)) (fun _ _ => rfl)
    (lfpCover_empty EnvModel.base_lfpBlocks) stage (by
      intro m h; obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩) (by intro m h; obtain rfl := List.mem_singleton.mp h; decide)
    (by decide)
  exact ⟨m⟩

end VLean.CoreSoundness.PrefixModel
