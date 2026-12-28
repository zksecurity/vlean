import Proof.EndToEnd.Selection.Eligible
import Proof.CoreSoundness.LocalPins

/-! Masking literal addresses leaves every publication intact. On the
retained slots the mask is the identity. Even an already installed
declaration can therefore be replayed with its selected proof. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open CoreSoundness.Locality (Closed pinSource pinTest)
open K.History K.History.Locality K.Judgment

variable {Γ Δ : Context} {ds kept : List Declaration} {P : Nat → Prop}

theorem mask_agrees (allow : Nat → Bool) (ag : Agreement Γ.1 Γ.2 Δ.1 Δ.2 P) :
    Agreement (masked Γ allow).1 Γ.2 (masked Δ allow).1 Δ.2 P :=
  { ag with
    natAddress := fun c h => by simp only [pinSource, ag.natAddress c h]
    natCtorAddress := fun c h => by simp only [pinSource, ag.natCtorAddress c h]
    boolCtorAddress := fun c h => by simp only [pinSource, ag.boolCtorAddress c h]
    stringAddress := fun c h => by simp only [pinSource, ag.stringAddress c h] }

theorem mask_closed (allow : Nat → Bool) (prior : Closed Γ.1 Γ.2 (HasType Γ)) :
    Closed (masked Γ allow).1 Γ.2 (HasType Γ) :=
  ⟨⟨prior.type, prior.value, fun _ _ _ _ _ h => ⟨_,_,_,h⟩⟩,prior.family,prior.rhs⟩

theorem mask_transfer (inc : K.Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ) :
    Transfer (HasType Δ) (masked Γ (mask Δ)) Δ := by
  have ag := inc.agreement full small
  have terms := K.History.Closure.termsKept small
  constructor
  · exact {
      type := fun c n t q h fact => terms.type c n t q (ag.constType c n t q h fact)
      value := fun c v q h fact => terms.value c v q (ag.constValue c v q h fact)
      pinned := fun _ _ _ _ pin _ => mask_eq.mp (pinTest.mp pin).1
      family := inc.ctorOf (Γ := Γ) full small
      rhs := fun r j nf k body h fact => terms.rhs r j nf k body
        (inc.recItem full small r j nf k body h fact) }
  · exact { ag with
      natAddress := fun c h => by simpa [pinSource, mask_eq.mpr h] using ag.natAddress c h
      natCtorAddress := fun c h => by simpa [pinSource, mask_eq.mpr h] using ag.natCtorAddress c h
      boolCtorAddress := fun c h => by simpa [pinSource, mask_eq.mpr h] using ag.boolCtorAddress c h
      stringAddress := fun c h => by simpa [pinSource, mask_eq.mpr h] using ag.stringAddress c h }

end VLean.EndToEnd.Selection
