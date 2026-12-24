import Proof.K.History.Addresses
import Proof.K.History.Locality.Point

/-! Temporary observations for an intermediate rank of a batch.
The types and values stay exactly those of the admitted prefix. On an
unpublished slot we may inspect its tag and its primitive class. Auxiliary
family facts on that side are allowed only within the unpublished part.
The replay theorem discards them before admission. -/

set_option autoImplicit false
namespace VLean.K.History

open Swirl Core Core.Admission TermAdmission
open Core.Families (Context)
open CoreSoundness.Locality (Closed)

noncomputable def temporary (Γ : Context) (ids : Assignment) (params : Array F) (log : J0.Log)
    (arity : Nat → Nat) : Context := by
  classical
  let code := fun i => codeAt log (ids.address i)
  exact ({ Γ.1 with
    kind := fun i => if HasType Γ i then Γ.1.kind i else slotMeaning (code i)
    natOpClass := fun i => if HasType Γ i then Γ.1.natOpClass i
      else NatOp.classOf params (ids.address i)
    eliminator := fun i => if HasType Γ i then Γ.1.eliminator i else slotEliminator (code i)
    quotAddress := fun i => if HasType Γ i then Γ.1.quotAddress i else none
    recData := fun i n m r => HasType Γ i → Γ.1.recData i n m r },
    { Γ.2 with
      universeCount := fun i => if HasType Γ i then Γ.2.universeCount i else arity i
      isInd := fun i => if HasType Γ i then Γ.2.isInd i else code i == 4
      ctorOf := fun k i j => (HasType Γ k ∨ HasType Γ i) → Γ.2.ctorOf k i j
      indData := fun i n m a f => HasType Γ i → Γ.2.indData i n m a f
      ctorData := fun i n m r => HasType Γ i → Γ.2.ctorData i n m r
      recK := fun i n r => HasType Γ i → Γ.2.recK i n r
      recItem := fun i j n k t => HasType Γ i → Γ.2.recItem i j n k t })

namespace temporary

variable {Γ : Context} {ids : Assignment} {params : Array F} {log : J0.Log}
  {arity : Nat → Nat} {p : Core.Admission.Point} {auth : Core.Admission.Point → Prop}

local notation "Δ" => (temporary Γ ids params log arity)

theorem forward : Locality.Agreement Γ.1 Γ.2 Δ.1 Δ.2 (HasType Γ) := by
  constructor <;> intros <;> simp_all only [temporary, ite_eq_left, or_self, imp_true_iff]

theorem backward : Locality.Agreement Δ.1 Δ.2 Γ.1 Γ.2 (HasType Γ) := by
  constructor <;> intros <;> simp_all only [temporary, ite_eq_left, or_self, true_implies]

theorem closed (prior : Closed Γ.1 Γ.2 (HasType Γ)) :
    Closed Δ.1 Δ.2 (HasType Γ) := by
  refine ⟨⟨prior.type, prior.value, fun i n t q _ h => ⟨n, t, q, h⟩⟩, ?_, ?_⟩
  · intro k i j h
    exact ⟨fun hk => (prior.family _ _ _ (h (.inl hk))).mp hk,
      fun hi => (prior.family _ _ _ (h (.inr hi))).mpr hi⟩
  · intro i j nf k t hi h
    exact prior.rhs _ _ _ _ _ hi (h hi)

theorem pointStep (prior : Closed Γ.1 Γ.2 (HasType Γ))
    (step : PointStep auth Δ p (publishPoint Δ p)) :
    PointStep auth Γ p (publishPoint Γ p) := by
  have fresh : Fresh Γ p.index := by cases step with | admit h => exact h
  exact Locality.pointStep (closed prior) backward (fun _ known => known) fresh step

end temporary
end VLean.K.History
