import Spec.CoreSoundness.Model
import ConLeche.SetModel.Ops

set_option autoImplicit false

namespace VLean.AdmissionSoundness

open VLean.Core VLean.CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetModel

theorem noFalseType {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env}
    {source : Environment} {names : Names} (m : EnvModel V env)
    (agreement : EnvironmentAgreement source names env) (slot arity rank : Nat) :
    ¬ source.constType slot arity (.pi (.sort .zero) (.bvar 0)) rank := by
  intro fact
  obtain ⟨ci, found, _, _, typeEq⟩ := agreement.typeLookup _ _ _ _ fact
  let vals := List.replicate ci.toConstantVal.levelParams.length 0
  have mem := (m.const_ty _ ci found vals (List.length_replicate ..)).2
  rw [typeEq] at mem
  change _ ∈ˢ piV (univ 0 : V) (fun p => p) at mem
  exact not_mem_empty _ (app_mem_piV mem (empty_mem_univ 0))

end VLean.AdmissionSoundness
