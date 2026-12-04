import Spec.CoreSoundness.Model
import Spec.Core.Examples
import ConLeche.Model.BasisBlocks
import ConLeche.Model.Install
import ConLeche.Model.Capstone

set_option autoImplicit false

namespace VLean.CoreSoundness.LiteralWitness
open VLean.Core ConLeche.Model

private def target := (((ConLeche.Env.empty.consC ConLeche.natI).consC ConLeche.natZeroA).consC
  ConLeche.natSuccA).consC ConLeche.natRecA

private theorem targetModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V target, ∀ φ : ConLeche.Name → Nat, Rules.RulesInputs m φ := by
  obtain ⟨m, _, _⟩ := basisS_natK consTransport (EnvModel.empty (V := V)) (env₂ := target)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨m.normalize, rulesInputsS_of m.normalize m.normalize_offBase⟩

theorem modelWithLiterals (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      EnvironmentAgreement source names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Check source (.natLit 16777216) (.const 0 []) ∧ Infer source (.natLit 0) (.const 0 []) := by
  let names : Names := ⟨fun _ => ConLeche.natName, fun i => .num .anonymous i⟩
  obtain ⟨m, inputs⟩ := targetModel V
  refine ⟨Examples.natEnv, names, target, m, ?_, inputs, ?_, ?_⟩
  · constructor
    · intro _ _ _ h; contradiction
    · rintro _ _ _ _ ⟨h,_⟩; contradiction
    · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
    · rintro c n p t ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨ConLeche.natI, rfl,rfl,.nil,rfl⟩
    · intro _ _ _ _ _ _ h; contradiction
  · exact .check_nat _ _ _ _ (by unfold natBounded; decide) rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩
  · exact .infer_nat _ _ _ _ (by unfold natBounded; decide) rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

end VLean.CoreSoundness.LiteralWitness
