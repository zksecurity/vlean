import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.BaseInduction
import Proof.CoreSoundness.Agreements.Environment
import Proof.CoreSoundness.WitnessData.NaturalDerivations
import ConLeche.Model.BasisBlocks
import ConLeche.Model.Install
import ConLeche.Model.Capstone

set_option autoImplicit false

namespace VLean.CoreSoundness.LiteralWitness
open VLean.Core ConLeche.Model

def target := (((ConLeche.Env.empty.consC ConLeche.natI).consC ConLeche.natZeroA).consC
  ConLeche.natSuccA).consC ConLeche.natRecA

theorem targetModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V target, ∀ φ : ConLeche.Name → Nat, Rules.RulesInputs m φ := by
  obtain ⟨m, _, _⟩ := basisS_natK consTransport (EnvModel.empty (V := V)) (env₂ := target)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨m.normalize, rulesInputsS_of m.normalize m.normalize_offBase⟩

theorem modelWithLiterals (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env),
      CoreSoundness.Agreements source RecursorRows.emptyDeclarations names env ∧
      (∀ φ : ConLeche.Name → Nat, ConLeche.Model.Rules.RulesInputs m φ) ∧
      Check source (.natLit 16777216) (.const 0 []) ∧ Infer source (.natLit 0) (.const 0 []) ∧
      Red source (.natLit 0) (.const 1 []) ∧ Red source (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by
  let names : Names := ⟨fun c => match c with
    | 1 => ConLeche.natZeroName | 2 => ConLeche.natSuccName | _ => ConLeche.natName,
    fun i => .num .anonymous i⟩
  obtain ⟨m, inputs⟩ := targetModel V
  have zeroSlot : NatCtorSlot Examples.natConstructorEnv false := ⟨1,1,_,rfl,by decide,rfl,rfl,rfl⟩
  refine ⟨Examples.natConstructorEnv, names, target, m, emptyAgreement ?_ (fun _ _ _ _ h => h.elim) (fun _ => rfl), inputs, ?_, ?_,
    ofRawNatReduction zeroSlot Examples.zeroConstructor, ofRawNatReduction zeroSlot Examples.packSuccessor⟩
  · constructor
    · rintro c p t k cls pos hi ⟨lt,_,_,_⟩
      change (if c = 2 then 15 else 0) = k at cls
      split at cls <;> omega
    · intro _ _ _ _ addr; cases addr
    · rintro c p t flag addr ⟨lt,_,_,_⟩
      change c < 3 at lt
      have cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> cases addr <;> rfl
    · intro _ _ _ address; cases address
    · rintro _ _ _ _ ⟨address,_⟩; cases address
    · intro c p t pin _
      change (c == 0) = true at pin
      have := beq_iff_eq.mp pin; subst c; rfl
    · rintro c _ _ _ ⟨lt,rfl,rfl,rfl⟩
      change c < 3 at lt
      have cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · exact ⟨ConLeche.natI,rfl,rfl,.nil,rfl⟩
      · exact ⟨ConLeche.natZeroA,rfl,rfl,.nil,rfl⟩
      · exact ⟨ConLeche.natSuccA,rfl,rfl,.nil,rfl⟩
    · intro _ _ _ _ _ _ h; contradiction
  · exact .check_nat _ _ _ _ (by unfold natBounded; decide) rfl ⟨by decide,rfl,rfl,rfl⟩
      ⟨⟨1,1,_,rfl,by decide,rfl,rfl,rfl⟩,⟨2,1,_,rfl,by decide,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩
  · exact .infer_nat _ _ _ _ (by unfold natBounded; decide) rfl ⟨by decide,rfl,rfl,rfl⟩
      ⟨⟨1,1,_,rfl,by decide,rfl,rfl,rfl⟩,⟨2,1,_,rfl,by decide,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩

end VLean.CoreSoundness.LiteralWitness
