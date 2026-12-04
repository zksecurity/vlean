import Proof.AdmissionSoundness.References
import Proof.AdmissionSoundness.Install
import Proof.AdmissionSoundness.Witness
import Proof.AdmissionSoundness.Consistency


set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

theorem pointSoundness (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (reserved : Digest → Option Digest) (buses : StoreBuses) (slots : List Cell)
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (_unpinned : ∀ i ∈ slots, unpinnedAddress (s.slot i).address)
    (bridge : CoreMessages s j slots)
    (a : Digest → List Nat → V) (axiomsOk : RealizesAxioms V s slots a) :
    ∃ (env : ConLeche.Env) (names : Names),
      env = target s slots ∧ names = slotNames ∧
      (∃ m : ConLeche.Model.EnvModel V env, Interprets V s slots a m.M) ∧
      EnvironmentAgreement (source s slots) names env ∧ PrefixSyntax s slots ∧
      ∀ i u t r, j.available (.constType i u t r) → s.term t ≠ .pi (.sort .zero) (.bvar 0) := by
  have syntaxOk := prefixReferences valid trace bridge
  obtain ⟨m,interp⟩ := pointModel valid trace bridge syntaxOk axiomsOk
  have ag := agrees s slots slotNames rfl
  refine ⟨target s slots,slotNames,rfl,rfl,⟨m,interp⟩,ag,syntaxOk,?_⟩
  intro i u t r fact eq
  obtain ⟨hi,rfl,rfl,rfl⟩ := (trace.types _ _ _ _).mp fact
  exact noFalseType m ag i.val (s.slot i).u.val (s.slot i).rank.val ⟨i,hi,rfl,rfl,eq,rfl⟩

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (reserved : Digest → Option Digest) (buses : StoreBuses)
      (slots : List Cell) (a : Digest → List Nat → V),
      s.Valid j reserved buses ∧ PointTrace s j slots ∧
      (∀ i ∈ slots, unpinnedAddress (s.slot i).address) ∧
      CoreMessages s j slots ∧ PrefixSyntax s slots ∧ RealizesAxioms V s slots a ∧
      ∃ d p, d ∈ slots ∧ p ∈ slots ∧ (s.slot d).kind = 1 ∧ (s.slot p).kind = 0 ∧
        (s.slot d).rank.val < (s.slot p).rank.val ∧ s.term (s.slot p).ty = .const d.val [] := by
  refine ⟨Witness.store,Witness.inputs,fun _ => none,Witness.buses,[1,0],_,
    Witness.valid,Witness.pointTrace,?_,Witness.coreMessages,Witness.syntaxOk,Witness.axiomsOk V,
    0,1,by simp,by simp,rfl,rfl,by decide,rfl⟩
  intro i hi
  simp at hi
  rcases hi with rfl | rfl <;> unfold unpinnedAddress <;> decide

end VLean.AdmissionSoundness
