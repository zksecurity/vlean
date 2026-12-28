import Proof.EndToEnd.Static
import Proof.EndToEnd.Selection.Soundness

/-! The compiler returns the system assembled by the production decoder,
together with its end-to-end soundness proof. Validation depends only on
the exported circuit. It neither examines the submitted claim nor alters
setup, the prover's interface or the verifier. -/

set_option autoImplicit false
namespace VLean.EndToEnd
universe u

attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress
  K.Generated.candidateCircuit StaticChecks.load

/-- All keys that pass the checks are the key loaded by the production decoder. -/
theorem StaticChecks.production_eq {key : Swirl.OracleCircuit} (checks : StaticChecks key) :
    production = some (systemFor key) := by
  unfold production
  rw [checks.admission.layout.keys.candidate]
  rfl

/-- A successful build yields the production system and a proof of the
unchanged game bound in every fixed set-theoretic universe. -/
def certifiedProduction : Option { sys : System // production = some sys ∧ Soundness.{u} sys } :=
  StaticChecks.load.map fun key =>
    ⟨systemFor key.val, key.property.production_eq,
      soundness_of_selection key.property.admission key.property.support⟩

/-- The single static check suffices for both production decoding and
soundness. No separate successful decoding premise is needed. -/
theorem production_of_validated (validated : StaticChecks.load.isSome = true) :
    ∃ sys, production = some sys ∧ Soundness.{u} sys := by
  have built : certifiedProduction.{u}.isSome = true := by
    rw [certifiedProduction, Option.isSome_map]
    exact validated
  obtain ⟨sys, _⟩ := Option.isSome_iff_exists.mp built
  exact ⟨sys.val, sys.property⟩

theorem production_soundness {sys : System} (loaded : production = some sys)
    (validated : StaticChecks.load.isSome = true) : Soundness.{u} sys := by
  obtain ⟨actual, eq, sound⟩ := production_of_validated.{u} validated
  exact (Option.some.inj (eq.symm.trans loaded)) ▸ sound

end VLean.EndToEnd

#print axioms VLean.EndToEnd.certifiedProduction
#print axioms VLean.EndToEnd.production_of_validated
#print axioms VLean.EndToEnd.production_soundness
