import Spec.EndToEnd
import Proof.TermAdmission.Solution
import Batteries.Tactic.OpenPrivate

/-! The model theory behind an accepted claim. If one admitted history
contains the claim's theorem and its whole context, its joint model
restricts to the claim. Getting such a history from an accepting tree is
left to the circuit side. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core.Admission TermAdmission

/-- One admitted history, whose only axioms are the standard three, whose
translation contains the claim's theorem header and every constant in its
context. Membership compares full records, including each definition's
reducibility hint. The claim's permissions are not read. -/
def AdmittedClaim (c : Claim) : Prop :=
  ∃ (Γ : Core.Families.Context) (h : Admitted Γ),
    StandardAxiomsOnly h.declarations ∧
    ConLeche.ConstantInfo.thmInfo c.target ∈ ConLeche.constantsOf (translate h.declarations) ∧
    ∀ k ∈ ConLeche.constantsOf c.context, k ∈ ConLeche.constantsOf (translate h.declarations)

/-- `IsModel` reads each constant on its own, so a model of more constants
is a model of the claim. -/
theorem HasModel.of_subset {V : Type _} [ConLeche.SetTheory V] {c : Claim}
    {C : ConLeche.ConstantInfo → Prop} (target : C (.thmInfo c.target))
    (context : ∀ k ∈ ConLeche.constantsOf c.context, C k)
    (model : ∃ model, ConLeche.IsModel V model C) : HasModel V c := by
  obtain ⟨model, valid⟩ := model
  refine ⟨model, fun k mem => valid k ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact target
  · exact context k mem

theorem AdmittedClaim.hasModel {c : Claim} (admitted : AdmittedClaim c)
    (accepted : StringCertificate.Accepted) (V : Type _) [ConLeche.SetTheory V] :
    HasModel V c := by
  obtain ⟨Γ, h, standard, target, context⟩ := admitted
  exact .of_subset target context (soundnessStandard V Γ h standard accepted)

/-! ## A concrete claim

The theorem `False → False` of `TermAdmission.falseWitness`. That statement
hides its history behind an existential and assumes a set theory, so we
use the history it is proved from and write the claim out in full. -/

private def falseConst : ConLeche.Expr := .const ConLeche.falseName []

/-- The family `False` with its recursor. -/
def falseFamily : ConLeche.Declaration :=
  let u : ConLeche.Name := .num .anonymous 0
  .indDecl [
    .indInfo ⟨ConLeche.falseName, [], .sort .zero⟩ { all := [ConLeche.falseName] },
    .recInfo ⟨ConLeche.falseName.str "rec", [u], ConLeche.falseRecType (.param u)⟩ 1 1 false []] 0

/-- `falseId : False → False`. Its only dependency is the family `False`,
so the unrelated definition admitted after it stays out of the context. -/
def falseClaim : Claim where
  context := [falseFamily]
  target := ⟨.str .anonymous "falseId", [], .forallE falseConst falseConst⟩
  allowed := []

open private run3 standard3 covered3 from Proof.TermAdmission.FalseWitness

/-- The history translates to the claim's context, then its theorem with
the identity as proof, then a definition outside the claim. -/
theorem falseClaim_translation :
    translate run3.declarations = falseClaim.context ++
      [.thmDecl falseClaim.target (.lam falseConst (.bvar 0)),
        .defnDecl ⟨.str .anonymous "propType", [], .sort (.succ .zero)⟩ (.sort .zero) .abbrev] := by
  rfl

private theorem falseClaim_target :
    .thmInfo falseClaim.target ∈ ConLeche.constantsOf (translate run3.declarations) := by
  simp [falseClaim_translation, ConLeche.constantsOf, ConLeche.Declaration.constants]

private theorem falseClaim_context :
    ∀ k ∈ ConLeche.constantsOf falseClaim.context,
      k ∈ ConLeche.constantsOf (translate run3.declarations) := by
  intro k mem
  rw [falseClaim_translation, ConLeche.constantsOf, List.flatMap_append]
  exact List.mem_append_left _ mem

theorem falseClaim_admitted : AdmittedClaim falseClaim :=
  ⟨_, run3, standard3, falseClaim_target, falseClaim_context⟩

/-- The context contributes the constants that fix the meaning of `False`. -/
theorem falseClaim_declaresFalse :
    ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf falseClaim.context) :=
  ⟨.num .anonymous 0, _, .tail _ (.head _), rfl⟩

/-- This history uses no string or arithmetic certificate, so the claim has
a model without the `Accepted` premise. -/
theorem falseClaim_hasModel (V : Type _) [ConLeche.SetTheory V] : HasModel V falseClaim :=
  .of_subset falseClaim_target falseClaim_context
    (coveredSoundnessStandard V _ run3 covered3 standard3)

end VLean.EndToEnd
