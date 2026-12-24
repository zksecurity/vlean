import Proof.EndToEnd.Admission
import Proof.EndToEnd.ModelTransfer.Constant

/-! A consumer claim can use one model of the admitted history even when
the consumer constants differ from the admission records. Every match
uses the same constant-name map and the same model. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open ConLeche Core.Admission TermAdmission TermAdmission.PublicRename

/-- Cover the target and the whole context with records from one history.
The constant-name map is shared across all matches, including references
to auxiliary declarations in types, bodies and recursor rules. -/
def MatchesHistory (names : Name → Name) (history : List ConLeche.Declaration)
    (c : Claim) : Prop :=
  ∀ k ∈ .thmInfo c.target :: constantsOf c.context,
    ∃ source ∈ constantsOf history, ConstantMatch names source k

/-- A single history model that agrees on names identified by the
renaming yields a single model of the consumer's claim. -/
theorem HasModel.of_matchedHistory {V : Type _} [SetTheory V] {c : Claim}
    {names : Name → Name} {history : List ConLeche.Declaration} {model : Name → List Nat → V}
    (modeled : IsModel V model (· ∈ constantsOf history))
    (matching : MatchesHistory names history c)
    (eqFixed : names eqName = eqName) (litFixed : LitFixed names)
    (compatible : ∀ n n', names n = names n' → model n = model n') :
    HasModel V c := by
  obtain ⟨consumer, reads⟩ := exists_readsAs names model compatible
  refine ⟨consumer, fun k hk => ?_⟩
  obtain ⟨source, member, matched⟩ := matching k hk
  exact (matched.modelOf_iff eqFixed litFixed reads).2 (modeled source member)

/-- The matching counterpart of `AdmittedClaim`. The bridge from an
accepting execution supplies this history and the matches. -/
def MatchedAdmittedClaim (names : Name → Name) (c : Claim) : Prop :=
  ∃ (Γ : Core.Families.Context) (h : Admitted Γ),
    StandardAxiomsOnly h.declarations ∧ MatchesHistory names (translate h.declarations) c

/-- An injective renaming (such as a permutation that renames auxiliary
names and fixes the public ones) works for any history model. -/
theorem MatchedAdmittedClaim.hasModel {names : Name → Name} {c : Claim}
    (admitted : MatchedAdmittedClaim names c)
    (accepted : StringCertificate.Accepted) (V : Type _) [SetTheory V]
    (eqFixed : names eqName = eqName) (litFixed : LitFixed names)
    (injective : Function.Injective names) :
    HasModel V c := by
  obtain ⟨Γ, h, standard, matching⟩ := admitted
  obtain ⟨model, modeled⟩ := soundnessStandard V Γ h standard accepted
  exact HasModel.of_matchedHistory modeled matching eqFixed litFixed
    (fun _ _ same => congrArg model (injective same))

#print axioms HasModel.of_matchedHistory
#print axioms MatchedAdmittedClaim.hasModel

end VLean.EndToEnd
