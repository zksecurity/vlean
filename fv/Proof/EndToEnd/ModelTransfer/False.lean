import Proof.EndToEnd.ModelTransfer

/-! The admitted `False → False` witness also models the raw export
records, with empty inductive capabilities and a positional level binder. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open ConLeche TermAdmission

private def falseFormer (caps : IndCaps) : ConstantInfo :=
  .indInfo ⟨falseName, [], .sort .zero⟩ caps

private def falseRec (u : Name) : ConstantInfo :=
  .recInfo ⟨falseName.str "rec", [u], falseRecType (.param u)⟩ 1 1 false []

/-- The claim of `falseClaim` with the raw `False` context. The recursor's
single level parameter can use the spelling supplied by the consumer. -/
def rawFalseClaimAt (u : Name) : Claim :=
  { falseClaim with context := [.indDecl [falseFormer {}, falseRec u] 0] }

/-- Clear the installed capabilities in `falseClaim`, retaining its
original spelling for the recursor's level parameter. -/
def rawFalseClaim : Claim := rawFalseClaimAt (.num .anonymous 0)

theorem rawFalseClaim_constants :
    constantsOf rawFalseClaim.context = (constantsOf falseClaim.context).map eraseModelMetadata :=
  rfl

open private run3 standard3 covered3 from Proof.TermAdmission.FalseWitness

private theorem rawFalseClaimAt_matches (u : Name) :
    MatchesHistory id (translate run3.declarations) (rawFalseClaimAt u) := by
  intro k hk
  change k ∈ .thmInfo falseClaim.target :: [falseFormer {}, falseRec u] at hk
  rw [falseClaim_translation]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨.thmInfo falseClaim.target, by decide, ⟨rfl, by decide, by decide, rfl, rfl⟩⟩
  · exact ⟨falseFormer { all := [falseName] }, by decide, ⟨rfl, by decide, by decide, rfl, rfl⟩⟩
  · refine ⟨falseRec (.num .anonymous 0), by decide, ⟨?_, by decide, ?_, rfl, rfl⟩⟩
    · exact ⟨rfl, by simp⟩
    · change [u].Nodup
      simp

theorem rawFalseClaimAt_matched (u : Name) : MatchedAdmittedClaim id (rawFalseClaimAt u) :=
  ⟨_, run3, standard3, rawFalseClaimAt_matches u⟩

/-- Exact-record membership in this history fails for the raw type former. -/
theorem rawFalseClaim_not_subset :
    ¬ ∀ k ∈ constantsOf rawFalseClaim.context, k ∈ constantsOf (translate run3.declarations) := by
  intro included
  have raw := included (falseFormer {}) (by decide)
  suffices falseFormer {} ∉ constantsOf (translate run3.declarations) from this raw
  rw [falseClaim_translation]
  decide

theorem rawFalseClaimAt_hasModel (V : Type _) [SetTheory V] (u : Name) :
    HasModel V (rawFalseClaimAt u) := by
  obtain ⟨model, modeled⟩ := coveredSoundnessStandard V _ run3 covered3 standard3
  exact HasModel.of_matchedHistory modeled (rawFalseClaimAt_matches u) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ same => congrArg model same)

theorem rawFalseClaim_hasModel (V : Type _) [SetTheory V] : HasModel V rawFalseClaim :=
  rawFalseClaimAt_hasModel V _

#print axioms rawFalseClaim_constants
#print axioms rawFalseClaimAt_matched
#print axioms rawFalseClaim_not_subset
#print axioms rawFalseClaim_hasModel

end VLean.EndToEnd
