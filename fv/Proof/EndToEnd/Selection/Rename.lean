import Proof.EndToEnd.Selection.Fixed
import Proof.EndToEnd.Readback.Match

/-! The renaming of the selected history. The addresses that matter are the
target and the consumer addresses with a type in the selected context. The
archive gives the agreement of the fixed names on the typed addresses. An
untyped address has no entry in the selected history, so no agreement is
necessary there. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission TermAdmission.PublicRename
open Core.Families (Context)
open J0.Encoding (logOf)
open Encoder (addressName)
open K.History
open private extend_names from Proof.EndToEnd.Readback.Names

variable {key : OracleCircuit} {params : Array F} {ids : Assignment}
  {p : Equiv.Perm Block} {seen : Finset Block} {ds kept : List Declaration} {Γ Δ : Context}
  {bound : List J0.Digest} {c : Claim} {e : K.Entry}

/-- The target and the consumer addresses with a type in the context. -/
def typedVisible (ids : Assignment) (log : J0.Log) (Δ : Context) (c : Claim) (e : K.Entry) :
    Set J0.Digest :=
  {d | d = e.address ∨ (ContextAddress log c d ∧ HasType Δ (ids.slot d))}

theorem typedVisible_subset {log : J0.Log} : typedVisible ids log Δ c e ⊆ visible log c e :=
  fun _ h => h.imp_right And.left

/-- The internal name of the target is not a fixed name, and neither is its
name in the claim. -/
theorem target_agrees (env : SelectionSetup key params (logOf p seen) ids)
    (statement : StatementOpening p seen c e)
    (fixed : ids.name (ids.slot e.address) ∈ fixedNames ∨
      addressName (logOf p seen) e.address ∈ fixedNames) :
    ids.name (ids.slot e.address) = addressName (logOf p seen) e.address := by
  obtain ⟨_, _, _, _, _, _, _, _, run, eq, _⟩ := statement
  rcases fixed with h | h
  · exact env.rules.named.read env.setup (fixed_protected _ h)
  · rw [eq, run.target_name env.setup.good] at h
    exact ((Encoder.claimProgram_target run.program).1 (fixed_protected _ h)).elim

/-- **The renaming of the selected history.** It fixes equality and the names of
the literal interpretation, and it gives the target and the shared slots the
names of the claim. It does not assume that the dependencies are located. -/
theorem Archive.renaming (selected : Selection ds kept Δ)
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (full : Admitted ids (logOf p seen) ds Γ)
    (archive : Archive key params (logOf p seen) ids bound ds kept Δ)
    (statement : StatementOpening p seen c e) :
    ∃ names : Equiv.Perm ConLeche.Name, names ConLeche.eqName = ConLeche.eqName ∧
      LitFixed names ∧ names (ids.name (ids.slot e.address)) = c.target.name ∧
      SharedNames (logOf p seen) c ids.slot kept names := by
  have good := env.setup.good
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  obtain ⟨ρ, fixed, agrees⟩ := extend_names (ids.name ∘ ids.slot) (addressName (logOf p seen))
    (· ∈ fixedNames) (typedVisible ids (logOf p seen) Δ c e)
    ((visible_finite statement).subset typedVisible_subset) (ids.labels.comp ids.distinct)
    ((visible_injective statement good).mono typedVisible_subset) (by
      rintro d (rfl | ⟨context, typed⟩) h
      · exact target_agrees env statement h
      · exact archive.fixed_agrees env checks full context
          (selected.projection.typed full.reaches selected.admitted typed) h)
  refine ⟨ρ, fixed _ (by decide), ?_, ?_, ?_⟩
  · constructor <;> apply fixed <;> decide
  · obtain ⟨_, _, _, _, _, _, _, _, run, eq, _⟩ := statement
    exact (agrees _ (.inl rfl)).trans ((congrArg _ eq).trans (run.target_name good))
  · intro d n member context
    rw [← small.recorded.named member]
    exact agrees d (.inr ⟨context, (typeInHistory selected.admitted _).mpr ⟨n, member⟩⟩)

/-- **The selected history matches the claim.** This is `Slice.matching` for the
selected history, without the premise `FixedAgreement`. -/
theorem Archive.matching (selected : Selection ds kept Δ)
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (full : Admitted ids (logOf p seen) ds Γ)
    (archive : Archive key params (logOf p seen) ids bound ds kept Δ)
    (free : ∀ i, ids.name i ≠ ConLeche.sorryAxName) (used : HasType Δ (ids.slot e.address))
    (statement : StatementOpening p seen c e)
    (located : ∀ d, Encoder.Reachable c d → Located ids (logOf p seen) c Δ d) :
    ∃ names : Equiv.Perm ConLeche.Name, names ConLeche.eqName = ConLeche.eqName ∧
      LitFixed names ∧ MatchedAdmittedClaim names c := by
  have good := env.setup.good
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  obtain ⟨ρ, eq, fixed, target, shared⟩ := archive.renaming selected env checks full statement
  refine ⟨ρ, eq, fixed, statement.matched_of_published good ids.distinct small.recorded
    selected.admitted selected.standard ?_ target shared ?_⟩
  · obtain ⟨_, _, _, typed⟩ := used
    exact fun fresh => fresh _ _ _ typed
  · intro k mem
    obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := statement
    obtain ⟨d, member, has⟩ := List.mem_flatMap.mp mem
    have reach := run.context_iff.mp member
    exact match_of_located env small free eq shared reach.mem (located d reach) k has

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.Archive.renaming
#print axioms VLean.EndToEnd.Selection.Archive.matching
