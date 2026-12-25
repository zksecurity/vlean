import Proof.EndToEnd.Readback.Match.Family
import Proof.EndToEnd.Readback.Match.Point
import Proof.EndToEnd.Readback.Match.Quotient
import Proof.EndToEnd.Selection

/-! A dependency can be located by one of its declared names. Once
the corresponding slot has a type in the retained history, the public
interface identifies every record of that declaration. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History (Admitted Assignment)
open Encoder (addressName)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {c : Claim} {e : K.Entry}

def Located (ids : Assignment) (log : J0.Log) (c : Claim) (Δ : Context)
    (d : ConLeche.Declaration) : Prop :=
  ∃ z, ContextAddress log c z ∧ addressName log z ∈ d.constants.map (·.name) ∧
    HasType Δ (ids.slot z)

/-- The case distinction is on the consumer's declaration. Its opening
determines which declaration in the history can supply the record. -/
theorem match_of_located (env : SelectionSetup key params log ids)
    (small : Admitted ids log kept Δ) (free : ∀ i, ids.name i ≠ ConLeche.sorryAxName)
    {names : ConLeche.Name → ConLeche.Name} (eq : names ConLeche.eqName = ConLeche.eqName)
    (shared : SharedNames log c ids.slot kept names) {d : ConLeche.Declaration}
    (mem : d ∈ c.context) (loc : Located ids log c Δ d) :
    ∀ k ∈ d.constants, ∃ src ∈ ConLeche.constantsOf (translate kept), ConstantMatch names src k := by
  obtain ⟨z,context,named,used⟩ := loc
  have fixed : SorryFixed kept names := sorryFixed_of_labels small free
  cases d
  case indDecl =>
    exact family_dependency env.layout env.setup env.rules.packages env.rules.retain
      small shared mem context named used
  case quotDecl =>
    exact quotient_dependency env.setup small env.rules.named shared eq mem context named used
  all_goals exact point_dependency env.setup.good small shared fixed mem rfl context named used

theorem Selection.slice (selected : Selection ds kept Δ)
    (env : SelectionSetup key params log ids) (full : Admitted ids log ds Γ)
    (free : ∀ i, ids.name i ≠ ConLeche.sorryAxName) (used : HasType Δ (ids.slot e.address))
    (fixed : FixedAgreement ids log c e)
    (located : ∀ d, Encoder.Reachable c d → Located ids log c Δ d) :
    Nonempty (Slice ids log ds c e) := by
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  refine ⟨⟨kept, Δ, selected.projection, selected.admitted, ?_, selected.standard, fixed, ?_⟩⟩
  · intro d mem n at_
    exact selected.projection.retained full.reaches selected.admitted used mem ⟨n,at_⟩
  · intro names eq _ shared d reach
    exact match_of_located env small free eq shared reach.mem (located d reach)

end VLean.EndToEnd
