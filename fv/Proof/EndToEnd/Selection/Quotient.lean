import Proof.EndToEnd.Selection.Inputs
import Proof.EndToEnd.Selection.Quotient.Closure

/-! The local step at the quotient AIR. The slot of the row is typed in the
full history, and its address is one of the four committed at setup. So the
full history contains a quotient constant at the slot. It is replayed in the
selected history together with the constants its rule reads: Eq, Quot and
Quot.mk. The row does not bound the axiom set of Eq, and that is not needed
since these constants come from the full history. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History K.AxiomSets
open K.Point.Quotient (route_cases)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds start : List Declaration} {Γ : Context} {b : Batch key params log}
  {n : Nat} {bound : List J0.Digest}

/-- The step with the premises used by its proof. -/
theorem quotient_step_of_history (env : SelectionSetup key params log ids)
    (full : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds (2^28)) (packages : b.Members ids ds (2^28)) :
    LocalStep b ids bound ds start n (· = 211) := by
  intro kept Δ _ selected _ id k u ty v hv ax last tail route a r out _ sent src air _
  have rankBound := (K.Slot.owner_of_request b.evaluated env.layout.judgments.declarations.owner sent).rankBound
  obtain ⟨t,pub⟩ := b.slot_published env.layout env.setup env.rules.packages.nested.arities
    full imports before packages sent (.inr rankBound)
  obtain ⟨_,replay⟩ := env.setup.replay
  obtain ⟨i,rfl⟩ := route_cases (List.mem_filter.mp src.listed).1 air
  have atSlot : (b.localReader ids).slot id =
      ids.slot (K.ExportCore.paramDigest params (K.Point.Quotient.memberPin i)) :=
    congrArg ids.slot ((src.address b.evaluated replay).trans (Batch.quotient_address env.setup))
  rw [atSlot] at pub ⊢
  obtain ⟨q,mem,index,_⟩ := K.History.Quotient.quotient_at env.setup full i ⟨_,_,_,pub⟩
  exact index ▸ reach_quotient full env.setup env.rules.named selected mem

/-- The quotient AIR satisfies the local step under the premises of
`point_step`. The bound need not consist of permitted axioms. -/
theorem quotient_step (env : SelectionSetup key params log ids) (_checks : Checks key)
    (full : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds (2^28)) (packages : b.Members ids ds (2^28))
    (_pending : ∃ arity, b.Pending ids Γ arity)
    (_logged : K.AxiomSets.SetupLogged params log) (_signed : Union.EmptySigned params)
    (_inputs : Inputs ids log ds start b.events) :
    LocalStep b ids bound ds start n (· = 211) :=
  quotient_step_of_history env full imports before packages

end VLean.EndToEnd.Selection
