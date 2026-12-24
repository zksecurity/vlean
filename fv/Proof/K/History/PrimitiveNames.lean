import Proof.K.History.Judgments
import Proof.K.History.PrimitiveNames.Environment

/-! A shared assignment that gives the setup pins their reserved names
identifies the addresses of the corresponding published slots. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Admission Core.Families TermAdmission
open Stores (ReadAt)

theorem Admitted.eager_address {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} (ok : Admitted ids log ds Γ)
    (pin : ids.name (ids.slot (ExportCore.paramDigest params 912)) = ConLeche.eagerReduceName)
    {address : J0.Digest} (eager : Γ.1.eagerReduce (ids.slot address) = true) :
    address = ExportCore.paramDigest params 912 := by
  have named := ok.recorded.named (eagerReduce_mem_historyEntries ok.reaches eager)
  exact ids.distinct (ids.labels (named.trans pin.symm))

theorem Batch.eager_of_name {key : OracleCircuit} {params : Array F} {log : J0.Log}
    {b : Batch key params log} {ids : Assignment} {ds : List Declaration} {Γ : Context}
    (ok : Admitted ids log ds Γ)
    (pin : ids.name (ids.slot (ExportCore.paramDigest params 912)) = ConLeche.eagerReduceName) :
    ∀ {i address}, ((28, i :: address), (1 : F)) ∈ b.events →
      Γ.1.eagerReduce (ids.slot address) = true → address = ExportCore.paramDigest params 912 :=
  fun _ eager => ok.eager_address pin eager

theorem Admitted.primitive_address {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} (ok : Admitted ids log ds Γ)
    {n : Nat}
    (pin : n < 15 → ids.name (ids.slot (NatOp.pinDigest params n)) =
      (if n = 14 then ConLeche.natSuccName else primitiveName (n + 1)))
    {address : J0.Digest} (classified : Γ.1.natOpClass (ids.slot address) = n + 1) :
    n < 15 ∧ NatOp.pinDigest params n = address := by
  obtain ⟨bound, entry⟩ := natOpClass_mem_historyEntries ok.reaches classified
  have named := ok.recorded.named entry
  exact ⟨bound, ids.distinct (ids.labels ((pin bound).trans named.symm))⟩

theorem Admitted.primitive_of_names {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} {traces : List (Option Trace)}
    (ok : Admitted ids log ds Γ)
    (pins : ∀ n < 15, ids.name (ids.slot (NatOp.pinDigest params n)) =
      (if n = 14 then ConLeche.natSuccName else primitiveName (n + 1))) :
    ∀ {trace : Trace} {j n : Nat} {id : F} {fields : List F},
      ReadAt traces .slot trace j id fields → Γ.1.natOpClass (ids.slot (fields.drop 15)) = n + 1 →
        n < 15 ∧ NatOp.pinDigest params n = fields.drop 15 :=
  fun {_ _ n _ _} _ classified => ok.primitive_address (pins n) classified

/-- A published type at the addition pin belongs to the slot named `Nat.add`. -/
theorem Admitted.addition_of_name {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Context} {params : Array F} (ok : Admitted ids log ds Γ)
    (pin : ids.name (ids.slot (NatOp.pinDigest params 0)) = ConLeche.natAddName) :
    Judgment.LiteralTyping.PublishedPin params (Judgment.references log ids.slot)
      Γ.1 Judgment.NatAdd.addPin (fun i => Γ.1.natOpClass i = 1) := by
  intro arity type rank typed
  let i := ids.slot (NatOp.pinDigest params 0)
  change Γ.1.constType i arity type rank at typed
  change Γ.1.natOpClass i = 1
  obtain ⟨name, entry⟩ := (typeInHistory ok.reaches i).mp ⟨arity, type, rank, typed⟩
  have named := (ok.recorded.named entry).symm.trans pin
  exact natAddClass_of_mem_historyEntries ok.reaches (named ▸ entry)

end VLean.K.History
