import Proof.K.History.SourceView
import Proof.K.History.Members
import Proof.K.Slot.ImportArity

/-! A slot with an import, or with a completed local declaration, already
has a published type. The proof does not read a local type digest from a
disabled hash request. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open FamilySoundness.NestedPublicContextFold
open private published_type from Proof.K.Point.Prefix

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log) {ids : Assignment}
  {id k u ty v hv ax last : F} {tail : List F} {n : Nat}

theorem slot_published (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds n) (members : b.Members ids ds n)
    (sent : ((7, id :: k :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ b.events)
    (early : last = 0 ∨ last.val < n) :
    ∃ t, Γ.1.constType ((b.localReader ids).slot id) u.val t 0 := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  have owner := Slot.owner_of_request b.evaluated inv.owner sent
  obtain ⟨route, a, r, out, addr, _, origin⟩ := owner.source b.evaluated inv.sources
    replay b.logged setup.good (imports (List.suffix_refl _) ok (agrees_self _))
  rcases origin with ⟨_, src, semantic⟩ | ⟨nz, src⟩
  · have opened := src.import_opening b.evaluated layout.importKinds arities inv.interfaces
      inv.quotients replay b.logged (Slot.RecChain.recChain b.evaluated inv.chains b.logged) sent
    change ∃ t, Γ.1.constType (ids.slot (Address.read b.w.traces id)) _ t _
    rw [addr]
    exact ⟨_, semantic.type opened⟩
  have before := early.resolve_left nz
  have covered : (Slot.sources 26).all (fun s =>
      decide (s.air ∈ [201,202,203,204] ∨ s.air ∈ [211,212,213,214,242])) = true := by decide
  rcases of_decide_eq_true (List.all_eq_true.mp covered route src.listed) with single | package
  · obtain ⟨final, arity, _⟩ := Point.point_type_rank layout.points b.evaluated layout.stages
      sent (.atSlot rfl) src single
    obtain ⟨name, fact⟩ := points.published ok.reaches src.member src.active single
      (by rw [final]; exact before)
    rw [← src.slot, arity]
    exact ⟨_, published_type (d := b.localReader ids) (traces := b.w.traces) src.active.listed
      single fact 0⟩
  · have requested := sent
    rw [← src.slot] at requested
    have declared := members src.member src.active package requested
      (.inl ⟨_, _, _, _, _, rfl, before, by rw [src.slot]; exact src⟩)
    change ∃ t, Γ.1.constType (ids.slot (Address.read b.w.traces id)) _ t _
    rw [addr]
    exact ⟨_, (admits_inv ok.reaches).1 _ declared.fact⟩

/-- At the final cut the slot store itself supplies the required rank bound. -/
theorem slot_at_end (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (sent : ((7, id :: k :: u :: tail), (1 : F)) ∈ b.events) :
    ∃ t, Γ.1.constType ((b.localReader ids).slot id) u.val t 0 := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate b.evaluated.decoded layout.stores
    b.evaluated.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have eq : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  have fields := found.fieldsEq
  have rest := (List.cons.inj (List.cons.inj fields).2).2
  rw [rest] at sent
  have bound := (Slot.owner_of_request b.evaluated layout.judgments.declarations.owner sent).rankBound
  exact b.slot_published layout setup arities ok imports points members sent (.inr bound)


theorem typed_at_end (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (sent : ((7, id :: k :: tail), (1 : F)) ∈ b.events) :
    HasType Γ ((b.localReader ids).slot id) := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate b.evaluated.decoded layout.stores
    b.evaluated.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have eq : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  rw [(List.cons.inj found.fieldsEq).2] at sent
  obtain ⟨_, typed⟩ := b.slot_at_end layout setup arities ok imports points members sent
  exact ⟨_, _, _, typed⟩

/-- At the final cut every head is published. Hence all observations
come directly from the admitted context. -/
theorem reads_at_end (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (tables : b.Metadata ids Γ) : b.Reads ids Γ Γ := by
  refine ⟨tables, agrees_self Γ, rfl, rfl, rfl, Point.quotientKinds ok.reaches,
    ok.publicSlots _ _, ok.exprPrivacy, ?_, ?_, ?_, ?_⟩
  · intro i code rest read
    have typed := b.typed_at_end layout setup arities ok imports points members read
    exact (b.published_kind layout setup ok read typed).1
  · intro i rest read
    have typed := b.typed_at_end layout setup arities ok imports points members read
    exact (b.published_kind layout setup ok read typed).2.2 rfl
  · intro i cls elim sent
    obtain ⟨_, _, _, _, row, _⟩ :=
      NatOp.record_of_request b.evaluated layout.judgments.primitives setup.pins sent
    exact b.published_natOp layout setup ok tables.names sent
      (b.typed_at_end layout setup arities ok imports points members
        (Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row))
  · intro i kind arity rest fields slot _
    obtain ⟨t, fact⟩ := b.slot_at_end layout setup arities ok imports points members slot
    exact arity_of_admits ok.reaches fact

def FinalTables (ids : Assignment) : Prop :=
  ∀ {ds Γ}, Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds (2 ^ 28) → b.Members ids ds (2 ^ 28) → b.Metadata ids Γ

end VLean.K.History.Batch
