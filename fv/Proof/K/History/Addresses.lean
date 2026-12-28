import Proof.K.History.PublishedKinds
import Proof.K.History.PointKinds

/-! Read the kind and primitive class from the same address in all batches.
No declaration needs to be present in a prefix merely because a later
row in the batch has read its slot. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions ExportCore
open Slot.Kind (tag packageKind)
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private not_fact from Proof.K.Slot.Kind.Point

noncomputable def codeAt (log : Log) (address : Digest) : F :=
  if tag log address ∈ ([48,49,50,51] : List F) then tag log address - 48
  else packageKind log address

noncomputable def Assignment.address (ids : Assignment) : Nat → Digest := Function.invFun ids.slot

theorem Assignment.address_slot (ids : Assignment) (d : Digest) : ids.address (ids.slot d) = d :=
  Function.leftInverse_invFun ids.distinct d

variable {key : OracleCircuit} {params : Array F} {log : Log}
  {a : Air} {r : Frame} {route : Route} {out events : List Event}

private theorem declaration_tag (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (compress : UnitCompressLogged log events)
    (decl : route.air ∉ [37,39,41,43,45]) :
    tag log (route.entry params r).address ∈ ([48,49,50,51] : List F) ∨
    tag log (route.entry params r).address ∈ ([54,56] : List F) := by
  obtain ⟨_, replay⟩ := setup.replay
  rcases cases_of_listed active.listed with fact | single | quot | block
  · exact (decl fact).elim
  · left
    rw [Slot.Kind.point_address_tag compress setup.good layout.addresses member active single]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at single
    rcases single with eq | eq | eq | eq <;> rw [eq] <;> decide
  · right
    obtain ⟨i, rfl⟩ := Point.Quotient.route_cases active.listed quot
    rw [Point.Quotient.entry_address, ← Point.Quotient.member_address replay]
    unfold Point.Quotient.memberPin Point.Quotient.formerPin
    rw [Slot.Kind.quotient_tag replay setup.good]
    decide
  · right
    obtain ⟨header, payload, first, path⟩ :=
      active.block_address_opening layout.grouped member block replay compress
    have head : header.headD 0 = 54 := by cases header <;> simp_all only [List.head?_nil,
      List.head?_cons, Option.some.injEq, List.headD_cons, reduceCtorEq]
    rw [tag, blocks_of_absorb setup.good path, List.headD_cons, head]
    decide

namespace Batch
variable (b : History.Batch key params log) {id kind : F} {tail : List F}

/-- An imported judgment cannot be used as the producer of a declaration
slot. The four quotient selectors identify their address directly. -/
theorem slot_tag (layout : Layout key) (setup : Setup params log)
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) :
    tag log (Address.read b.w.traces id) ∈ ([48,49,50,51] : List F) ∨
    tag log (Address.read b.w.traces id) ∈ ([54,56] : List F) := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  obtain ⟨_, _, owner⟩ := Slot.Kind.owner b.evaluated inv.owner read
  obtain ⟨route, a, r, out, addr, _, origin⟩ :=
    owner.source b.evaluated inv.sources replay b.logged setup.good b.producers
  rw [addr]
  rcases origin with ⟨_, src, producer⟩ | ⟨_, src⟩
  · rcases Slot.Kind.import_kind b.evaluated layout.importKinds inv.interfaces b.logged setup.good
        (Slot.RecChain.recChain b.evaluated inv.chains b.logged) src read with
      ⟨small, info⟩ | ⟨i, pin, _⟩
    · obtain ⟨_, _, other, _, f, _, _, _, _, _, compress, member, provider, eq⟩ := producer
      rw [eq] at info ⊢
      apply declaration_tag layout setup member provider.active compress
      intro fact
      have clash := Slot.Kind.fact_interface replay setup.good provider fact
      rw [info] at clash
      have : kind = 9 := add_right_cancel (b := (64 : F)) clash
      rw [this] at small
      exact absurd small (by decide)
    · rw [pin, Slot.Kind.quotient_tag replay setup.good]
      decide
  · exact declaration_tag layout setup src.member src.active b.logged (not_fact src.listed)

theorem code_of_slot (layout : Layout key) (setup : Setup params log)
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) :
    codeAt log (Address.read b.w.traces id) = kind := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments.declarations
  unfold codeAt
  split
  · rename_i point
    rw [Slot.Kind.point_kind b.evaluated layout.points inv layout.importKinds layout.grouped
      layout.addresses replay b.logged setup.good b.producers read point, add_sub_cancel_right]
  · rename_i other
    exact (Slot.Kind.package_kind b.evaluated inv layout.importKinds layout.grouped
      layout.groupedSlots layout.addresses layout.groupedExports layout.judgments.arrays
      layout.judgments.get layout.quotientRows (Bool.and_eq_true_iff.mp layout.judgments.constants).2
      (Judgment.Routing.of_batch b.evaluated layout.points.judgments layout.points.ranks)
      replay b.logged setup.good setup.functional b.producers read
      ((b.slot_tag layout setup read).resolve_left other)).symm

theorem code_at_index (layout : Layout key) (setup : Setup params log) (ids : Assignment)
    (read : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) :
    codeAt log (ids.address ((b.localReader ids).slot id)) = kind := by
  change codeAt log (ids.address (ids.slot _)) = _
  rw [ids.address_slot]
  exact b.code_of_slot layout setup read

theorem class_at_index (layout : Layout key) (setup : Setup params log) (ids : Assignment)
    {cls elim : F} (read : ((147, [id, cls, elim]), (1 : F)) ∈ b.events) :
    NatOp.classOf params (ids.address ((b.localReader ids).slot id)) = cls.val ∧
    slotEliminator (codeAt log (ids.address ((b.localReader ids).slot id))) = (elim != 0) := by
  obtain ⟨_, _, k, rest, row, value, flag⟩ :=
    NatOp.record_of_request b.evaluated layout.judgments.primitives setup.pins read
  have slot := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row
  rw [b.code_at_index layout setup ids slot, value, flag, NatOp.val_ofNat_classOf]
  constructor
  · change NatOp.classOf params (ids.address (ids.slot (Address.read b.w.traces id))) = _
    rw [ids.address_slot, NatOp.read_row b.evaluated row]
  · apply Bool.eq_iff_iff.mpr
    simp [slotEliminator, NatOp.flagOf_ne_zero, or_assoc]

end Batch
end VLean.K.History
