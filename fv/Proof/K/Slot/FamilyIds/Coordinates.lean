import Proof.K.Slot.FamilyIds.Rows
import Proof.K.Arrays.Get

/-! The coordinates of a member are small numbers. A row that publishes a
slot provides them, and it checks the range of the index of the member and
of the ordinal of a constructor. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open LevelNorm (Member)
open Judgment.Normal (Active)
open Nested.Header (RowAt emits_of_mem contains)
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame}

theorem index_small (batch : Batch key params pvs heights traces events)
    (get : Arrays.checkGet key = true) {id i x : F}
    (sent : ((8, [id, i, x]), (1 : F)) ∈ events) : i.val < 2 ^ 28 := by
  have audited := List.all_eq_true.mp get Arrays.Kind.expr (by decide)
  obtain ⟨rule, mem, r, h, fields⟩ := Structural.receive batch (by decide) audited sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · change [id, i, x] = [cell r.cur 1, cell r.cur 17, cell r.cur 8] at fields
    simp only [List.cons.injEq, and_true] at fields
    rw [fields.2.1]
    exact h.splitAt (gate := c 0) (value := c 17) (lo := 18) (hi := 19) (by decide) h.live
  · change [id, i, x] = [cell r.cur 1, cell r.cur 17, cell r.cur 8] at fields
    simp only [List.cons.injEq, and_true] at fields
    rw [fields.2.1]
    exact h.splitAt (gate := c 0) (value := c 17) (lo := 18) (hi := 19) (by decide) h.live

/-- The role and the two indices of a member. -/
abbrev Coords := F × F × F

def Coords.Small (x : Coords) : Prop := x.1.val < 2 ^ 28 ∧ x.2.1.val < 2 ^ 28 ∧ x.2.2.val < 2 ^ 28

def Place.at (p : Place) (params : Array F) (r : Frame) : Coords :=
  (p.role, total params r p.member, total params r p.ordinal.expr)

theorem Place.small {p : Place} (listed : p ∈ places)
    (batch : Batch key params pvs heights traces events) (get : Arrays.checkGet key = true)
    (h : Active params events p.rule r) : (p.at params r).Small := by
  refine ⟨?_, ?_, ?_⟩
  · have roles : places.all (fun p => decide (p.role.val < 2 ^ 28)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp roles p listed)
  · show (total params r p.member).val < 2 ^ 28
    unfold Place.member
    cases index : p.index with
    | none => exact show (0 : F).val < 2 ^ 28 by decide
    | some col =>
      exact h.natBound (col := col) (by
        simp only [Place.rule, FamilyIds.rule, index, Option.map_some, Option.toList_some]
        exact List.mem_append_left _ (List.mem_singleton.mpr rfl))
  · show (total params r p.ordinal.expr).val < 2 ^ 28
    cases ordinal : p.ordinal with
    | none => exact show (0 : F).val < 2 ^ 28 by decide
    | natural col =>
      exact h.natBound (col := col) (by
        simp only [Place.rule, FamilyIds.rule, ordinal, Ordinal.splits]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    | entry col =>
      have read := h.request (bus := 8) (message := [c 6, .add (k (-1)) (c col), c 14]) (by
        simp only [Place.rule, FamilyIds.rule, Place.reads, ordinal, Ordinal.reads]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
      exact index_small batch get read

/-- A unit request of a coordinate is answered by a row that publishes the
slot at these coordinates. -/
theorem coordinates_small (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    {q id role i j : F} (sent : ((132, [q, id, role, i, j]), (1 : F)) ∈ events) :
    Coords.Small (role, i, j) := by
  simp only [checkInventory, checkCoordinates, Bool.and_eq_true] at checked
  obtain ⟨_, registers, contents⟩ := checked
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨n, mem, notZero, notOne⟩ := Stores.match_local balance
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) sent
  obtain ⟨s, emits⟩ := emits_of_mem batch.evaluation mem
  obtain ⟨a, r, it, at_, id', member, itAt, eq⟩ := emits.origin batch
  have route := List.all_eq_true.mp (List.all_eq_true.mp registers a member) it
    (List.fst_mem_of_mem_zipIdx itAt)
  have busEq : it.bus = 132 := congrArg (fun e : Event => e.1.1) eq
  have count : total params r it.count = n := congrArg Prod.snd eq
  obtain ⟨out, accepted, _⟩ := at_.checked batch.evaluation
  have zeros := (row_total accepted).1
  simp only [busEq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at route
  rcases route with bit | ⟨p, listed, ⟨air, rfl⟩, gate⟩
  · have bit := Range.requestCountBit_sound bit zeros
    rw [count] at bit
    exact (bit.elim notZero notOne).elim
  have content := List.all_eq_true.mp contents p listed
  rw [id'.symm.trans air] at at_
  rw [at_.1, Option.any_some] at content
  have live := gated_sound gate (selector_bit content zeros) zeros (by
    intro z
    apply notZero
    rw [← count]
    simp only [total] at z ⊢
    rw [z]
    rfl)
  have small := p.small listed batch get (row_of_contains batch at_ content live).active
  have message := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, Place.coordinates, List.map_cons, List.map_nil, List.cons.injEq, and_true] at message
  obtain ⟨_, _, rfl, rfl, rfl⟩ := message
  exact small

end VLean.K.Slot.FamilyIds
