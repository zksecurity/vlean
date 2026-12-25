import Proof.K.History.Stage.SealTypes.Inventory
import Proof.K.Family.Common
import Proof.K.Family.Location.Exports

/-! The slots whose last rank is the rank of a staged seal.

The seal admits its rank on bus 131, and this bus has one provider for each
rank. So a direct family, a constructor of such a family, or a member of a
nested block cannot have the rank of the seal. A point and a quotient request
a singleton span, which does not meet the staged span of the seal. The
remaining providers of a declared slot are the rows of the block. Hence every
slot with the last rank of the seal is a slot of its block, and a provisional
type with this last rank starts at `ready`. -/

set_option autoImplicit false
namespace VLean.K.History.Stage.SealTypes
open Swirl J0 Expressions
open Judgment.Normal (Active)
open Judgment.Application (Store)
open Family (Seal.Row Seal.Block Seal.Entry Seal.group Seal.member Seal.ctor Seal.checkInventory)
open Family.Common (Port directs admits_seal admits_direct admission_unique certificate_of_header)
open Family.Location (slots former_mem recursor_mem ctor_mem)
open Nested.Header (RowAt tables_of_read header_read hdr)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {d : Decoders} {r t : Frame} {i j : Nat} {es : List Seal.Entry}

/-- The static checks behind the rows of this file. -/
structure Checks (key : OracleCircuit) : Prop where
  slots : checkInventory key = true
  sealed : Seal.checkInventory key = true
  parents : Family.Parent.checkInventory key = true
  admissions : Family.Common.checkInventory key = true

section Exclusion
variable (checks : Checks key) (batch : Expressions.Batch key params pvs heights traces events)
  (row : Seal.Row key params pvs traces events Seal.group j r)
include checks batch row

omit checks batch in
/-- The unit request for the span of the seal, on its own row. -/
theorem span_of_seal : ((59, [1, cell r.cur 19, cell r.cur 26, cell r.cur 90]), (1 : F)) ∈ events :=
  row.active.request (bus := 59) (message := [k 1, c 19, c 26, c 90]) (by decide)

theorem not_single {q : F} (sent : ((59, [0, 0, q, q]), (1 : F)) ∈ events) : q ≠ cell r.cur 90 := by
  rintro rfl
  have spans := Family.Seal.spans_check checks.sealed
  have own := span_of_seal row
  have bounds := Spans.staged_bounds batch spans own
  exact (by decide : (0 : F) ≠ 1)
    (Spans.intersecting_agree batch spans sent own ⟨le_rfl, bounds.2.1.le⟩).1

/-- No direct family admits the rank of the seal. -/
theorem not_direct {x : Port} (listed : x ∈ directs) {a : Air} (place : RowAt key pvs traces 213 i a t)
    (live : cell t.cur x.gate = 1) : cell t.cur x.rank ≠ cell r.cur 90 := by
  intro same
  have other := (admits_direct (params := params) (events := events) (log := []) checks.admissions
    listed place live).emits
  have own := (admits_seal (log := []) batch checks.sealed row).emits
  rw [same] at other
  have site := admission_unique batch (Family.Seal.header_check checks.sealed) other own
  have away : ∀ x ∈ directs, x.register ≠ 302 := by decide
  exact away x listed (congrArg Nested.Header.Site.register site)

/-- No constructor of a direct family has the rank of the seal. -/
theorem not_child {b : Family.Parent.Block} (h : Active params events (Family.Parent.directChild b) t) :
    cell t.cur b.rank ≠ cell r.cur 90 := by
  have rows := checks.parents
  simp only [Family.Parent.checkInventory, Bool.and_eq_true] at rows
  have asked := h.request (bus := 52)
    (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ Nested.Publication.digest b.root)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨m, among, i, s, own, msg⟩ := Family.Parent.row_of_request batch rows.1.2 (by decide) asked
  obtain ⟨a, place⟩ := own.place
  have live := own.active.live
  simp only [Family.Parent.directParents, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [Family.Parent.directParent, List.map_cons, total,
      List.cons_append, List.nil_append, List.cons.injEq] at msg <;>
    obtain ⟨_, _, _, _, _, _, _, rank, _⟩ := msg <;> rw [← rank]
  · exact not_direct checks batch row (x := Family.Common.positive) (by simp [directs]) place live
  · exact not_direct checks batch row (x := Family.Common.prop) (by simp [directs]) place live

/-- No nested block has the rank of the seal. -/
theorem not_nested {b f q : F} {rest : List F} (sent : ((222, b :: f :: q :: rest), (1 : F)) ∈ events) :
    q ≠ cell r.cur 90 := by
  rintro rfl
  have header := Family.Seal.header_check checks.sealed
  obtain ⟨i, h, T, block, rfl, rfl, _, _⟩ := tables_of_read batch header sent
  have read := header_read batch header block sent rfl
  simp only [hdr, Nested.Header.member, List.map_cons, total, List.cons.injEq, true_and] at read
  obtain ⟨j', s, cert, _, _, rank⟩ := certificate_of_header batch header block
  have list := header
  simp only [Nested.Header.checkInventory, Nested.Header.checkAdmission, Bool.and_eq_true] at list
  have give := cert.emits (n := 1799) (it := Nested.Header.admissionGive) list.1.2.2
  have live : cell s.cur 51 = 1 := cert.active.live
  simp only [emit, Nested.Header.admissionGive, List.map_cons, List.map_nil, total, live, rank,
    ← read.1] at give
  have own := (admits_seal (log := []) batch checks.sealed row).emits
  have site := admission_unique batch header give own
  exact (by decide : (242 : Nat) ≠ 213) (congrArg Nested.Header.Site.air site)

/-- Every declared slot with the last rank of the seal is a slot of its block. -/
theorem slot_of_declared (sealed : Seal.Block key params pvs d traces events r es) {id : F}
    (sent : ((26, [id, cell r.cur 90]), (1 : F)) ∈ events) : id ∈ slots es := by
  obtain ⟨m, among, i, t, own, msg⟩ :=
    Family.Parent.row_of_request batch (Bool.and_eq_true_iff.mp checks.slots).1 (by decide) sent
  obtain ⟨a, place⟩ := own.place
  have h := own.active
  simp only [declared, List.mem_append, List.mem_map] at among
  rcases among with (((⟨s, _, rfl⟩ | among) | ⟨x, among, rfl⟩) | among) | among
  · simp only [Single.rule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    have span := h.request (bus := 59) (message := [k 0, k 0, c s.rank, c s.rank]) List.mem_cons_self
    exact absurd msg.2 (not_single checks batch row span)
  · simp only [staged, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl <;>
      simp only [via, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg <;>
      obtain ⟨rfl, rank⟩ := msg
    · obtain ⟨e, at_, eq⟩ := sealed.member_listed (own.as rfl rfl rfl rfl rfl) rank
      obtain rfl : e.row.2 = t := congrArg Prod.snd eq
      exact former_mem (List.mem_of_getElem? at_)
    · obtain ⟨e, at_, eq⟩ := sealed.member_listed (own.as rfl rfl rfl rfl rfl) rank
      obtain rfl : e.row.2 = t := congrArg Prod.snd eq
      exact recursor_mem (List.mem_of_getElem? at_)
    · obtain ⟨e, l, at_, at', _, _, _, _, _, same⟩ :=
        sealed.ctor_listed (own.as rfl rfl rfl rfl rfl) rank
      exact same ▸ ctor_mem (List.mem_of_getElem? at_) (List.mem_of_getElem? at')
  · have listed : ∀ x ∈ families, x.1 ∈ directs := by decide
    simp only [direct, List.map_cons, List.map_nil, total, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at msg
    exact absurd msg.2 (not_direct checks batch row (listed x among) place h.live)
  · simp only [children, List.mem_map] at among
    obtain ⟨x, _, rfl⟩ := among
    simp only [via, List.map_cons, List.map_nil, total, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at msg
    exact absurd msg.2 (not_child checks batch row (b := x.1) ⟨h.live, h.zero, h.send, h.bound⟩)
  · simp only [nested, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl <;>
      simp only [via, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg <;>
      exfalso
    iterate 2
      · have rank := h.column (col := 236) (rhs := c 163) (List.mem_append_left _ (by decide))
        have scalars := h.request (bus := 222) (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127,
          c 145, c 133, c 151, c 136, c 139, c 148, c 154, c 220, c 226, c 124, c 223])
          (List.mem_append_left _ (by decide))
        exact not_nested checks batch row scalars (rank.symm.trans msg.2)
    · have rank := h.column (col := 234) (rhs := c 152) (List.mem_append_left _ (by decide))
      have scalars := h.request (bus := 222) (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116,
        c 134, c 122, c 140, c 125, c 128, c 137, c 143, c 218, c 224, c 113, c 221])
        (List.mem_append_left _ (by decide))
      exact not_nested checks batch row scalars (rank.symm.trans msg.2)
    · have rank := h.column (col := 258) (rhs := c 179) (List.mem_append_left _ (by decide))
      have scalars := h.request (bus := 222) (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137,
        c 161, c 143, c 167, c 146, c 155, c 164, c 170, c 236, c 251, c 131, c 239])
        (List.mem_append_left _ (by decide))
      exact not_nested checks batch row scalars (rank.symm.trans msg.2)

/-- A provisional type with the last rank of the seal starts at `ready`. -/
theorem ready_of_provisional (sealed : Seal.Block key params pvs d traces events r es) {block id first : F}
    (sent : ((130, [block, id, first, cell r.cur 90]), (1 : F)) ∈ events) : first = cell r.cur 74 := by
  obtain ⟨m, among, i, t, own, msg⟩ :=
    Family.Parent.row_of_request batch (Bool.and_eq_true_iff.mp checks.slots).2 (by decide) sent
  obtain ⟨a, place⟩ := own.place
  have h := own.active
  simp only [provisional, List.mem_append, List.mem_map] at among
  rcases among with (among | ⟨x, among, rfl⟩) | among
  · simp only [stagedStage, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;>
      simp only [via, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg <;>
      obtain ⟨_, _, rfl, rank⟩ := msg
    · obtain ⟨e, at_, eq⟩ := sealed.member_listed (own.as rfl rfl rfl rfl rfl) rank
      obtain rfl : e.row.2 = t := congrArg Prod.snd eq
      exact (sealed.placed e (List.mem_of_getElem? at_)).ready
    · obtain ⟨_, _, _, _, _, owned, _⟩ := sealed.ctor_listed (own.as rfl rfl rfl rfl rfl) rank
      exact owned.ready
  · have shape : ∀ x ∈ familyStage, x.1 ∈ directs ∧ x.2.2.length = 3 := by decide
    obtain ⟨listed, size⟩ := shape x among
    have rank := congrArg (fun l : List F => l[3]?) msg
    simp only [direct, List.map_append, List.map_cons, List.map_nil, total] at rank
    rw [List.getElem?_append_right (by simp [size])] at rank
    simp only [List.length_map, size, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at rank
    exact absurd rank (not_direct checks batch row listed place h.live)
  · simp only [children, List.mem_map] at among
    obtain ⟨x, _, rfl⟩ := among
    simp only [via, List.map_cons, List.map_nil, total, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at msg
    exact absurd msg.2.2.2 (not_child checks batch row (b := x.1) ⟨h.live, h.zero, h.send, h.bound⟩)

end Exclusion

end VLean.K.History.Stage.SealTypes
