import Proof.K.AxiomSets.Staged.Layout
import Proof.K.AxiomSets.Expression
import Proof.K.AxiomSets.Points

/-! One publication row. An opening of the set in the slot is an opening of
the set of the block, in both directions, and it bounds the set of the
member's type. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Staged
open Swirl Expressions
open LevelNorm (Member)
open Judgment.Normal (Active record)
open ExportCore (rowDigest)
open VLean.K.AxiomSets.Union (OpensBelow)
open Expression (SlotRecord)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {bound : List J0.Digest} {m : Member} {p : Place} {r : Frame}

/-- A row of the seal's inventory is also a row of this inventory. -/
theorem active_of_row (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (listed : m ∈ rows) {n : Member} (air : n.air = m.air)
    (selector : n.selector = m.selector) {j : Nat}
    (row : Family.Seal.Row key params pvs traces events n j r) : Active params events m r := by
  obtain ⟨a, at_⟩ := row.place
  have content := List.all_eq_true.mp checked m listed
  rw [air] at at_
  rw [at_.1, Option.any_some] at content
  exact (Slot.FamilyIds.row_of_contains batch at_ content (selector ▸ row.active.live)).active

private theorem cols_cons (a : Array F) (start width : Nat) :
    L.cols a start (width + 1) = cell a start :: L.cols a (start + 1) width := by
  simp [L.cols, List.range'_succ]

private theorem cols_digest (r : Frame) (start : Nat) : L.cols r.cur start 8 = rowDigest r start := by
  simp [L.cols, rowDigest, List.range'_eq_map_range, Function.comp_def]

theorem set_read (h : Active params events m r) {start : Nat} (mem : record m.selector 34 start 11 ∈ m.reads) :
    Reads events (cell r.cur start) (cell r.cur (start + 1)) (cell r.cur (start + 2))
      (rowDigest r (start + 3)) := by
  have sent := h.record mem
  rwa [cols_cons, cols_cons, cols_cons, cols_digest] at sent

private theorem request_at (h : Active params events m r) {bus id start width : Nat}
    (mem : recordAt m.selector bus id start width ∈ m.reads) :
    ((bus, cell r.cur id :: L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [L.cols, List.map_cons, List.map_map, Function.comp_def, total] using h.request mem

theorem set_read_at (h : Active params events m r) {id start : Nat}
    (mem : recordAt m.selector 34 id start 10 ∈ m.reads) :
    Reads events (cell r.cur id) (cell r.cur start) (cell r.cur (start + 1))
      (rowDigest r (start + 2)) := by
  have sent := request_at h mem
  rwa [cols_cons, cols_cons, cols_digest] at sent

theorem expr_set_at (h : Active params events m r) {id start : Nat}
    (mem : recordAt m.selector 3 id start 8 ∈ m.reads) :
    ExprSet events (cell r.cur id) (cell r.cur (start + 7)) :=
  ⟨_, _, _, _, _, _, _, request_at h mem⟩

theorem slot_record (h : Active params events m r) {start : Nat} (mem : record m.selector 7 start 24 ∈ m.reads) :
    SlotRecord events (cell r.cur start) (cell r.cur (start + 1)) (cell r.cur (start + 6)) :=
  ⟨_, _, _, _, _, _, h.record mem⟩

/-- Two records with equal digests have the same openings. -/
theorem below_of_equal {id id' len len' flag flag' : F} {digest : J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (left : Reads events id len flag digest) (right : Reads events id' len' flag' digest)
    (below : OpensBelow events log id bound) : OpensBelow events log id' bound := by
  obtain ⟨_, _, _, addresses, read, opening, sorted, inside⟩ := below
  have same := (reads_agree batch inventory order read left).2.2
  exact ⟨_, _, _, addresses, right, same ▸ opening, sorted, inside⟩

/-- The set in the slot and the set of the block have one opening. -/
theorem own_iff (batch : Batch key params pvs heights traces events)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (h : Active params events p.rule r) :
    OpensBelow events log (cell r.cur (p.slot + 6)) bound ↔ OpensBelow events log (cell r.cur p.set) bound := by
  have block := set_read h (start := p.set) (by simp [Place.rule, Slot.FamilyIds.rule, Place.reads])
  have own := set_read_at h (id := p.slot + 6) (start := p.own)
    (by simp [Place.rule, Slot.FamilyIds.rule, Place.reads])
  have same : rowDigest r (p.own + 2) = rowDigest r (p.set + 3) :=
    List.map_congr_left fun i mem => h.column (rhs := .cur (p.set + 3 + i))
      (List.mem_map.mpr ⟨i, mem, rfl⟩)
  rw [same] at own
  exact ⟨below_of_equal batch inventory order own block, below_of_equal batch inventory order block own⟩

/-- A set that absorbs the set of an expression bounds it. -/
theorem expr_below (batch : Batch key params pvs heights traces events) (checks : Checks key)
    (setup : SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (h : Active params events m r) {set other : Nat} {id : F}
    (listed : absorbs m.selector set other ∈ m.reads) (expr : ExprSet events id (cell r.cur other))
    (below : OpensBelow events log (cell r.cur set) bound) : ExprBelow events log id bound :=
  ⟨_, expr, (Expression.below_of_union batch checks.inventory checks.order checks.prefixes checks.unions
    setup signed compress good (h.request listed) below).2.1⟩

theorem type_below (batch : Batch key params pvs heights traces events) (checks : Checks key)
    (setup : SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log) (h : Active params events p.rule r)
    (below : OpensBelow events log (cell r.cur p.set) bound) :
    ExprBelow events log (cell r.cur (p.slot + 3)) bound :=
  expr_below batch checks setup signed compress good h
    (by simp [Place.rule, Slot.FamilyIds.rule, Place.reads] : absorbs _ p.set (p.type + 7) ∈ _)
    (expr_set_at h (by simp [Place.rule, Slot.FamilyIds.rule, Place.reads])) below

/-- The computation rule of a constructor row. -/
theorem rhs_below (batch : Batch key params pvs heights traces events) (checks : Checks key)
    (setup : SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log) (h : Active params events equation r)
    (below : OpensBelow events log (cell r.cur 20) bound) : ExprBelow events log (cell r.cur 368) bound :=
  expr_below batch checks setup signed compress good h (by decide : absorbs 1 20 376 ∈ equation.reads)
    ⟨_, _, _, _, _, _, _, h.record (bus := 3) (start := 368) (width := 9) (by decide)⟩ below

end VLean.K.AxiomSets.Staged
