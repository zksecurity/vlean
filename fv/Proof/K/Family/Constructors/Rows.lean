import Proof.K.Family.Constructors.Inventory
import Proof.K.Judgment.Stuck.Concat
import Proof.K.Nested.Levels.Rows

/-! The stored records of a selected direct row. Each lemma reads one record
whose identifier and fields may sit in different columns. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions
open LevelNorm (Member on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

/-- A record request at a selected row, with its fields as cells. -/
theorem fields_of_live (live : Active params events m r) {bus width id start : Nat}
    (mem : fieldsAt bus width m.selector id start ∈ m.reads) :
    ((bus, cell r.cur id :: L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [L.cols, List.map_cons, List.map_map, Function.comp_def, total] using live.request mem

/-- The expression at column `id`, whose record starts at column `start`. -/
theorem node_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads) :
    ∃ row : Array F, readExpr d traces (cell r.cur id) =
        construct d (readExpr d traces) (cell r.cur id) row ∧
      cell row 9 = cell r.cur start ∧ cell row 10 = cell r.cur (start+1) ∧
      cell row 11 = cell r.cur (start+2) ∧ cell row 12 = cell r.cur (start+3) :=
  store.batch.unit_constructor store.expressions store.agrees (fields_of_live live mem)

theorem node_bvar (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : on m.selector (c start) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) = .bvar (cell r.cur (start+1)).val := by
  obtain ⟨row, same, ht, hx, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 0 := live.poly (e := c start) tag
  simpa [construct, ht, hx, kind] using same

theorem node_sort (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 2) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) = .sort (d.readLevel (cell r.cur (start+1))) := by
  obtain ⟨row, same, ht, hx, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 2 := live.column (rhs := k 2) tag
  simpa [construct, ht, hx, kind] using same

theorem node_const (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 3) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) =
      .const (d.slot (cell r.cur (start+1))) (d.readLevels (cell r.cur (start+2))) := by
  obtain ⟨row, same, ht, hx, hy, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 3 := live.column (rhs := k 3) tag
  simpa [construct, ht, hx, hy, kind] using same

theorem node_app (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 4) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) =
      .app (readExpr d traces (cell r.cur (start+1))) (readExpr d traces (cell r.cur (start+2))) := by
  obtain ⟨row, same, ht, hx, hy, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 4 := live.column (rhs := k 4) tag
  simpa [construct, ht, hx, hy, kind] using same

theorem node_lam (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 5) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) =
      .lam (readExpr d traces (cell r.cur (start+1))) (readExpr d traces (cell r.cur (start+2))) := by
  obtain ⟨row, same, ht, hx, hy, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 5 := live.column (rhs := k 5) tag
  simpa [construct, ht, hx, hy, kind] using same

theorem node_pi (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 6) ∈ m.zeros) :
    readExpr d traces (cell r.cur id) =
      .pi (readExpr d traces (cell r.cur (start+1))) (readExpr d traces (cell r.cur (start+2))) := by
  obtain ⟨row, same, ht, hx, hy, _⟩ := node_of_live store live mem
  have kind : cell r.cur start = 6 := live.column (rhs := k 6) tag
  simpa [construct, ht, hx, hy, kind] using same

/-- The cached loose bound, free bound and level bound of a stored expression. -/
theorem node_attributes (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : node m.selector id start ∈ m.reads) :
    Attributes (readExpr d traces (cell r.cur id)) (cell r.cur (start+4)) (cell r.cur (start+5))
      (cell r.cur (start+6)) :=
  store.batch.unit_attributes store.expressions store.agrees (fields_of_live live mem)

/-- The length and the last step of the expression array at column `id`. -/
theorem list_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : list m.selector id start ∈ m.reads) :
    (Arrays.readArray d traces (cell r.cur id)).length = (cell r.cur (start+3)).val ∧
      (cell r.cur (start+3)).val < 2 ^ 28 ∧
      ((cell r.cur start = 0 ∧ Arrays.readArray d traces (cell r.cur id) = []) ∨
        (cell r.cur start = 1 ∧ (cell r.cur (start+1)).val < (cell r.cur id).val ∧
          Arrays.readArray d traces (cell r.cur id) = Arrays.readArray d traces (cell r.cur (start+1)) ++
            [readExpr d traces (cell r.cur (start+2))])) := by
  obtain ⟨length, bound, _, step⟩ := Arrays.expression_array store.batch store.expressions store.arrays
    store.agrees (fields_of_live live mem)
  exact ⟨length, bound, step⟩

theorem list_nil (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : list m.selector id start ∈ m.reads)
    (tag : on m.selector (c start) ∈ m.zeros) : Arrays.readArray d traces (cell r.cur id) = [] := by
  have off : cell r.cur start = 0 := live.poly (e := c start) tag
  rcases (list_of_live store live mem).2.2 with ⟨_, nil⟩ | ⟨one, _⟩
  · exact nil
  · exact absurd (off.symm.trans one) (by decide)

theorem list_snoc (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : list m.selector id start ∈ m.reads)
    (tag : eq m.selector start (k 1) ∈ m.zeros) :
    (cell r.cur (start+1)).val < (cell r.cur id).val ∧
      Arrays.readArray d traces (cell r.cur id) = Arrays.readArray d traces (cell r.cur (start+1)) ++
        [readExpr d traces (cell r.cur (start+2))] := by
  have on : cell r.cur start = 1 := live.column (rhs := k 1) tag
  rcases (list_of_live store live mem).2.2 with ⟨off, _⟩ | ⟨_, snoc⟩
  · exact absurd (off.symm.trans on) (by decide)
  · exact snoc

/-- The length of the level array at column `id`. -/
theorem levels_length (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {id start : Nat} (mem : levels m.selector id start ∈ m.reads) :
    (Arrays.readLevels traces (cell r.cur id)).length = (cell r.cur (start+3)).val ∧
      (cell r.cur (start+3)).val < 2 ^ 28 := by
  have view := Arrays.view (b := .level) store.batch store.arrays (fields_of_live live mem)
  exact ⟨by simpa [Arrays.readLevels] using view.length, view.bound⟩

/-- The value of `-1 + x` for a positive `x`. -/
theorem pred_val {x : F} (pos : 0 < x.val) : (-1 + x).val = x.val - 1 := by
  have := x.isLt
  rw [Fin.val_add]
  change (2013265920 + x.val) % 2013265921 = _
  omega

theorem succ_val {x : F} (small : x.val < 2 ^ 28) : (1 + x).val = x.val + 1 := by
  rw [Fin.val_add]
  change (1 + x.val) % 2013265921 = _
  omega

theorem sub_val {x y : F} (le : x.val ≤ y.val) : (x * -1 + y).val = y.val - x.val := by
  have := x.isLt
  have := y.isLt
  have shape : x * -1 + y = y - x := by grind
  rw [shape, Fin.sub_def]
  change (2013265921 - x.val + y.val) % 2013265921 = _
  omega

/-- A slot record: kind, universe count, type, value flag, rank and name. -/
def SlotAt (events : List Event) (id kind nu ty hasValue rank : F) (name : List F) : Prop :=
  name.length = 8 ∧ ∃ value ax address,
    ((7, id :: kind :: nu :: ty :: value :: hasValue :: ax :: rank :: (name ++ address)), (1 : F)) ∈ events

theorem slot_of_live (live : Active params events m r) {id start : Nat}
    (mem : slot m.selector id start ∈ m.reads) :
    SlotAt events (cell r.cur id) (cell r.cur start) (cell r.cur (start+1)) (cell r.cur (start+2))
      (cell r.cur (start+4)) (cell r.cur (start+6)) (L.cols r.cur (start+7) 8) := by
  refine ⟨by simp [L.cols], cell r.cur (start+3), cell r.cur (start+5), L.cols r.cur (start+15) 8, ?_⟩
  exact fields_of_live live mem

/-- Two requests for one slot see the same record. -/
theorem SlotAt.agree (store : Store key params pvs heights traces events d) {id : F}
    {kind nu ty hasValue rank kind' nu' ty' hasValue' rank' : F} {name name' : List F}
    (left : SlotAt events id kind nu ty hasValue rank name)
    (right : SlotAt events id kind' nu' ty' hasValue' rank' name') :
    kind = kind' ∧ nu = nu' ∧ ty = ty' ∧ hasValue = hasValue' ∧ rank = rank' ∧ name = name' := by
  obtain ⟨long, value, ax, address, sent⟩ := left
  obtain ⟨long', value', ax', address', sent'⟩ := right
  obtain ⟨_, balance, external⟩ := store.batch.balance
  have same := Stores.lookup_agree store.batch.decoded store.batch.stores store.batch.evaluation balance
    external (by decide : 7 ∈ Stores.storeBuses) sent sent'
  simp only [List.cons.injEq] at same
  obtain ⟨kinds, nus, tys, _, flags, _, ranks, tail⟩ := same
  exact ⟨kinds, nus, tys, flags, ranks, (List.append_inj tail (long.trans long'.symm)).1⟩

end VLean.K.Family.Constructors
