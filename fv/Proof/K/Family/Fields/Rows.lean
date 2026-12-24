import Proof.K.Family.Fields.Compare
import Proof.K.Family.Fields.Contains
import Proof.K.Levels.Predicates
import Spec.Rules.Families.Opening

/-! One live row of `family-fields-prop` or `family-fields-snoc`, read in the
batch that contains it. The two rules share all premises but the last. The
rank of every premise is bounded first, and only then is the judgment
hypothesis, which holds below the row's own rank, applied to it. -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl Core Core.Families Expressions
open Judgment (Routing)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (smaller optionalRed array_nil array_snoc)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

/-- The provider of a field request range-checks its rank. -/
theorem fields_bound (batch : Batch key params pvs heights traces events)
    (checked : checkFields key = true) {block fields domains indices l erasable rank : F}
    (sent : ((66, [block, fields, domains, indices, l, erasable, rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request batch checked (by decide : 66 ≠ 2) sent
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    rw [← payload.2.2.2.2.2.2]
    exact live.natBound (by decide)

theorem sort_read (store : Store key params pvs heights traces events d) {start : Nat}
    (sent : Judgment.Application.ExprRequest events r start) (tag : cell r.cur (start + 1) = 2) :
    readExpr d traces (cell r.cur start) = .sort (d.readLevel (cell r.cur (start + 2))) := by
  obtain ⟨row, same, kind, u, _⟩ := store.read_ctor sent.fields
  simpa [construct, kind, u, tag] using same

theorem local_read (store : Store key params pvs heights traces events d) {start : Nat}
    (sent : Judgment.Application.ExprRequest events r start) (tag : cell r.cur (start + 1) = 1) :
    ∃ depth A, readExpr d traces (cell r.cur start) = .fvar depth A := by
  obtain ⟨row, same, kind, _⟩ := store.read_ctor sent.fields
  rw [tag] at kind
  exact ⟨_, _, by simpa [construct, kind] using same⟩

/-- The zero flag of a level record says whether the level normalizes to zero. -/
theorem zero_flag (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) {id kind x y lpb zero positive : F}
    (sent : ((4, [id, kind, x, y, lpb, zero, positive]), (1 : F)) ∈ events) :
    zero = flag (Levels.read traces id).isZero := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨row, _, eq, den⟩ := (Arrays.levels batch levels).lookup batch.decoded batch.stores
    batch.evaluation balance ext sent
  simp only [List.cons.injEq, and_true] at eq
  exact eq.2.2.2.2.1.trans den.isZero

/-- The meaning of one step row. The premise [3] of the snoc rule and the
zero test of the prop rule are read separately. -/
structure Step (events : List Event) (d : Decoders) (traces : List (Option Trace)) (Γ : Context)
    (r : Frame) : Prop where
  previous : ((66, [cell r.cur 21, cell r.cur 59, cell r.cur 69, cell r.cur 76, cell r.cur 52,
    cell r.cur 66, cell r.cur 109]), (1 : F)) ∈ events
  previousBefore : (cell r.cur 109).val < (cell r.cur 104).val
  fields : entries traces (cell r.cur 45) = entries traces (cell r.cur 59) ++ [cell r.cur 95]
  domains : Arrays.readArray d traces (cell r.cur 28) =
    Arrays.readArray d traces (cell r.cur 69) ++ [readExpr d traces (cell r.cur 3)]
  isLocal : ∃ depth A, readExpr d traces (cell r.cur 95) = .fvar depth A
  formed : HasSort Γ (readExpr d traces (cell r.cur 3)) (d.readLevel (cell r.cur 38))
  erasable : ∀ {before : Bool}, cell r.cur 66 = flag before →
    cell r.cur 35 = flag (before && ((d.readLevel (cell r.cur 38)).isZero ||
      decide (cell r.cur 95 ∈ entries traces (cell r.cur 76))))

theorem step_of_active (h : Active params events m r) (shape : m = prop ∨ m = snoc)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevel = Levels.read traces) (levels : Levels.checkAir key = true)
    (checked : checkFields key = true) (contains : Nested.RootWalk.checkContains key = true)
    (routing : Routing key params pvs traces events)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur 104).val) : Step events d traces Γ r := by
  have own : LevelNorm.natural m.selector 104 ∈ m.splits := by
    rcases shape with rfl | rfl <;> decide
  have previous : ((66, [cell r.cur 21, cell r.cur 59, cell r.cur 69, cell r.cur 76,
      cell r.cur 52, cell r.cur 66, cell r.cur 109]), (1 : F)) ∈ events :=
    h.request (bus := 66) (message := [c 21, c 59, c 69, c 76, c 52, c 66, c 109])
      (by rcases shape with rfl | rfl <;> decide)
  have check : ((18, [cell r.cur 3, cell r.cur 12, cell r.cur 112]), (1 : F)) ∈ events :=
    h.request (bus := 18) (message := [c 3, c 12, c 112])
      (by rcases shape with rfl | rfl <;> decide)
  have member : ((68, [cell r.cur 76, cell r.cur 95, cell r.cur 92]), (1 : F)) ∈ events :=
    h.request (bus := 68) (message := [c 76, c 95, c 92])
      (by rcases shape with rfl | rfl <;> decide)
  obtain ⟨checkBound, checkProvider⟩ := routing.ranked (bus := 18)
    (pre := [cell r.cur 3, cell r.cur 12]) (by decide) check
  have checkBefore : (cell r.cur 112).val < (cell r.cur 104).val :=
    smaller h (gate := c m.selector) own (split := by rcases shape with rfl | rfl <;> decide) h.live
      checkBound
  have reduces : Reduces Γ (readExpr d traces (cell r.cur 12))
      (readExpr d traces (cell r.cur 83)) :=
    optionalRed (d := d) h routing (site := sortSite) (parent := 104)
      (by rcases shape with rfl | rfl <;> decide) (by rcases shape with rfl | rfl <;> decide) own
      (by rcases shape with rfl | rfl <;> decide) below
  have sort := sort_read store (h.expr (start := 83) (by rcases shape with rfl | rfl <;> decide))
    (h.column (rhs := k 2) (by rcases shape with rfl | rfl <;> decide))
  rw [h.column (col := 85) (rhs := c 38) (by rcases shape with rfl | rfl <;> decide)] at sort
  rw [sort] at reduces
  refine ⟨previous, smaller h (gate := c m.selector) own
      (by rcases shape with rfl | rfl <;> decide) h.live
      (fields_bound store.batch checked previous), ?_, ?_, ?_, ?_, ?_⟩
  · exact (entries_snoc h store (start := 45) (by rcases shape with rfl | rfl <;> decide)
      (h.column (rhs := k 1) (by rcases shape with rfl | rfl <;> decide))
      (h.column (rhs := c 59) (by rcases shape with rfl | rfl <;> decide))
      (h.column (rhs := c 95) (by rcases shape with rfl | rfl <;> decide))).2
  · exact array_snoc h store (start := 28) (by rcases shape with rfl | rfl <;> decide)
      (h.column (rhs := k 1) (by rcases shape with rfl | rfl <;> decide))
      (h.column (rhs := c 69) (by rcases shape with rfl | rfl <;> decide))
      (h.column (rhs := c 3) (by rcases shape with rfl | rfl <;> decide))
  · exact local_read store (h.expr (start := 95) (by rcases shape with rfl | rfl <;> decide))
      (h.column (rhs := k 1) (by rcases shape with rfl | rfl <;> decide))
  · exact ⟨_, below.check checkBefore checkProvider, reduces⟩
  · intro before earlier
    have zero := zero_flag store.batch levels
      (h.record (bus := 4) (start := 38) (width := 7) (by rcases shape with rfl | rfl <;> decide))
    have visible := contains_value store contains member
    have value : cell r.cur 35 = cell r.cur 66 *
        (cell r.cur 43 + cell r.cur 92 + cell r.cur 43 * cell r.cur 92 * -1) := by
      rcases shape with rfl | rfl
      · have either := h.poly (e := c 43 *ₑ c 92 -ₑ c 121) (by decide)
        have all := h.poly
          (e := c 66 *ₑ (c 43 +ₑ c 92 +ₑ c 121 *ₑ k (-1)) -ₑ c 122) (by decide)
        have out := h.column (col := 35) (rhs := c 122) (by decide)
        simp only [total] at either all out
        rw [out, show cell r.cur 43 * cell r.cur 92 = cell r.cur 121 by grind]
        grind
      · have either := h.poly (e := c 43 *ₑ c 92 -ₑ c 124) (by decide)
        have all := h.poly
          (e := c 66 *ₑ (c 43 +ₑ c 92 +ₑ c 124 *ₑ k (-1)) -ₑ c 125) (by decide)
        have out := h.column (col := 35) (rhs := c 125) (by decide)
        simp only [total] at either all out
        rw [out, show cell r.cur 43 * cell r.cur 92 = cell r.cur 124 by grind]
        grind
    rw [value, earlier, reader, zero, visible, flag_or, flag_and]

/-- The result universe of the prop rule is zero. -/
theorem prop_zero (h : Active params events prop r)
    (batch : Batch key params pvs heights traces events) (levels : Levels.checkAir key = true)
    (predicates : Levels.Predicates.checkInventory key = true) :
    Zero (Levels.read traces (cell r.cur 52)) :=
  Levels.Predicates.zero_of_request batch levels predicates
    (h.request (bus := 16) (message := [c 52]) (by decide))

/-- The field's universe in the snoc rule is at most the result universe. The
premise's rank is below the row's. -/
theorem snoc_leq (h : Active params events snoc r)
    (batch : Batch key params pvs heights traces events) (checked : checkComparisons key = true)
    (reads : LevelReads traces events) (imports : ImportedLeq params traces events) :
    (cell r.cur 121).val < (cell r.cur 104).val ∧
    Leq (Levels.read traces (cell r.cur 38)) (Levels.read traces (cell r.cur 52)) := by
  have sent : ((22, [cell r.cur 38, 0, cell r.cur 52, 0, cell r.cur 121]), (1 : F)) ∈ events :=
    h.request (bus := 22) (message := [c 38, k 0, c 52, k 0, c 121]) (by decide)
  exact ⟨smaller h (gate := c 2) (parent := 104) (by decide) (by decide) h.live
    (comparison_bound batch checked sent), leq_of_request batch checked reads imports sent⟩

end VLean.K.Family.Fields
