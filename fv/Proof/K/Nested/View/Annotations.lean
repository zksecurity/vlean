import Proof.K.Nested.View.Rows
import Proof.K.Slot.Owner
import Proof.K.Address
import Spec.TermAdmission.Reserved

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core.Admission.Reserved
open Judgment.Normal (Active record)
open LevelNorm (on eq)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "p" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The actual slot read of the annotation row, with its publication rank. -/
def EarlierSlot (events : List Event) (id : F) (first : Nat) : Prop :=
  ∃ kind u ty v hv ax rank tail,
    ((7, id :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events ∧
    rank.val < first

/-- Only slots read at a rank before the block need names in its history. -/
structure AnnotationPins (params : Array F) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders)
    (names : History) (first : Nat) : Prop where
  signed : ∀ start ∈ [1552,1584,1616,1648], ∀ j < 8,
    cell params (start+1+2*j) = -cell params (start+2*j)
  optParam : ∀ id, EarlierSlot events id first →
    Address.read traces id = ExportCore.paramDigest params 1552 →
    names (d.slot id) = some (.str .anonymous "optParam")
  autoParam : ∀ id, EarlierSlot events id first →
    Address.read traces id = ExportCore.paramDigest params 1584 →
    names (d.slot id) = some (.str .anonymous "autoParam")
  outParam : ∀ id, EarlierSlot events id first →
    Address.read traces id = ExportCore.paramDigest params 1616 →
    names (d.slot id) = some (.str .anonymous "outParam")
  semiOutParam : ∀ id, EarlierSlot events id first →
    Address.read traces id = ExportCore.paramDigest params 1648 →
    names (d.slot id) = some (.str .anonymous "semiOutParam")

variable {params : Array F} {events : List Event} {r : Frame} {row : LevelNorm.Member}

/-- Each nonzero output gate proves that the previous gate and the current
comparison bit were nonzero. The gated product therefore certifies the
comparison at this limb. -/
private theorem annotationDigest (live : Active params events row r) {start bit aux : Nat}
    (signed : ∀ j < 8, cell params (start+1+2*j) = -cell params (start+2*j))
    (base : on row.selector ((p (start+1) +ₑ c 106) *ₑ c bit) ∈ row.zeros)
    (baseGate : eq row.selector bit (c (bit+2)) ∈ row.zeros)
    (gates : ∀ j : Fin 7, on row.selector
      ((c (bit+3*j.val+2) *ₑ c (bit+3*j.val+3)) -ₑ c (bit+3*j.val+5)) ∈ row.zeros)
    (enabled : ∀ j : Fin 7, ((c row.selector *ₑ c (bit+3*j.val+2)) *ₑ c (aux+2*j.val)) ∈ row.zeros)
    (product : ∀ j : Fin 7, on row.selector
      (((p (start+3+2*j.val) +ₑ c (107+j.val)) *ₑ c (bit+3*j.val+3)) -ₑ c (aux+2*j.val)) ∈ row.zeros)
    (hit : cell r.cur (bit+23) ≠ 0) : L.cols r.cur 106 8 = ExportCore.paramDigest params start := by
  have prefixMatch : ∀ i ≤ 7, cell r.cur (bit+3*i+2) ≠ 0 →
      ∀ j ≤ i, cell r.cur (106+j) = cell params (start+2*j) := by
    intro i
    induction i with
    | zero =>
      intro _ active j hj
      have j0 : j = 0 := by omega
      subst j
      have same := live.column baseGate
      have prod := live.poly base
      simp only [total, signed 0 (by decide : 0 < 8), Nat.mul_zero, Nat.add_zero] at same prod ⊢
      have nonzero : cell r.cur bit ≠ 0 := by rwa [same]
      have difference := ((babyBear_mul_eq_zero _ _).mp prod).resolve_right nonzero
      grind
    | succ i ih =>
      intro small active j hj
      let idx : Fin 7 := ⟨i, by omega⟩
      have gate := live.poly (gates idx)
      have read := live.zero (enabled idx)
      have prod := live.poly (product idx)
      simp only [total, idx, live.live, Fin.one_mul] at gate read prod
      have outEq : cell r.cur (bit+3*i+2) * cell r.cur (bit+3*i+3) = cell r.cur (bit+3*i+5) := by grind
      have colEq : bit + 3 * (i+1) + 2 = bit + 3*i + 5 := by omega
      rw [colEq, ← outEq] at active
      have prev : cell r.cur (bit+3*i+2) ≠ 0 := fun h => active (by rw [h]; exact Fin.zero_mul _)
      have current : cell r.cur (bit+3*i+3) ≠ 0 := fun h => active (by rw [h]; exact Fin.mul_zero _)
      by_cases last : j ≤ i
      · exact ih (by omega) prev j last
      · have jEq : j = i+1 := by omega
        have auxZero := ((babyBear_mul_eq_zero _ _).mp read).resolve_left prev
        rw [auxZero, sub_zero] at prod
        have difference := ((babyBear_mul_eq_zero _ _).mp prod).resolve_right current
        have neg := signed (i+1) (by omega)
        have eq1 : start + 3 + 2*i = start + 1 + 2*(i+1) := by omega
        have eq2 : 107+i = 106+(i+1) := by omega
        rw [eq1, eq2, neg] at difference
        rw [jEq]
        grind
  apply List.ext_getElem (by simp [ExportCore.paramDigest])
  intro j hj _
  have small : j ≤ 7 := by
    have lt : j < 8 := by simpa using hj
    omega
  simpa only [L.cols, ExportCore.paramDigest, List.getElem_map, List.getElem_range,
    List.getElem_range', Nat.one_mul] using prefixMatch 7 (by decide) hit j small

private theorem annotationChoice (live : Active params events row r)
    (sum : on row.selector (c 147 +ₑ c 171 -ₑ k 1) ∈ row.zeros) :
    cell r.cur 147 ≠ 0 ∨ cell r.cur 171 ≠ 0 := by
  have h := live.poly sum
  simp only [total] at h
  by_cases left : cell r.cur 147 = 0
  · right
    intro right
    rw [left, right] at h
    exact (by decide : (0 : F) + 0 - 1 ≠ 0) h
  · exact .inl left

private theorem annotationRank {key : OracleCircuit} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)}
    (batch : Batch key params pvs heights traces events) (owner : Slot.checkOwner key = true)
    (live : Active params events row r)
    (slot : record row.selector 7 90 24 ∈ row.reads)
    (first : LevelNorm.natural row.selector 114 ∈ row.splits)
    (gap : splitAt row.selector ((k (-1) +ₑ (c 97 *ₑ k (-1))) +ₑ c 114) 122 ∈ row.splits) :
    EarlierSlot events (cell r.cur 90) (cell r.cur 114).val ∧
      Address.read traces (cell r.cur 90) = L.cols r.cur 106 8 := by
  have readSlot := live.record slot
  change ((7, cell r.cur 90 :: cell r.cur 91 :: cell r.cur 92 :: cell r.cur 93 :: cell r.cur 94 ::
    cell r.cur 95 :: cell r.cur 96 :: cell r.cur 97 :: _), (1 : F)) ∈ events at readSlot
  have rank := (Slot.owner_of_request batch owner readSlot).rankBound
  exact ⟨⟨_, _, _, _, _, _, _, _, readSlot, (Range.lt28 rank (live.natBound first) (live.bound gap live.live)
    (by simp only [splitAt, total]; grind)).1⟩, Address.read_slot batch readSlot⟩

theorem annRole_of_request {key : OracleCircuit} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {d : Decoders}
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (owner : Slot.checkOwner key = true)
    {b first i u : F} {names : History}
    (pins : AnnotationPins params traces events d names first.val)
    (sent : ((247, [b, first, i, u]), (1 : F)) ∈ events) :
    annotations names (d.slot i) = some u.val := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider batch checked (rows := bus247) (by simp [buses]) (by decide) sent
  simp only [bus247, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [annRoleTwo, annRoleOne, View.member, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
    obtain ⟨rank, address⟩ := annotationRank batch owner live (by decide) (by decide) (by decide)
    rcases annotationChoice live (by decide) with left | right
  · have pin := annotationDigest live (start := 1552) (bit := 124) (aux := 473)
      (pins.signed _ (by decide)) (by decide) (by decide)
      (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
      (by intro j; fin_cases j <;> decide) left
    simp [annotations, pins.optParam _ rank (address.trans pin)]
  · have pin := annotationDigest live (start := 1584) (bit := 148) (aux := 487)
      (pins.signed _ (by decide)) (by decide) (by decide)
      (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
      (by intro j; fin_cases j <;> decide) right
    simp [annotations, pins.autoParam _ rank (address.trans pin)]
  · have pin := annotationDigest live (start := 1616) (bit := 124) (aux := 473)
      (pins.signed _ (by decide)) (by decide) (by decide)
      (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
      (by intro j; fin_cases j <;> decide) left
    simp [annotations, pins.outParam _ rank (address.trans pin)]
  · have pin := annotationDigest live (start := 1648) (bit := 148) (aux := 487)
      (pins.signed _ (by decide)) (by decide) (by decide)
      (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
      (by intro j; fin_cases j <;> decide) right
    simp [annotations, pins.semiOutParam _ rank (address.trans pin)]

end VLean.K.Nested.View
