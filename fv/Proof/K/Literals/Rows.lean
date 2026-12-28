import Proof.K.Literals.Layout

set_option autoImplicit false
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

theorem Site.listed (s : Site) : s ∈ sites := by cases s <;> decide

structure Active (key : OracleCircuit) (params : Array F) (events : List Event)
    (s : Site) (a : Air) (r : Frame) (out : List Event) : Prop where
  airAt : key.circuit.airs[s.air]? = some a
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  on : cell r.cur 0 = 1

variable {key : OracleCircuit} {params : Array F} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {s : Site}

theorem row_check (checked : checkInventory key = true)
    (airAt : key.circuit.airs[s.air]? = some a) : s.check a = true := by
  simpa only [airAt, Option.any_some] using
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp checked).1).2 s s.listed

theorem Active.zero (h : Active key params events s a r out) (checked : checkInventory key = true)
    {poly : Swirl.Expr} (mem : Requirement.zero poly ∈ s.requirements) :
    total params r poly = 0 :=
  (row_total h.accepted).1 poly (of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (row_check checked h.airAt)).1 _ mem))

theorem Active.split (h : Active key params events s a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    {gate value : Swirl.Expr} {lo hi : Nat} (mem : Requirement.split gate value lo hi ∈ s.requirements)
    (enabled : total params r gate = 1) :
    (total params r value).val < 2 ^ 28 :=
  (Range.split_of_row bounds h.accepted h.included
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row_check checked h.airAt)).1 _ mem) enabled).2

theorem Active.send (h : Active key params events s a r out) (checked : checkInventory key = true)
    {it : Interaction} (mem : it ∈ s.interactions) : emit params r it ∈ events :=
  h.included _ (L.row_emit h.accepted (List.contains_iff_mem.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (row_check checked h.airAt)).2 _ mem)))

theorem Active.digitReq (h : Active key params events s a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    {i : Nat} (hi : i < s.width) :
    (∀ poly, Requirement.zero poly ∈ s.digitRequirements i → total params r poly = 0) ∧
    (∀ gate value lo hi, Requirement.split gate value lo hi ∈ s.digitRequirements i →
      total params r gate = 1 → (total params r value).val < 2 ^ 28) := by
  have liftReq : ∀ req ∈ s.digitRequirements i, req ∈ s.requirements := by
    intro req hm
    have digit := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hm⟩
    simp only [Site.requirements, List.mem_append, List.mem_cons]
    tauto
  exact ⟨fun _ m => h.zero checked (liftReq _ m),
    fun _ _ _ _ m => h.split checked bounds (liftReq _ m)⟩

theorem Active.expr (h : Active key params events s a r out) (checked : checkInventory key = true) :
    ((3, cell r.cur 1 :: L.cols r.cur 2 8), (1 : F)) ∈ events := by
  have sent := h.send checked (it := exprRequest) (by cases s <;> simp [Site.interactions])
  change ((3, cell r.cur 1 :: L.cols r.cur 2 8), cell r.cur 0) ∈ events at sent
  rwa [h.on] at sent

theorem Active.commit (h : Active key params events .header a r out)
    (checked : checkInventory key = true) :
    ((92, cell r.cur 1 :: L.cols r.cur 217 8), (1 : F)) ∈ events := by
  have sent := h.send checked (it := commitRequest) (by simp [Site.interactions])
  change ((92, cell r.cur 1 :: L.cols r.cur 217 8), cell r.cur 0) ∈ events at sent
  rwa [h.on] at sent

theorem total_minus (left right : Swirl.Expr) :
    total params r (minus left right) = total params r left - total params r right := by
  simp only [minus, total]
  grind

/-- The two kind tests produce complementary header tag bits. -/
theorem Active.kind (h : Active key params events s a r out) (checked : checkInventory key = true) :
    (cell r.cur 2 = 9 ∧ cell r.cur 10 = 1 ∧ cell r.cur 12 = 0) ∨
    (cell r.cur 2 = 10 ∧ cell r.cur 10 = 0 ∧ cell r.cur 12 = 1) := by
  have z9 := h.zero checked (poly := live *ₑ ((k (-9) +ₑ c 2) *ₑ c 10))
    (by simp [Site.requirements, Expressions.zeroTest])
  have z10 := h.zero checked (poly := live *ₑ ((k (-10) +ₑ c 2) *ₑ c 12))
    (by simp [Site.requirements, Expressions.zeroTest])
  have sum := h.zero checked (poly := live *ₑ ((c 10 +ₑ c 12) -ₑ k 1))
    (by simp [Site.requirements, Expressions.zeroTest])
  simp only [live, total, h.on, Fin.one_mul] at z9 z10 sum
  rcases (babyBear_mul_eq_zero _ _).mp z9 with eq | off
  · have code : cell r.cur 2 = 9 := by grind
    have off10 := ((babyBear_mul_eq_zero _ _).mp z10).resolve_left (by rw [code]; decide)
    exact .inl ⟨code, by grind, off10⟩
  · have on10 : cell r.cur 12 = 1 := by grind
    have eq := ((babyBear_mul_eq_zero _ _).mp z10).resolve_right (by rw [on10]; decide)
    exact .inr ⟨by grind, off, on10⟩

def Site.start : Site → Frame → Nat
  | .header, _ => 0
  | .chunk, r => (cell r.cur 14).val

def Site.digits (s : Site) (r : Frame) : Digest :=
  (List.range s.width).map (fun i => cell r.cur (s.digitCol i))

@[simp] theorem Site.digits_length (s : Site) (r : Frame) :
    (s.digits r).length = s.width := by simp [Site.digits]

theorem total_rowCols (start : Nat) :
    (rowCols start).map (total params r) = rowDigest r start := by
  apply List.ext_getElem (by simp [rowCols, rowDigest])
  intro i hi hj
  simp [rowCols, rowDigest, total]

theorem total_digitExprs (s : Site) :
    s.digitExprs.map (total params r) = s.digits r := by
  simp [Site.digitExprs, Site.digits, List.map_map, Function.comp_def, total]

theorem rowDigest_cols (r : Frame) (start : Nat) : rowDigest r start = L.cols r.cur start 8 := by
  apply List.ext_getElem (by simp [rowDigest, L.cols])
  intro i hi hj
  simp [rowDigest, L.cols]

/-- Lift an active 28-bit difference split to an ordinary non-strict comparison. -/
theorem le28 {left right diff : F} (lh : left.val < 2 ^ 28)
    (dh : diff.val < 2 ^ 28) (eq : diff = right - left) :
    left.val ≤ right.val := by
  have sum : left + diff = right := by grind
  have vals := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : left.val + diff.val < 2013265921)] at vals
  exact Nat.le.intro vals

theorem add_small {x y : F} (h : x.val + y.val < 2013265921) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt h]

end VLean.K.Literals
