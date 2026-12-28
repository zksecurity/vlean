import Proof.K.Literals.Store


set_option autoImplicit false
set_option maxRecDepth 30000
namespace VLean.K.Literals
open Swirl J0 Expressions
open ExportCore (rowDigest)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {events : List Event}
  {a : Air} {r : Frame} {out : List Event}

theorem Active.digestEq {s : Site} (h : Active key params events s a r out)
    (checked : checkInventory key = true) {gate : Swirl.Expr} {l rcol : Nat}
    (mem : ∀ req ∈ Literals.digestEq gate l rcol, req ∈ s.requirements)
    (on : total params r gate = 1) :
    rowDigest r l = rowDigest r rcol := by
  apply List.ext_getElem (by simp [rowDigest])
  intro i hi _
  have lt : i < 8 := by simpa [rowDigest] using hi
  have z := h.zero checked (mem _ (List.mem_map_of_mem (List.mem_range.mpr lt)))
  change total params r gate * (cell r.cur (l + i) - cell r.cur (rcol + i)) = 0 at z
  rw [on, Fin.one_mul] at z
  simp only [rowDigest, List.getElem_map, List.getElem_range]
  grind

/-- The nonterminal chunk has width eight. The terminal chunk ends at count. -/
theorem Active.chunkBounds (h : Active key params events .chunk a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    (_countBound : (cell r.cur 3).val < 2 ^ 28) :
    (cell r.cur 14).val < 2 ^ 28 ∧ 6 ≤ (cell r.cur 14).val ∧
    (cell r.cur 14).val < (cell r.cur 15).val ∧
    (cell r.cur 15).val = min (cell r.cur 3).val ((cell r.cur 14).val + 8) := by
  have b14 := h.split checked bounds (gate := live) (value := c 14) (lo := 16) (hi := 17)
    (by simp [Site.requirements, Expressions.zeroTest]) h.on
  have b15 := h.split checked bounds (gate := live) (value := c 15) (lo := 18) (hi := 19)
    (by simp [Site.requirements, Expressions.zeroTest]) h.on
  have low := h.split checked bounds (gate := live) (value := k (-6) +ₑ c 14) (lo := 20) (hi := 21)
    (by simp [Site.requirements, Expressions.zeroTest]) h.on
  have strict := h.split checked bounds (gate := live)
    (value := minus (k (-1) +ₑ c 15) (c 14)) (lo := 22) (hi := 23)
    (by simp [Site.requirements, Expressions.zeroTest]) h.on
  have width := h.split checked bounds (gate := live)
    (value := minus (k 8 +ₑ c 14) (c 15)) (lo := 24) (hi := 25)
    (by simp [Site.requirements, Expressions.zeroTest]) h.on
  have count := h.split checked bounds (gate := live)
    (value := minus (c 3) (c 15)) (lo := 26) (hi := 27)
    (by simp [Site.requirements, Expressions.zeroTest]) h.on
  change (cell r.cur 14).val < 2^28 at b14
  change (cell r.cur 15).val < 2^28 at b15
  have lower : (6 : F).val ≤ (cell r.cur 14).val :=
    le28 (by decide) low (by simp only [total]; grind)
  have increasing := (Range.lt28 b14 b15 strict (by simp only [total_minus, total]; grind)).1
  have small : (cell r.cur 14 + (8 : F)).val = (cell r.cur 14).val + 8 :=
    add_small (by change (cell r.cur 14).val + 8 < _; omega)
  have high := le28 (right := cell r.cur 14 + 8) b15 width (by simp only [total_minus, total]; grind)
  rw [small] at high
  have leCount : (cell r.cur 15).val ≤ (cell r.cur 3).val := le28 b15 count (total_minus _ _)
  refine ⟨b14, lower, increasing, ?_⟩
  by_cases terminal : cell r.cur 15 = cell r.cur 3
  · rw [terminal] at high ⊢
    exact (Nat.min_eq_left high).symm
  · have inv := h.zero checked
      (poly := live *ₑ (minus (c 15) (c 3) *ₑ c 28))
      (by simp [Site.requirements, Expressions.zeroTest])
    simp only [total, total_minus, live, h.on, Fin.one_mul] at inv
    have test := ((babyBear_mul_eq_zero _ _).mp inv).resolve_left (by grind)
    have gate := h.zero checked (poly := (live *ₑ minus (k 1) (c 28)) -ₑ c 30)
      (by simp [Site.requirements, Expressions.zeroTest])
    simp only [total, total_minus, live, h.on, Fin.one_mul, test] at gate
    have eq := h.zero checked (poly := c 30 *ₑ (c 15 -ₑ (k 8 +ₑ c 14)))
      (by simp [Site.requirements, Expressions.zeroTest])
    simp only [total] at eq
    have field : cell r.cur 15 = cell r.cur 14 + (8 : F) := by grind
    have value := congrArg Fin.val field
    rw [small] at value
    exact value.trans (Nat.min_eq_right (value ▸ leCount)).symm

theorem Active.headerBranch (h : Active key params events .header a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    (countBound : (cell r.cur 3).val < 2 ^ 28) :
    (cell r.cur 212 = 1 ∧ 6 < (cell r.cur 3).val) ∨
    (cell r.cur 212 = 0 ∧ (cell r.cur 3).val ≤ 6 ∧ rowDigest r 217 = rowDigest r 225) := by
  have bit := h.zero checked (poly := c 212 *ₑ (k (-1) +ₑ c 212))
    (by simp [Site.requirements, columnBit, Expressions.zeroTest])
  change cell r.cur 212 * ((-1 : F) + cell r.cur 212) = 0 at bit
  rcases (babyBear_mul_eq_zero _ _).mp bit with short | isLong
  · have active : total params r (minus live (c 212)) = 1 := by
      rw [total_minus]
      change cell r.cur 0 - cell r.cur 212 = 1
      rw [h.on, short]
      decide
    have small := h.split checked bounds (gate := minus live (c 212))
      (value := minus (k 6) (c 3)) (lo := 215) (hi := 216)
      (by simp [Site.requirements, Expressions.zeroTest]) active
    refine .inr ⟨short, le28 countBound small (total_minus _ _), ?_⟩
    exact h.digestEq checked (gate := minus live (c 212))
      (fun req mem => by simp [Site.requirements, Expressions.zeroTest, mem]) active
  · have on : cell r.cur 212 = 1 := by grind
    have small := h.split checked bounds (gate := c 212) (value := k (-7) +ₑ c 3)
      (lo := 213) (hi := 214) (by simp [Site.requirements, Expressions.zeroTest]) on
    exact .inl ⟨on, (Range.lt28 (left := 6) (by decide) countBound small (by simp only [total]; grind)).1⟩

theorem Active.chunkBranch (h : Active key params events .chunk a r out)
    (checked : checkInventory key = true) :
    ((cell r.cur 14).val = 6 ∧ rowDigest r 258 = rowDigest r 250) ∨
    ((cell r.cur 14).val ≠ 6 ∧ total params r Site.chunk.chunkRequest.count = 1) := by
  have test := h.zero checked (poly := live *ₑ ((k (-6) +ₑ c 14) *ₑ c 247))
    (by simp [Site.requirements, Expressions.zeroTest])
  have inv := h.zero checked (poly := live *ₑ (((k (-6) +ₑ c 14) *ₑ c 248) -ₑ minus (k 1) (c 247)))
    (by simp [Site.requirements, Expressions.zeroTest, minus])
  have gate := h.zero checked (poly := (live *ₑ c 247) -ₑ c 249)
    (by simp [Site.requirements, Expressions.zeroTest])
  simp only [total, total_minus, live, h.on, Fin.one_mul] at test inv gate
  by_cases first : cell r.cur 14 = 6
  · have enabled : cell r.cur 249 = 1 := by rw [first] at inv; grind
    exact .inl ⟨congrArg Fin.val first, h.digestEq checked
      (gate := c 249) (fun req mem => by simp [Site.requirements, Expressions.zeroTest, mem]) enabled⟩
  · have off := ((babyBear_mul_eq_zero _ _).mp test).resolve_left (by grind)
    have disabled : cell r.cur 249 = 0 := by grind
    change _ ∨ (_ ∧ total params r (minus live (c 249)) = 1)
    rw [total_minus]
    exact .inr ⟨fun eq => first (Fin.ext eq), by simp [total, live, h.on, disabled]⟩

theorem Active.headerTail (h : Active key params events .header a r out)
    (checked : checkInventory key = true) (on : cell r.cur 212 = 1) :
    ((93, [cell r.cur 1, cell r.cur 3] ++ rowDigest r 225 ++ rowDigest r 217), (1 : F)) ∈ events := by
  simpa only [emit, Site.chunkRequest, request, List.map_append, List.map_cons, List.map_nil,
    total, total_rowCols, on] using
    h.send checked (it := Site.header.chunkRequest) (by simp [Site.interactions])

theorem Active.chunkTail (h : Active key params events .chunk a r out)
    (checked : checkInventory key = true) (on : total params r Site.chunk.chunkRequest.count = 1) :
    ((93, [cell r.cur 1, cell r.cur 14] ++ rowDigest r 250 ++ rowDigest r 258), (1 : F)) ∈ events := by
  have sent := h.send checked (it := Site.chunk.chunkRequest) (by simp [Site.interactions])
  rw [emit, on] at sent
  simpa only [Site.chunkRequest, request, List.map_append, List.map_cons, List.map_nil,
    total, total_rowCols] using sent

theorem Active.chunkEnd (h : Active key params events .chunk a r out)
    (checked : checkInventory key = true) :
    ((93, [cell r.cur 1, cell r.cur 15] ++ rowDigest r 250 ++ rowDigest r 266), (-1 : F)) ∈ events := by
  simpa only [emit, chunkProvider, request, List.map_append, List.map_cons, List.map_nil,
    total, total_rowCols, live, h.on] using
    h.send checked (it := chunkProvider) (by simp [Site.interactions])

end VLean.K.Literals
