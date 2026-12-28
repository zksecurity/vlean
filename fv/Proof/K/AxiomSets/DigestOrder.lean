import Proof.K.AxiomSets.Rows

/-! The prefix comparator uses the canonical integer value of each limb.
At the first unequal limb, range checks establish the order of its high
words, or of its low words when the high words are equal. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets

open Swirl LevelMax ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private theorem val_add {a b d : F} (eq : a + b = d) (small : a.val + b.val < 2013265921) :
    a.val + b.val = d.val := by
  have vals := congrArg Fin.val eq
  rwa [Fin.val_add, Nat.mod_eq_of_lt small] at vals

private theorem canonical {x low high gap : F}
    (loBound : low.val < 65536) (hiBound : high.val < 65536) (gapBound : gap.val < 65536)
    (hiGap : high + gap = 30720)
    (top : high = 30720 → low = 0)
    (eq : x = low + high * 65536) :
    x.val = low.val + 65536 * high.val := by
  have hiEq := val_add hiGap (by omega)
  change high.val + gap.val = 30720 at hiEq
  have hiMax : high.val ≤ 30720 := by omega
  have small : low.val + 65536 * high.val < 2013265921 := by
    by_cases h : high.val = 30720
    · have off := top (Fin.ext h)
      rw [off]
      omega
    · omega
  have highPart : (high * (65536 : F)).val = 65536 * high.val := by
    rw [Fin.val_mul]
    change high.val * 65536 % 2013265921 = 65536 * high.val
    rw [Nat.mul_comm high.val, Nat.mod_eq_of_lt (by omega)]
  exact (val_add eq.symm (by rw [highPart]; exact small)).symm.trans (by rw [highPart])

private theorem eval_minus (params : Array F) (r : Frame) (a b : Swirl.Expr) :
    total params r (minus a b) = total params r a - total params r b := by
  simp only [minus, total]
  grind only

private theorem searching_succ (i : Nat) :
    searching (i + 1) = minus (searching i) (c (compareBase i + 2)) := by
  simp only [searching, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem limb_step {params : Array F} {r : Frame} {events : List Event} {i : Nat}
    (bounds : Range.LookupBounds events) (row : Live events prefixRow params r) (hi : i < 8)
    (search : total params r (searching i) = 1) :
    cell r.cur (48 + i) < cell r.cur (29 + i) ∨
      cell r.cur (48 + i) = cell r.cur (29 + i) ∧ total params r (searching (i + 1)) = 1 := by
  let b := compareBase i
  let left := c (48 + i)
  let right := c (29 + i)
  let d := c (b + 2)
  have z (poly : Swirl.Expr) (mem : poly ∈ compareZeros i) : total params r poly = 0 :=
    row.zero _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, mem⟩)))
  have range (gate x : Swirl.Expr) (mem : range16 gate x ∈ compareRequests i)
      (on : total params r gate = 1) : (total params r x).val < 65536 :=
    bounds.1 _ (row.request (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, mem⟩)) on)
  have indicator := zeroTest_sound (x := minus left right) (indicator := b) (inverse := b + 1)
    search (fun poly mem => z poly (by
      simp only [compareZeros, List.mem_append]
      tauto))
  have gate := z (searching i *ₑ minus (k 1) (c b) -ₑ d) (by simp [compareZeros, b, d])
  have next : total params r (searching (i + 1)) = total params r (searching i) - total params r d := by
    rw [searching_succ, eval_minus]
  by_cases equal : cell r.cur (48 + i) = cell r.cur (29 + i)
  · right
    have same : total params r (minus left right) = 0 := by
      simp only [total, minus, left, right, equal]
      grind
    rw [ite_eq_left same] at indicator
    simp only [total, search, eval_minus, Fin.one_mul, indicator, d] at gate
    have off : total params r d = 0 := by
      change cell r.cur (b + 2) = 0
      grind only
    exact ⟨equal, by rw [next, search, off]; decide⟩
  left
  have different : total params r d = 1 := by
    have ne : total params r (minus left right) ≠ 0 := by
      simp only [total, minus, left, right]
      grind
    rw [ite_eq_right ne] at indicator
    simp only [total, search, eval_minus, Fin.one_mul, indicator, d] at gate ⊢
    grind
  have canon (x : Swirl.Expr) (lo h top inv product : Nat)
      (split : d *ₑ (x -ₑ (c lo +ₑ c h *ₑ k 65536)) ∈ compareZeros i)
      (test : ∀ poly ∈ zeroTest d (k (-30720) +ₑ c h) top inv, poly ∈ compareZeros i)
      (topGate : d *ₑ c top -ₑ c product ∈ compareZeros i)
      (lowZero : c product *ₑ c lo ∈ compareZeros i)
      (loRange : range16 d (c lo) ∈ compareRequests i)
      (hiRange : range16 d (c h) ∈ compareRequests i)
      (gapRange : range16 d (minus (k 30720) (c h)) ∈ compareRequests i) :
      (total params r x).val = (cell r.cur lo).val + 65536 * (cell r.cur h).val := by
    have eq := z _ split
    have loBound := range _ _ loRange different
    have hiBound := range _ _ hiRange different
    have gapBound := range _ _ gapRange different
    have eq : total params r x - (cell r.cur lo + cell r.cur h * 65536) = 0 := by
      calc
        _ = total params r d * (total params r x - (cell r.cur lo + cell r.cur h * 65536)) := by rw [different, Fin.one_mul]
        _ = 0 := eq
    apply canonical loBound hiBound gapBound
    · rw [eval_minus]
      change cell r.cur h + (30720 - cell r.cur h) = _
      grind only
    · intro atTop
      have indicator := zeroTest_sound different (fun poly mem => z poly (test poly mem))
      have zero : total params r (k (-30720) +ₑ c h) = 0 := by
        change (-30720 : F) + total params r (c h) = 0
        rw [atTop]
        decide
      rw [ite_eq_left zero] at indicator
      have productEq := z _ topGate
      have lowEq := z _ lowZero
      have productEq : total params r d * cell r.cur top - cell r.cur product = 0 := productEq
      rw [different, indicator] at productEq
      have active : cell r.cur product = 1 := by grind only
      change cell r.cur product * cell r.cur lo = 0 at lowEq
      change cell r.cur lo = 0
      rwa [active, Fin.one_mul] at lowEq
    · change total params r x = cell r.cur lo + cell r.cur h * 65536
      grind only
  have x := canon left (b + 3) (b + 4) (b + 5) (b + 6) (b + 7)
    (by simp [compareZeros, b, d, left])
    (fun poly mem => by simp only [compareZeros, List.mem_append] at *; tauto)
    (by simp [compareZeros, b, d]) (by simp [compareZeros, b])
    (by simp [compareRequests, b, d]) (by simp [compareRequests, b, d])
    (by simp [compareRequests, b, d])
  have y := canon right (b + 8) (b + 9) (b + 10) (b + 11) (b + 12)
    (by simp [compareZeros, b, d, right])
    (fun poly mem => by simp only [compareZeros, List.mem_append] at *; tauto)
    (by simp [compareZeros, b, d]) (by simp [compareZeros, b])
    (by simp [compareRequests, b, d]) (by simp [compareRequests, b, d])
    (by simp [compareRequests, b, d])
  have highIndicator := zeroTest_sound (params := params) (r := r)
    (x := minus (c (b + 4)) (c (b + 9))) (indicator := b + 13) (inverse := b + 14)
    different (fun poly mem => z poly (by
      simp only [compareZeros, List.mem_append]
      tauto))
  have lowGate := z (d *ₑ c (b + 13) -ₑ c (b + 15)) (by simp [compareZeros, b, d])
  have strict {l h : F} (lb : l.val < 65536) (hb : h.val < 65536)
      (gap : (h - l - 1).val < 65536) : l.val < h.val :=
    (Range.lt28 (lb.trans_le (by decide)) (hb.trans_le (by decide)) (gap.trans_le (by decide)) rfl).1
  change (cell r.cur (48 + i)).val < (cell r.cur (29 + i)).val
  change (cell r.cur (48 + i)).val = _ at x
  change (cell r.cur (29 + i)).val = _ at y
  have ll := range _ _ (by simp [compareRequests, b, d] :
    range16 d (c (b + 3)) ∈ compareRequests i) different
  have rl := range _ _ (by simp [compareRequests, b, d] :
    range16 d (c (b + 8)) ∈ compareRequests i) different
  have lh := range _ _ (by simp [compareRequests, b, d] :
    range16 d (c (b + 4)) ∈ compareRequests i) different
  have rh := range _ _ (by simp [compareRequests, b, d] :
    range16 d (c (b + 9)) ∈ compareRequests i) different
  by_cases levels : cell r.cur (b + 4) = cell r.cur (b + 9)
  · have eq : total params r (minus (c (b + 4)) (c (b + 9))) = 0 := by
      simp only [total, minus, levels]
      grind
    rw [ite_eq_left eq] at highIndicator
    have on : total params r (c (b + 15)) = 1 := by
      have lowGate : total params r d * cell r.cur (b + 13) - cell r.cur (b + 15) = 0 := lowGate
      rw [different, highIndicator] at lowGate
      change cell r.cur (b + 15) = 1
      grind only
    have gap := range _ _ (by simp [compareRequests, b] :
      range16 (c (b + 15)) (minus (predExpr (c (b + 8))) (c (b + 3))) ∈ compareRequests i) on
    have eqGap : total params r (minus (predExpr (c (b + 8))) (c (b + 3))) =
        cell r.cur (b + 8) - cell r.cur (b + 3) - 1 := by
      simp only [total, minus, predExpr]; grind
    rw [eqGap] at gap
    have lt := strict (by exact ll) (by exact rl) gap
    rw [levels] at x
    omega
  · have ne : total params r (minus (c (b + 4)) (c (b + 9))) ≠ 0 := by
      simp only [total, minus]
      grind
    rw [ite_eq_right ne] at highIndicator
    have on : total params r (minus d (c (b + 15))) = 1 := by
      have lowGate : total params r d * cell r.cur (b + 13) - cell r.cur (b + 15) = 0 := lowGate
      rw [different, highIndicator] at lowGate
      rw [eval_minus, different]
      change (1 : F) - cell r.cur (b + 15) = 1
      grind only
    have gap := range _ _ (by simp [compareRequests, b, d] :
      range16 (minus d (c (b + 15))) (minus (predExpr (c (b + 9))) (c (b + 4))) ∈ compareRequests i) on
    have eqGap : total params r (minus (predExpr (c (b + 9))) (c (b + 4))) =
        cell r.cur (b + 9) - cell r.cur (b + 4) - 1 := by
      simp only [total, minus, predExpr]; grind
    rw [eqGap] at gap
    have lt := strict (by exact lh) (by exact rh) gap
    change (cell r.cur (b + 3)).val < 65536 at ll
    omega

theorem prefix_addresses_lt {params : Array F} {r : Frame} {events : List Event}
    (bounds : Range.LookupBounds events) (row : Live events prefixRow params r)
    (more : total params r (minus (c 0) (c 47)) = 1) :
    rowDigest r 48 < rowDigest r 29 := by
  have terminal := row.zero (searching 8) (by decide)
  have lex (n i : Nat) (count : i + n = 8) (on : total params r (searching i) = 1) :
      List.Lex (fun x y : F => x < y) ((List.range' i n).map (fun j => cell r.cur (48 + j)))
        ((List.range' i n).map (fun j => cell r.cur (29 + j))) := by
    induction n generalizing i with
    | zero =>
      have : i = 8 := by omega
      subst i
      rw [terminal] at on
      contradiction
    | succ n ih =>
      rw [List.range'_succ]
      simp only [List.map_cons]
      rcases limb_step bounds row (by omega : i < 8) on with lt | ⟨eq, next⟩
      · exact .rel lt
      · rw [eq]
        exact .cons (ih (i + 1) (by omega) next)
  exact List.lex_lt.mp (by simpa only [rowDigest, List.range_eq_range'] using lex 8 0 rfl more)

end VLean.K.AxiomSets
