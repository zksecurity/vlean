import Proof.K.Judgment.NatLogic.Read

set_option autoImplicit false
namespace VLean.K.Judgment.NatLogic
open Swirl Core Core.Arithmetic Core.Primitive Expressions
open Arithmetic (packed packed_lt pack_val val_add_lt val_sub_le val_mul_lt)
open LevelNorm (on eq)
open Normal (Active tagTests)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:70 " *ₑ " => Swirl.Expr.mul
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

private theorem packed_and (r : Frame) {a b out : Nat} : ∀ {i : Nat},
    (∀ j ≤ i, (cell r.cur (a + j)).val ≤ 1) →
    (∀ j ≤ i, (cell r.cur (b + j)).val ≤ 1) →
    (∀ j ≤ i, (cell r.cur (out + j)).val =
      (cell r.cur (a + j)).val * (cell r.cur (b + j)).val) →
    packed r out i = packed r a i &&& packed r b i := by
  intro i
  induction i with
  | zero =>
    intro ab bb products
    have ax := ab 0 (by omega)
    have bx := bb 0 (by omega)
    have px := products 0 (by omega)
    simp only [Nat.add_zero] at ax bx px
    simp only [packed, px]
    have aCases : (cell r.cur a).val = 0 ∨ (cell r.cur a).val = 1 := by omega
    have bCases : (cell r.cur b).val = 0 ∨ (cell r.cur b).val = 1 := by omega
    rcases aCases with h | h <;> rcases bCases with j | j <;> simp [h, j]
  | succ i ih =>
    intro ab bb products
    have ob : ∀ j ≤ i + 1, (cell r.cur (out + j)).val ≤ 1 := by
      intro j le
      rw [products j le]
      exact Nat.mul_le_mul (ab j le) (bb j le)
    have parts (start : Nat) (bits : ∀ j ≤ i, (cell r.cur (start + j)).val ≤ 1) :
        packed r start (i + 1) % 2 ^ (i + 1) = packed r start i ∧
        packed r start (i + 1) / 2 ^ (i + 1) = (cell r.cur (start + i + 1)).val := by
      have lo := packed_lt (r := r) bits
      have pos := Nat.two_pow_pos (i + 1)
      constructor
      · simp [packed, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo]
      · rw [packed, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt lo, Nat.zero_add]
    obtain ⟨alo, ahi⟩ := parts a (fun j le => ab j (by omega))
    obtain ⟨blo, bhi⟩ := parts b (fun j le => bb j (by omega))
    obtain ⟨olo, ohi⟩ := parts out (fun j le => ob j (by omega))
    have low := ih (fun j le => ab j (by omega)) (fun j le => bb j (by omega))
      (fun j le => products j (by omega))
    have aa := ab (i+1) (by omega)
    have ba := bb (i+1) (by omega)
    have pa := products (i+1) (by omega)
    rw [← Nat.add_assoc] at aa ba
    simp only [← Nat.add_assoc] at pa
    have ac : (cell r.cur (a + i + 1)).val = 0 ∨ (cell r.cur (a + i + 1)).val = 1 := by omega
    have bc : (cell r.cur (b + i + 1)).val = 0 ∨ (cell r.cur (b + i + 1)).val = 1 := by omega
    have high : (cell r.cur (out + i + 1)).val =
        (cell r.cur (a + i + 1)).val &&& (cell r.cur (b + i + 1)).val := by
      rw [pa]
      rcases ac with h | h <;> rcases bc with j | j <;> simp [h, j]
    have l : packed r out (i + 1) % 2 ^ (i + 1) =
        (packed r a (i + 1) &&& packed r b (i + 1)) % 2 ^ (i + 1) := by
      rwa [Nat.and_mod_two_pow, olo, alo, blo]
    have h : packed r out (i + 1) / 2 ^ (i + 1) =
        (packed r a (i + 1) &&& packed r b (i + 1)) / 2 ^ (i + 1) := by
      rwa [Nat.and_div_two_pow, ohi, ahi, bhi]
    rw [← Nat.mod_add_div (packed r out (i+1)) (2^(i+1)), l, h, Nat.mod_add_div]

private theorem bothValue (h : Active params events logicStep r) :
    (total params r (Arithmetic.pack 118 23)).val =
      (cell r.cur 23).val &&& (cell r.cur 26).val := by
  obtain ⟨ab, av⟩ := Arithmetic.bits h (b := ⟨23, 70, 23⟩)
    (by intro z hz; simp only [logicStep, List.mem_append]; tauto) (by decide)
  obtain ⟨bb, bv⟩ := Arithmetic.bits h (b := ⟨26, 94, 23⟩)
    (by intro z hz; simp only [logicStep, List.mem_append]; tauto) (by decide)
  have products (i : Nat) (le : i ≤ 23) :
      (cell r.cur (118 + i)).val = (cell r.cur (70 + i)).val * (cell r.cur (94 + i)).val :=
    Arithmetic.productColumn h (x := c (70 + i)) (y := c (94 + i))
      (by
        simp only [logicStep, List.mem_append]
        exact .inl (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (ab i le) (bb i le)) (by decide))
  have ob (i : Nat) (le : i ≤ 23) : (cell r.cur (118 + i)).val ≤ 1 := by
    rw [products i le]
    exact Nat.mul_le_mul (ab i le) (bb i le)
  change (cell r.cur 23).val = packed r 70 23 at av
  change (cell r.cur 26).val = packed r 94 23 at bv
  rw [pack_val (by decide) ob, av, bv]
  exact packed_and r ab bb products

private theorem logicValue (h : Active params events logicStep r) {op : Nat} (small : op < 3)
    (kind : cell r.cur 35 = ofNat op) :
    cell r.cur 29 = total params r (logicOp op) := by
  have mem : ∀ z ∈ logicEquation op, z ∈ logicStep.zeros := by
    intro z hz
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨op, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hz⟩
  have tested := h.test (value := kindTest op) (bit := 142 + 3 * op)
    (inverse := 142 + 3 * op + 1) (fun z hz => mem z (List.mem_append_left _ hz))
  have zero : total params r (kindTest op) = 0 := by
    unfold kindTest
    split
    · next z => subst op; exact kind
    · simp only [total, kind]; grind
  have bit : cell r.cur (142 + 3 * op) = 1 := by simpa [zero] using tested
  have gate := h.column (col := 142 + 3 * op) (rhs := c (142 + 3 * op + 2))
    (mem _ (by change eq 1 _ _ ∈ _; simp [logicEquation]))
  exact Stuck.gated_column h (gate := c (142 + 3 * op + 2)) (rhs := logicOp op)
    (mem _ (by change on 1 _ *ₑ _ ∈ _; simp [logicEquation])) (gate.symm.trans bit)

private theorem subtractBoth (h : Active params events logicStep r) {op : Nat}
    (which : op = 1 ∨ op = 2) (kind : cell r.cur 35 = ofNat op)
    (av : (cell r.cur 23).val < 16777216) (bv : (cell r.cur 26).val < 16777216) :
    (cell r.cur 29).val = (cell r.cur 23).val + (cell r.cur 26).val -
      op * ((cell r.cur 23).val &&& (cell r.cur 26).val) := by
  let both := total params r (Arithmetic.pack 118 23)
  have value : both.val = (cell r.cur 23).val &&& (cell r.cur 26).val := bothValue h
  have opSmall : op ≤ 2 := by omega
  have opVal : (ofNat op).val = op := Arithmetic.val_ofNat (by omega)
  have lef := Nat.and_le_left (n := (cell r.cur 23).val) (m := (cell r.cur 26).val)
  have rig := Nat.and_le_right (n := (cell r.cur 23).val) (m := (cell r.cur 26).val)
  have mulBound := Nat.mul_le_mul_right both.val opSmall
  have prod : (ofNat op * both).val = op * both.val := by
    rw [val_mul_lt (by rw [opVal]; omega), opVal]
  have sum : (cell r.cur 23 + cell r.cur 26).val = (cell r.cur 23).val + (cell r.cur 26).val :=
    val_add_lt (by omega)
  have fieldEq : cell r.cur 29 = cell r.cur 23 + cell r.cur 26 - ofNat op * both := by
    have out := logicValue h (show op < 3 by omega) kind
    rcases which with rfl | rfl
    · change _ = _ - (1 : F) * both
      rw [out]
      change total params r (Arithmetic.scaledAfter (c 23 +ₑ c 26) 118 (-1) 23) = _
      rw [Arithmetic.scaledAfter_total]
      simp only [total]; grind
    · change _ = _ - (2 : F) * both
      rw [out]
      change total params r (Arithmetic.scaledAfter (c 23 +ₑ c 26) 118 (-2) 23) = _
      rw [Arithmetic.scaledAfter_total]
      simp only [total]; grind
  rw [fieldEq, val_sub_le (by rw [prod, sum]; omega), sum, prod, value]

/-- The `Arithmetic.Reads.logic` field, discharged by the bus 98 providers. -/
theorem readsLogic (store : Application.Store key params pvs heights traces events d)
    (layout : checkLayout key = true)
    (literals : Literals.checkInventory key = true)
    (dig : ReadsDigit d traces events)
    {a b s kind n : F} {x y v : Literal} (sent : ((98, [a, b, s, kind, n]), (1 : F)) ∈ events)
    (readA : readExpr d traces a = x.expr) (readB : readExpr d traces b = y.expr)
    (readV : readExpr d traces s = v.expr) :
    NatLogic x.digits y.digits v.digits kind.val n.val := by
  generalize length : n.val = count
  induction count generalizing n with
  | zero =>
    obtain ⟨m, hm, r, h, msg⟩ := Normal.provider_of_request store.batch
      (Bool.and_eq_true_iff.mp layout).1 (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [logicNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨_, _, _, rfl, _⟩ := msg
      have bound := h.natBound (col := 23) (by decide)
      have range := h.bound (s := strict (k 2 +ₑ minus 23) 0 35) (by decide) h.live
      exact .nat_logic_nil (strictNat (right := 3) (by omega) range (by
        simp only [strict, minus, total]; grind))
    · have bound := h.natBound (col := 32) (by decide)
      have last := congrArg List.getLast? msg
      change some (1 + cell r.cur 32) = some n at last
      have eq := congrArg Fin.val (Option.some.inj last)
      rw [Expressions.valAddOne bound, length] at eq
      omega
  | succ count ih =>
    obtain ⟨m, hm, r, h, msg⟩ := Normal.provider_of_request store.batch
      (Bool.and_eq_true_iff.mp layout).1 (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have last := congrArg List.getLast? msg
      change some (0 : F) = some n at last
      have eq := congrArg Fin.val (Option.some.inj last)
      rw [length] at eq
      omega
    · simp only [logicStep, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, hn⟩ := msg
      have bound := h.natBound (col := 32) (by decide)
      have idx : (cell r.cur 32).val = count := by
        have eq := congrArg Fin.val hn
        rw [Expressions.valAddOne bound, length] at eq
        omega
      have prior := ih (h.request (message := [c 5, c 14, c 38, c 35, c 32]) (by decide)) idx
      have kindBound := h.natBound (col := 35) (by decide)
      have range := h.bound (s := strict (k 2 +ₑ minus 35) 1 47) (by decide) h.live
      have op : (cell r.cur 35).val < 3 := strictNat (right := 3) (by omega) range (by
        simp only [strict, minus, total]; grind)
      obtain ⟨alen, ab⟩ := literalLength h store literals readA (by decide) (by decide)
      obtain ⟨blen, bb⟩ := literalLength h store literals readB (by decide) (by decide)
      obtain ⟨vlen, vb⟩ := literalLength h store literals readV (by decide) (by decide)
      have digitZeros (g : DigitSite) (mem : g ∈ logicDigits) :
          ∀ z ∈ g.zeros 1, z ∈ logicStep.zeros := by
        intro z hz
        have hmem : z ∈ logicDigits.flatMap (·.zeros 1) := List.mem_flatMap.mpr ⟨g, mem, hz⟩
        simp only [logicStep, List.mem_append]
        tauto
      have da : digit x.digits (cell r.cur 32).val = (cell r.cur 23).val :=
        logicA.read h dig (digitZeros logicA (by simp [logicDigits])) (by decide) (by decide) readA alen ab
          (by simp only [logicA, minus, total]; grind) rfl
      have db : digit y.digits (cell r.cur 32).val = (cell r.cur 26).val :=
        logicB.read h dig (digitZeros logicB (by simp [logicDigits])) (by decide) (by decide) readB blen bb
          (by simp only [logicB, minus, total]; grind) rfl
      have dv : digit v.digits (cell r.cur 32).val = (cell r.cur 29).val :=
        logicV.read h dig (digitZeros logicV (by simp [logicDigits])) (by decide) (by decide) readV vlen vb
          (by simp only [logicV, minus, total]; grind) rfl
      rw [idx] at da db dv
      have av := da ▸ Arithmetic.digit_lt x.digits count
      have bv := db ▸ Arithmetic.digit_lt y.digits count
      have kEq {i : Nat} (eq : (cell r.cur 35).val = i) : cell r.cur 35 = ofNat i :=
        Fin.ext (eq.trans (Arithmetic.val_ofNat (by omega)).symm)
      refine .nat_logic_step count op prior ?_ ?_ ?_ <;> intro kindEq <;> rw [da, db, dv]
      · rw [logicValue h (op := 0) (by decide) (kEq kindEq)]
        exact bothValue h
      · simpa using subtractBoth h (op := 1) (.inl rfl) (kEq kindEq) av bv
      · exact subtractBoth h (op := 2) (.inr rfl) (kEq kindEq) av bv

end VLean.K.Judgment.NatLogic
