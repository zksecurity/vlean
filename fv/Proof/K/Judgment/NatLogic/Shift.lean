import Proof.K.Judgment.NatLogic.ShiftLimb

set_option autoImplicit false
namespace VLean.K.Judgment.NatLogic
open Swirl Core Core.Arithmetic Core.Primitive Expressions
open Arithmetic (val_add_lt val_sub_le)
open LevelNorm (on eq need)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

private theorem digitZeros {g : DigitSite} (right : Bool)
    (mem : g ∈ (if right then [shiftOut, rightA, rightB] else [shiftOut, leftA, leftB])) :
    ∀ z ∈ g.zeros (shiftStep right).selector, z ∈ (shiftStep right).zeros := by
  intro z hz
  cases right
  · have belongs : z ∈ [shiftOut, leftA, leftB].flatMap (·.zeros 3) :=
      List.mem_flatMap.mpr ⟨g, mem, hz⟩
    simp only [shiftStep, Bool.false_eq_true, ite_false, List.mem_append]
    tauto
  · have belongs : z ∈ [shiftOut, rightA, rightB].flatMap (·.zeros 4) :=
      List.mem_flatMap.mpr ⟨g, mem, hz⟩
    simp only [shiftStep, ite_true, List.mem_append]
    tauto

private theorem leftDigits (h : Active params events (shiftStep false) r)
    (dig : ReadsDigit d traces events) {x : Literal}
    (readA : readExpr d traces (cell r.cur 5) = x.expr)
    (len : x.digits.length = (cell r.cur 7).val) (bound : (cell r.cur 7).val < 2 ^ 28)
    (ib : (cell r.cur 35).val < 2 ^ 28) (qb : (cell r.cur 38).val < 2 ^ 28) :
    let i := (cell r.cur 35).val
    let q := (cell r.cur 38).val
    (cell r.cur 26).val = (if i < q then 0 else digit x.digits (i - q)) ∧
    (cell r.cur 29).val = (if q < i then digit x.digits (i - q - 1) else 0) := by
  let i := (cell r.cur 35).val
  let q := (cell r.cur 38).val
  have beforeBit := before.read h
    (by intro z hz; simp only [shiftStep, Bool.false_eq_true, ite_false, List.mem_append]; tauto)
    (by intro z hz; simp only [shiftStep, Bool.false_eq_true, ite_false, List.mem_append]; tauto)
    ib qb (by simp only [before, minus, total]; grind) (by simp only [before, minus, total]; grind)
  have prevBit := previous.read h
    (by intro z hz; simp only [shiftStep, Bool.false_eq_true, ite_false, List.mem_append]; tauto)
    (by intro z hz; simp only [shiftStep, Bool.false_eq_true, ite_false, List.mem_append]; tauto)
    qb ib (by simp only [previous, minus, total]; grind) (by simp only [previous, minus, total]; grind)
  have beforeGate : cell r.cur 68 = if i < q then 1 else 0 :=
    (h.column (col := 62) (rhs := c 68) (by decide)).symm.trans beforeBit
  have prevGate : cell r.cur 82 = if q < i then 1 else 0 :=
    (h.column (col := 76) (rhs := c 82) (by decide)).symm.trans prevBit
  constructor
  · change (cell r.cur 26).val = (if i < q then 0 else digit x.digits (i - q))
    by_cases order : i < q
    · have off := Stuck.gated_zero h (gate := c 68) (e := c 26) (by decide) (by
        change cell r.cur 68 = 1
        rw [beforeGate, ite_eq_left order])
      rw [ite_eq_left order]
      exact congrArg Fin.val off
    · have active : total params r leftA.mask = 1 := by
        simp only [leftA, inv, total, beforeGate, ite_eq_right order]
        decide
      have read := leftA.read h dig (digitZeros false (by simp)) (by decide) (by decide)
        readA len bound (by simp only [leftA, minus, total]; grind) active
      have j : (total params r leftA.index).val = i - q := by
        have field : total params r leftA.index = cell r.cur 35 - cell r.cur 38 := by
          simp only [leftA, minus, total]; grind
        exact field ▸ val_sub_le (Nat.le_of_not_gt order)
      rw [ite_eq_right order]
      rw [j] at read
      exact read.symm
  · change (cell r.cur 29).val = (if q < i then digit x.digits (i - q - 1) else 0)
    by_cases order : q < i
    · have active : total params r leftB.mask = 1 := by
        change cell r.cur 82 = 1
        rw [prevGate, ite_eq_left order]
      have read := leftB.read h dig (digitZeros false (by simp)) (by decide) (by decide)
        readA len bound (by simp only [leftB, minus, total]; grind) active
      have j : (total params r leftB.index).val = i - q - 1 := by
        have field : total params r leftB.index = cell r.cur 35 - cell r.cur 38 - 1 := by
          simp only [leftB, minus, total]; grind
        rw [field, val_sub_le (by rw [val_sub_le (Nat.le_of_lt order)]; change 1 ≤ i - q; omega),
          val_sub_le (Nat.le_of_lt order)]
        rfl
      rw [ite_eq_left order]
      rw [j] at read
      exact read.symm
    · have off := Stuck.gated_zero h (gate := inv 82) (e := c 29) (by decide) (by
        simp only [inv, total, prevGate, ite_eq_right order]
        decide)
      rw [ite_eq_right order]
      exact congrArg Fin.val off

private theorem rightDigits (h : Active params events (shiftStep true) r)
    (dig : ReadsDigit d traces events) {x : Literal}
    (readA : readExpr d traces (cell r.cur 5) = x.expr)
    (len : x.digits.length = (cell r.cur 7).val) (bound : (cell r.cur 7).val < 2 ^ 28)
    (ib : (cell r.cur 35).val < 2 ^ 28) (qb : (cell r.cur 38).val < 2 ^ 28) :
    let j := (cell r.cur 35).val + (cell r.cur 38).val
    j < x.digits.length ∧ (cell r.cur 26).val = digit x.digits j ∧
      (cell r.cur 29).val = digit x.digits (j + 1) := by
  have j : (total params r rightA.index).val = (cell r.cur 35).val + (cell r.cur 38).val :=
    val_add_lt (by change (cell r.cur 35).val + (cell r.cur 38).val < 2013265921; omega)
  have next : (total params r rightB.index).val = (cell r.cur 35).val + (cell r.cur 38).val + 1 := by
    have field : total params r rightB.index = total params r rightA.index + 1 := by
      simp only [rightA, rightB, total]; grind
    rw [field, val_add_lt (by rw [j]; change _ + 1 < 2013265921; omega), j]
    rfl
  have range := h.bound (s := strict rightIndexGap 4 62) (by decide) h.live
  have present := strictNat (left := total params r rightA.index) (right := cell r.cur 7)
    (by rw [j]; omega) range (by simp only [strict, rightIndexGap, rightA, minus, total]; grind)
  have da := rightA.read h dig (digitZeros true (by simp)) (by decide) (by decide)
    readA len bound (by simp only [rightA, minus, total]; grind) rfl
  have db := rightB.read h dig (digitZeros true (by simp)) (by decide) (by decide)
    readA len bound (by simp only [rightB, minus, total]; grind) rfl
  rw [j] at da
  rw [next] at db
  exact ⟨by rwa [len, ← j], da.symm, db.symm⟩

private theorem smallBits (right : Bool) (h : Active params events (shiftStep right) r) :
    (cell r.cur 41).val < 24 := by
  have bound := h.natBound (col := 41) (by cases right <;> decide)
  have range := h.bound (s := strict (k 23 +ₑ minus 41) (shiftStep right).selector 53)
    (by cases right <;> decide) h.live
  exact strictNat (right := 24) (by omega) range (by simp only [strict, minus, total]; grind)

private theorem shiftSnoc (right : Bool) (h : Active params events (shiftStep right) r)
    (store : Application.Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true)
    (dig : ReadsDigit d traces events) {x v : Literal}
    (readA : readExpr d traces (cell r.cur 5) = x.expr)
    (readV : readExpr d traces (cell r.cur 44) = v.expr)
    (prior : NatShift x.digits v.digits (cell r.cur 38).val (cell r.cur 41).val right (cell r.cur 35).val) :
    NatShift x.digits v.digits (cell r.cur 38).val (cell r.cur 41).val right ((cell r.cur 35).val + 1) := by
  have ib := h.natBound (col := 35) (by cases right <;> decide)
  have qb := h.natBound (col := 38) (by cases right <;> decide)
  obtain ⟨alen, ab⟩ := literalLength h store literals readA
    (by cases right <;> decide) (by cases right <;> decide)
  obtain ⟨vlen, vb⟩ := literalLength h store literals readV
    (by cases right <;> decide) (by cases right <;> decide)
  have dv : digit v.digits (cell r.cur 35).val = (cell r.cur 32).val :=
    shiftOut.read h dig (digitZeros right (by cases right <;> simp))
      (by cases right <;> decide) (by cases right <;> decide)
      readV vlen vb (by simp only [shiftOut, minus, total]; grind) rfl
  have small := smallBits right h
  have limb := rowLimb right h small
  rw [← dv] at limb
  cases right
  · obtain ⟨a, b⟩ := leftDigits h dig readA alen ab ib qb
    rw [a, b] at limb
    exact .nat_shift_left _ small prior limb
  · obtain ⟨present, a, b⟩ := rightDigits h dig readA alen ab ib qb
    rw [a, b] at limb
    exact .nat_shift_right _ small prior present limb

private theorem shiftStepMessage (right : Bool) :
    (shiftStep right).message = [c 5, c 44, c 38, c 41, k (if right then 1 else 0), k 1 +ₑ c 35] := rfl

/-- The `Arithmetic.Reads.shift` field, discharged by the bus 99 providers. -/
theorem readsShift (store : Application.Store key params pvs heights traces events d)
    (layout : checkLayout key = true)
    (literals : Literals.checkInventory key = true)
    (dig : ReadsDigit d traces events)
    {a s q bits n : F} {right : Bool} {x v : Literal}
    (sent : ((99, [a, s, q, bits, if right then 1 else 0, n]), (1 : F)) ∈ events)
    (readA : readExpr d traces a = x.expr) (readV : readExpr d traces s = v.expr) :
    NatShift x.digits v.digits q.val bits.val right n.val := by
  generalize length : n.val = count
  induction count generalizing n with
  | zero =>
    obtain ⟨m, hm, r, h, msg⟩ := Normal.provider_of_request store.batch
      (Bool.and_eq_true_iff.mp layout).2 (by decide) sent
    have noStep (dir : Bool) (h : Active params events (shiftStep dir) r)
        (msg : (shiftStep dir).message.map (total params r) =
          [a, s, q, bits, if right then 1 else 0, n]) : False := by
      have bound := h.natBound (col := 35) (by cases dir <;> decide)
      have last := congrArg List.getLast? msg
      rw [shiftStepMessage] at last
      change some (1 + cell r.cur 35) = some n at last
      have eq := congrArg Fin.val (Option.some.inj last)
      rw [Expressions.valAddOne bound, length] at eq
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [shiftNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨_, _, _, rfl, _, _⟩ := msg
      have bound := h.natBound (col := 20) (by decide)
      have range := h.bound (s := strict (k 23 +ₑ minus 20) 2 32) (by decide) h.live
      exact .nat_shift_nil (strictNat (right := 24) (by omega) range
        (by simp only [strict, minus, total]; grind)) right
    · exact (noStep false h msg).elim
    · exact (noStep true h msg).elim
  | succ count ih =>
    obtain ⟨m, hm, r, h, msg⟩ := Normal.provider_of_request store.batch
      (Bool.and_eq_true_iff.mp layout).2 (by decide) sent
    have step (dir : Bool) (h : Active params events (shiftStep dir) r)
        (msg : (shiftStep dir).message.map (total params r) =
          [a, s, q, bits, if right then 1 else 0, n]) :
        NatShift x.digits v.digits q.val bits.val right (count + 1) := by
      rw [shiftStepMessage] at msg
      simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, dirEq, hn⟩ := msg
      have same : dir = right := by
        cases dir <;> cases right <;> first | rfl | exact absurd dirEq (by decide)
      subst dir
      have ib := h.natBound (col := 35) (by cases right <;> decide)
      have idx : (cell r.cur 35).val = count := by
        have eq := congrArg Fin.val hn
        rw [Expressions.valAddOne ib, length] at eq
        omega
      have previousRequest := h.request (bus := 99) (message := [c 5, c 44, c 38, c 41, k (if right then 1 else 0), c 35])
        (by cases right <;> decide)
      have prior := ih previousRequest idx
      rw [← idx] at prior ⊢
      exact shiftSnoc right h store literals dig readA readV prior
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have last := congrArg List.getLast? msg
      change some (0 : F) = some n at last
      have eq := congrArg Fin.val (Option.some.inj last)
      rw [length] at eq
      omega
    · exact step false h msg
    · exact step true h msg

end VLean.K.Judgment.NatLogic
