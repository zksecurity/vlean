import Proof.K.Privacy.Lookup
import Proof.K.Expressions.Shape

/-! A public row forces zero on each privacy request selected by its
constructor. Input flags are Boolean by lookup against their own providers. -/

set_option autoImplicit false
namespace VLean.K.Privacy
open Swirl Stores Expressions
local notation "c" => Swirl.Expr.cur

private theorem product_eq {events : List Event} {reqs : List Requirement} {r : Frame}
    (h : Checked events reqs r) {lhs rhs : Swirl.Expr} {out : Nat}
    (mem : product lhs rhs out ∈ reqs) :
    cell r.cur out = total #[] r lhs * total #[] r rhs := by
  have z := h.zeroAt mem
  simp only [total] at z
  grind

private theorem or_zero {x y : F} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (z : x + y + (x * y) * (-1) = 0) : x = 0 ∧ y = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try exact ⟨rfl, rfl⟩) <;>
    exact (by decide : ¬ (_ : F) = 0) z |>.elim

private theorem or3_zero {x y z : F} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1)
    (zero : x + y + z + (y * z) * (-1) + (x * (y + z + (y * z) * (-1))) * (-1) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    (try exact ⟨rfl, rfl, rfl⟩) <;> exact (by decide : ¬ (_ : F) = 0) zero |>.elim

private theorem binary_value {events : List Event} {r : Frame}
    (p : Checked events (Source.expr 2).requirements r) :
    cell r.cur 156 = cell r.cur 25 * cell r.cur 157 + cell r.cur 62 * cell r.cur 159 +
      total #[] r binaryGate *
        (cell r.cur 161 + cell r.cur 162 + (cell r.cur 161 * cell r.cur 162) * (-1)) := by
  have eq := p.gatedEq (gate := c 0) (left := c 156)
    (right := .add (.add (c 158) (c 160)) (c 164)) (by decide) p.live
  simp only [total] at eq
  rw [eq, product_eq p (lhs := c 25) (rhs := c 157) (out := 158) (by decide),
    product_eq p (lhs := c 62) (rhs := c 159) (out := 160) (by decide),
    product_eq p (lhs := binaryGate) (rhs := either (c 161) (c 162) 163) (out := 164) (by decide)]
  simp only [either, total]
  rw [product_eq p (lhs := c 161) (rhs := c 162) (out := 163) (by decide)]
  rfl

private theorem inactive_binary {events : List Event} {r : Frame} (h : CheckedRow events 2 r)
    (app : cell r.cur 9 ≠ 4) (lam : cell r.cur 9 ≠ 5) (pi : cell r.cur 9 ≠ 6) :
    total #[] r binaryGate = 0 := by
  simp [binaryGate, total, h.gate4.2 app, h.gate5.2 lam, h.gate6.2 pi]

theorem fvar_request {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) (p : Checked events (Source.expr 2).requirements r)
    (kind : cell r.cur 9 = 1) (flagZero : cell r.cur 156 = 0) :
    ((128, [cell r.cur 11, 0]), (1 : F)) ∈ events := by
  have on := h.gate1.1 kind
  have off := h.gate3.2 (by rw [kind]; decide)
  have bin := inactive_binary h (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
  have value := binary_value p
  have flag : cell r.cur 157 = 0 := by simpa [flagZero, on, off, bin] using value.symm
  have sent := p.requestAt (bus := 128) (cols := [11, 157]) (gate := c 25) (by decide) on
  simpa only [List.map_cons, List.map_nil, flag] using sent

theorem const_request {events : List Event} {r : Frame}
    (h : CheckedRow events 2 r) (p : Checked events (Source.expr 2).requirements r)
    (kind : cell r.cur 9 = 3) (flagZero : cell r.cur 156 = 0) :
    ((127, [cell r.cur 10, 0]), (1 : F)) ∈ events := by
  have on := h.gate3.1 kind
  have off := h.gate1.2 (by rw [kind]; decide)
  have bin := inactive_binary h (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
  have value := binary_value p
  have flag : cell r.cur 159 = 0 := by simpa [flagZero, on, off, bin] using value.symm
  have sent := p.requestAt (bus := 127) (cols := [10, 159]) (gate := c 62) (by decide) on
  simpa only [List.map_cons, List.map_nil, flag] using sent

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem binary_requests (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {r : Frame}
    (h : CheckedRow events 2 r) (p : Checked events (Source.expr 2).requirements r)
    (kinds : cell r.cur 9 = 4 ∨ cell r.cur 9 = 5 ∨ cell r.cur 9 = 6)
    (flagZero : cell r.cur 156 = 0) :
    ((128, [cell r.cur 10, 0]), (1 : F)) ∈ events ∧
    ((128, [cell r.cur 11, 0]), (1 : F)) ∈ events := by
  have on := (h.binaryGates kinds).1
  have differs {tag : F} (a : (4 : F) ≠ tag) (b : (5 : F) ≠ tag) (c' : (6 : F) ≠ tag) :
      cell r.cur 9 ≠ tag :=
    fun e => kinds.elim (fun k => a (k.symm.trans e)) fun ks =>
      ks.elim (fun k => b (k.symm.trans e)) (fun k => c' (k.symm.trans e))
  have noFvar := h.gate1.2 (differs (by decide) (by decide) (by decide))
  have noConst := h.gate3.2 (differs (by decide) (by decide) (by decide))
  have left : ((128, [cell r.cur 10, cell r.cur 161]), (1 : F)) ∈ events :=
    p.requestAt (bus := 128) (cols := [10, 161]) (gate := binaryGate) (by decide) on
  have right : ((128, [cell r.cur 11, cell r.cur 162]), (1 : F)) ∈ events :=
    p.requestAt (bus := 128) (cols := [11, 162]) (gate := binaryGate) (by decide) on
  have z := binary_value p
  simp only [flagZero, noFvar, noConst, on, Fin.zero_mul, Fin.zero_add, Fin.one_mul] at z
  obtain ⟨x, y⟩ := or_zero (unit_bit batch checked (.inr rfl) left)
    (unit_bit batch checked (.inr rfl) right) z.symm
  exact ⟨x ▸ left, y ▸ right⟩

private theorem ternary_value {events : List Event} {r : Frame}
    (p : Checked events (Source.expr 3).requirements r) :
    let v := cell r.cur
    v 141 = v 25 * (v 142 + v 143 + v 144 + (v 143 * v 144) * (-1) +
        (v 142 * (v 143 + v 144 + (v 143 * v 144) * (-1))) * (-1)) +
      v 84 * (v 148 + v 149 + (v 148 * v 149) * (-1)) := by
  have eq := p.gatedEq (gate := c 0) (left := c 141)
    (right := .add (c 147) (c 151)) (by decide) p.live
  simp only [total] at eq
  change cell r.cur 141 = _
  rw [eq, product_eq p (lhs := c 25)
    (rhs := .add (either (.add (c 142) (c 143)) (c 144) 145) (.mul (c 146) (.lit (-1)))) (out := 147) (by decide),
    product_eq p (lhs := c 84) (rhs := either (c 148) (c 149) 150) (out := 151) (by decide)]
  simp only [either, total]
  rw [product_eq p (lhs := c 142) (rhs := either (c 143) (c 144) 145) (out := 146) (by decide),
    product_eq p (lhs := c 143) (rhs := c 144) (out := 145) (by decide),
    product_eq p (lhs := c 148) (rhs := c 149) (out := 150) (by decide)]
  simp only [either, total, product_eq p (lhs := c 143) (rhs := c 144) (out := 145) (by decide)]

theorem let_requests (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {r : Frame}
    (h : CheckedRow events 3 r) (p : Checked events (Source.expr 3).requirements r)
    (kind : cell r.cur 9 = 7) (flagZero : cell r.cur 141 = 0) :
    ((128, [cell r.cur 10, 0]), (1 : F)) ∈ events ∧
    ((128, [cell r.cur 11, 0]), (1 : F)) ∈ events ∧
    ((128, [cell r.cur 12, 0]), (1 : F)) ∈ events := by
  have on := h.gate7.1 kind
  have off := h.gate8.2 (by rw [kind]; decide)
  have type : ((128, [cell r.cur 10, cell r.cur 142]), (1 : F)) ∈ events :=
    p.requestAt (bus := 128) (cols := [10, 142]) (gate := c 25) (by decide) on
  have value : ((128, [cell r.cur 11, cell r.cur 143]), (1 : F)) ∈ events :=
    p.requestAt (bus := 128) (cols := [11, 143]) (gate := c 25) (by decide) on
  have body : ((128, [cell r.cur 12, cell r.cur 144]), (1 : F)) ∈ events :=
    p.requestAt (bus := 128) (cols := [12, 144]) (gate := c 25) (by decide) on
  have z := ternary_value p
  simp only [flagZero, on, off, Fin.one_mul, Fin.zero_mul, Fin.add_zero] at z
  obtain ⟨x, y, w⟩ := or3_zero (unit_bit batch checked (.inr rfl) type)
    (unit_bit batch checked (.inr rfl) value) (unit_bit batch checked (.inr rfl) body) z.symm
  exact ⟨x ▸ type, y ▸ value, w ▸ body⟩

theorem proj_requests (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {r : Frame}
    (h : CheckedRow events 3 r) (p : Checked events (Source.expr 3).requirements r)
    (kind : cell r.cur 9 = 8) (flagZero : cell r.cur 141 = 0) :
    ((127, [cell r.cur 10, 0]), (1 : F)) ∈ events ∧
    ((128, [cell r.cur 12, 0]), (1 : F)) ∈ events := by
  have on := h.gate8.1 kind
  have off := h.gate7.2 (by rw [kind]; decide)
  have owner : ((127, [cell r.cur 10, cell r.cur 148]), (1 : F)) ∈ events :=
    p.requestAt (bus := 127) (cols := [10, 148]) (gate := c 84) (by decide) on
  have target : ((128, [cell r.cur 12, cell r.cur 149]), (1 : F)) ∈ events :=
    p.requestAt (bus := 128) (cols := [12, 149]) (gate := c 84) (by decide) on
  have z := ternary_value p
  simp only [flagZero, on, off, Fin.one_mul, Fin.zero_mul, Fin.zero_add] at z
  obtain ⟨x, y⟩ := or_zero (unit_bit batch checked (.inl rfl) owner)
    (unit_bit batch checked (.inr rfl) target) z.symm
  exact ⟨x ▸ owner, y ▸ target⟩

end VLean.K.Privacy
