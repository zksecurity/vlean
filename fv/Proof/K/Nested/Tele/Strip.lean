import Proof.K.Nested.Tele.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request Active)
open Judgment.Stuck (array_nil checkConcat readsConcat)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npStrip_of_request (store : Store key params pvs heights traces events d)
    (checked : checkStrip key = true) (concat : checkConcat key = true) (names : Names)
    {e n ds body : F} (sent : ((199, [e, n, ds, body]), (1 : F)) ∈ events) :
    ConLeche.Expr.stripPis n.val (readTerm names d traces e) =
      some (readTerms names d traces ds, readTerm names d traces body) := by
  induction rank : n.val using Nat.strong_induction_on generalizing e n ds body with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 199 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 17) (by decide) (h.poly (e := c 18) (by decide))
      rw [← rank]
      simp [ConLeche.Expr.stripPis, readTerms, nil]
    · have input := binder_at names store h (start := 39) (body := 7) (tag := 6)
        (.inr rfl) (by decide) (by decide) (by decide)
      have dom := h.column (col := 41) (rhs := c 65) (by decide)
      simp only [total, ite_eq_right (by decide : (6 : F) ≠ 5)] at input dom
      have output := cons_terms_at names store (readsConcat store concat) h
        (nil := 51) (single := 58) (head := 65) (tail := 25) (out := 32)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have count := valAddOne (h.natBound (col := 48) (by decide))
      have smaller : (cell r.cur 48).val < (cell r.cur 48).val + 1 := Nat.lt_succ_self _
      rw [← count, rank] at smaller
      have prev := ih _ smaller
        (h.request (message := [c 7, c 48, c 25, c 16]) (by decide)) rfl
      simp only [total] at prev
      rw [← rank, count, input, dom, output]
      simp [ConLeche.Expr.stripPis, prev]

theorem npStripL_of_request (store : Store key params pvs heights traces events d)
    (checked : checkStripL key = true) (concat : checkConcat key = true) (names : Names)
    {e n ds body : F} (sent : ((200, [e, n, ds, body]), (1 : F)) ∈ events) :
    ConLeche.Expr.stripLams n.val (readTerm names d traces e) =
      some (readTerms names d traces ds, readTerm names d traces body) := by
  induction rank : n.val using Nat.strong_induction_on generalizing e n ds body with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 200 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 22) (by decide) (h.poly (e := c 23) (by decide))
      rw [← rank]
      simp [ConLeche.Expr.stripLams, readTerms, nil]
    · have input := binder_at names store h (start := 36) (body := 4) (tag := 5)
        (.inl rfl) (by decide) (by decide) (by decide)
      have dom := h.column (col := 38) (rhs := c 62) (by decide)
      simp only [total, ite_true] at input dom
      have output := cons_terms_at names store (readsConcat store concat) h
        (nil := 48) (single := 55) (head := 62) (tail := 22) (out := 29)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have count := valAddOne (h.natBound (col := 45) (by decide))
      have smaller : (cell r.cur 45).val < (cell r.cur 45).val + 1 := Nat.lt_succ_self _
      rw [← count, rank] at smaller
      have prev := ih _ smaller
        (h.request (message := [c 4, c 45, c 22, c 13]) (by decide)) rfl
      simp only [total] at prev
      rw [← rank, count, input, dom, output]
      simp [ConLeche.Expr.stripLams, prev]

private theorem piAllStop_value (names : Names) (d : Decoders) (read : F → VLean.Expr)
    (id' : F) (row : Array F) (notPi : cell row 9 ≠ 6) :
    (term names id (construct d read id' row)).piBinders =
      ([], term names id (construct d read id' row)) := by
  simp only [construct]
  split <;> try rfl
  · next ht =>
      exact (notPi (Fin.ext ht)).elim

theorem npPiAll_of_request (store : Store key params pvs heights traces events d)
    (checked : checkPiAll key = true) (concat : checkConcat key = true) (names : Names)
    {e n ds res : F} (sent : ((201, [e, n, ds, res]), (1 : F)) ∈ events) :
    (readTerm names d traces e).piBinders =
      (readTerms names d traces ds, readTerm names d traces res) ∧
    n.val = (readTerms names d traces ds).length := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e n ds res with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 201 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 17) (by decide) (h.poly (e := c 18) (by decide))
      have tag := h.tag (col := 25) (bit := 33) (inverse := 34) (tag := 6)
        (fun p mem => List.mem_append_left _ mem)
      have bit := h.poly (e := c 33) (by decide)
      obtain ⟨row, decoded, ht, _, _, _⟩ := Apps.expr_at store h (start := 24) (by decide)
      have notPi : cell row 9 ≠ 6 := by
        intro pi
        have one := tag.1 (ht ▸ pi)
        exact (by decide : (0 : F) ≠ 1) (bit.symm.trans one)
      simpa only [readTerms, readTerm, nil, List.map_nil, List.length_nil, decoded, show (0 : F).val = 0 from rfl, and_true] using
        piAllStop_value names d (readExpr d traces) (cell r.cur 24) row notPi
    · have input := binder_at names store h (start := 45) (body := 22) (tag := 6)
        (.inr rfl) (by decide) (by decide) (by decide)
      have dom := h.column (col := 47) (rhs := c 80) (by decide)
      simp only [total, ite_eq_right (by decide : (6 : F) ≠ 5)] at input dom
      have output := cons_terms_at names store (readsConcat store concat) h
        (nil := 57) (single := 73) (head := 80) (tail := 31) (out := 38)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have smaller : sizeOf (readTerm names d traces (cell r.cur 22)) <
          sizeOf (readTerm names d traces (cell r.cur 45)) := by rw [input]; simp +arith
      obtain ⟨prev, len⟩ := ih _ (rank ▸ smaller)
        (h.request (message := [c 22, c 54, c 31, c 64]) (by decide)) rfl
      have count := valAddOne (h.natBound (col := 54) (by decide))
      simp only [total] at prev len
      rw [input, dom, output, count, len]
      simp [ConLeche.Expr.piBinders, prev]

end VLean.K.Nested.Tele
