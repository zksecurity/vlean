import Proof.K.Nested.Tele.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Judgment.Stuck (array_nil checkConcat readsConcat)
open CoreSoundness (Names)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private theorem valZero : (0 : F).val = 0 := rfl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npOpen_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOpen key = true) (concat : checkConcat key = true)
    (inst : Shift.checkOne key = true) (names : Names)
    {e n i fvs body : F} (sent : ((202, [e, n, i, fvs, body]), (1 : F)) ∈ events) :
    ConLeche.openPisAtFvars n.val (readTerm names d traces e) i.val =
      some (readTerms names d traces fvs, readTerm names d traces body) := by
  induction rank : n.val using Nat.strong_induction_on generalizing e n i fvs body with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 202 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 26) (by decide) (h.poly (e := c 27) (by decide))
      rw [← rank]
      simp [ConLeche.openPisAtFvars, readTerms, nil]
    · have input := binder_at names store h (start := 53) (body := 17) (tag := 6)
        (.inr rfl) (by decide) (by decide) (by decide)
      have dom := h.column (col := 55) (rhs := c 44) (by decide)
      have fv := fvar_at names store h (start := 62) (type := 44) (index := c 78)
        (by decide) (by decide) (by decide) (by decide)
      have output := cons_terms_at names store (readsConcat store concat) h
        (nil := 84) (single := 98) (head := 62) (tail := 91) (out := 71)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have substBody := Shift.npInst1_of_request store inst names
        (h.request (message := [c 17, c 62, k 0, c 26]) (by decide))
      have count := valAddOne (h.natBound (col := 81) (by decide))
      have index := valAddOne (h.natBound (col := 78) (by decide))
      have smaller : (cell r.cur 81).val < (cell r.cur 81).val + 1 := Nat.lt_succ_self _
      rw [← count, rank] at smaller
      have prev := ih _ smaller
        (h.request (message := [c 26, c 81, .add (k 1) (c 78), c 91, c 35]) (by decide)) rfl
      simp only [total, valZero, ite_eq_right (by decide : (6 : F) ≠ 5)] at input dom fv substBody prev
      rw [index, substBody, fv] at prev
      rw [← rank, count, input, dom, output, fv]
      simp [ConLeche.openPisAtFvars, prev]

theorem npInstPis_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInstPis key = true) (concat : checkConcat key = true)
    (inst : Shift.checkOne key = true) (names : Names)
    {xs e out : F} (sent : ((203, [xs, e, out]), (1 : F)) ∈ events) :
    ConLeche.instPisWith (readTerms names d traces xs) (readTerm names d traces e) =
      some (readTerm names d traces out) := by
  induction length : (readTerms names d traces xs).length using Nat.strong_induction_on
      generalizing xs e out with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 203 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 31) (by decide) (h.poly (e := c 32) (by decide))
      simp [ConLeche.instPisWith, readTerms, nil]
    · have input := binder_at names store h (start := 127) (body := 109) (tag := 6)
        (.inr rfl) (by decide) (by decide) (by decide)
      have args := cons_terms_at names store (readsConcat store concat) h
        (nil := 136) (single := 152) (head := 100) (tail := 159) (out := 166)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have substBody := Shift.npInst1_of_request store inst names
        (h.request (message := [c 109, c 100, k 0, c 118]) (by decide))
      have smaller : (readTerms names d traces (cell r.cur 159)).length <
          (readTerms names d traces (cell r.cur 166)).length := by simp [args]
      have prev := ih _ (length ▸ smaller)
        (h.request (message := [c 159, c 118, c 143]) (by decide)) rfl
      simp only [total, valZero, ite_eq_right (by decide : (6 : F) ≠ 5)] at input substBody prev
      rw [substBody] at prev
      simpa only [args, input, ConLeche.instPisWith] using prev

theorem npPiDomsWith_of_request (store : Store key params pvs heights traces events d)
    (checked : checkPiDoms key = true) (concat : checkConcat key = true)
    (inst : Shift.checkOne key = true) (names : Names)
    {xs e ds rest : F} (sent : ((204, [xs, e, ds, rest]), (1 : F)) ∈ events) :
    ConLeche.targetPiDomsWith (readTerms names d traces xs) (readTerm names d traces e) =
      some (readTerms names d traces ds) ∧
    ConLeche.instPisWith (readTerms names d traces xs) (readTerm names d traces e) =
      some (readTerm names d traces rest) := by
  induction length : (readTerms names d traces xs).length using Nat.strong_induction_on
      generalizing xs e ds rest with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 204 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
    · have args := array_nil h store (start := 116) (by decide) (h.poly (e := c 117) (by decide))
      have doms := array_nil h store (start := 100) (by decide) (h.poly (e := c 101) (by decide))
      simp [ConLeche.targetPiDomsWith, ConLeche.instPisWith, readTerms, args, doms]
    · have input := binder_at names store h (start := 68) (body := 27) (tag := 6)
        (.inr rfl) (by decide) (by decide) (by decide)
      have dom := h.column (col := 70) (rhs := c 45) (by decide)
      have args := cons_terms_at names store (readsConcat store concat) h
        (nil := 77) (single := 93) (head := 114) (tail := 100) (out := 123)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have doms := cons_terms_at names store (readsConcat store concat) h
        (nil := 77) (single := 54) (head := 45) (tail := 107) (out := 61)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have substBody := Shift.npInst1_of_request store inst names
        (h.request (message := [c 27, c 114, k 0, c 36]) (by decide))
      have smaller : (readTerms names d traces (cell r.cur 100)).length <
          (readTerms names d traces (cell r.cur 123)).length := by simp [args]
      obtain ⟨prevDoms, prevRest⟩ := ih _ (length ▸ smaller)
        (h.request (message := [c 100, c 36, c 107, c 84]) (by decide)) rfl
      simp only [total, valZero, ite_eq_right (by decide : (6 : F) ≠ 5)] at input dom substBody prevDoms prevRest
      rw [substBody] at prevDoms prevRest
      rw [input, dom, args, doms]
      simp [ConLeche.targetPiDomsWith, ConLeche.instPisWith, prevDoms, prevRest]

end VLean.K.Nested.Tele
