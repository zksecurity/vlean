import Proof.K.Family.Recursive.Occurrence
import Proof.K.Abstraction

/-! Unit requests on ClosePi (62), CloseLam (63), LocalsAfter (64) and
ArrayOccurs (80), and the reads of an expression or array record in a row. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl Core Expressions
open Judgment.Application (Store ExprRequest)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil array_snoc)
open LevelNorm (Member)
open Nested.Apps (exprRecord arrayRecord)
open Nested.Occur (bit)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

section Reads
variable (store : Store key params pvs heights traces events d) {start : Nat}
  (sent : ExprRequest events r start)
include store sent

theorem fvar_read (tag : cell r.cur (start+1) = 1) : readExpr d traces (cell r.cur start) =
    .fvar (cell r.cur (start+2)).val (readExpr d traces (cell r.cur (start+3))) := by
  obtain ⟨row, same, kind, x, y⟩ := store.read_ctor sent.fields
  simpa [construct, kind, x, y, tag] using same

theorem app_read (tag : cell r.cur (start+1) = 4) : readExpr d traces (cell r.cur start) =
    .app (readExpr d traces (cell r.cur (start+2))) (readExpr d traces (cell r.cur (start+3))) := by
  obtain ⟨row, same, kind, x, y⟩ := store.read_ctor sent.fields
  simpa [construct, kind, x, y, tag] using same

theorem lam_read (tag : cell r.cur (start+1) = 5) : readExpr d traces (cell r.cur start) =
    .lam (readExpr d traces (cell r.cur (start+2))) (readExpr d traces (cell r.cur (start+3))) := by
  obtain ⟨row, same, kind, x, y⟩ := store.read_ctor sent.fields
  simpa [construct, kind, x, y, tag] using same

theorem pi_read (tag : cell r.cur (start+1) = 6) : readExpr d traces (cell r.cur start) =
    .pi (readExpr d traces (cell r.cur (start+2))) (readExpr d traces (cell r.cur (start+3))) := by
  obtain ⟨row, same, kind, x, y⟩ := store.read_ctor sent.fields
  simpa [construct, kind, x, y, tag] using same

/-- The loose bound and the local bound are the recorded ones. -/
theorem attributes_read : Expressions.Attributes (readExpr d traces (cell r.cur start))
    (cell r.cur (start+5)) (cell r.cur (start+6)) (cell r.cur (start+7)) :=
  store.batch.unit_attributes store.expressions store.agrees sent.fields

end Reads

/-- The recorded bounds of an array. -/
theorem array_attributes (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : arrayRecord m.selector start ∈ m.reads) :
    Arrays.Attributes (Arrays.readArray d traces (cell r.cur start))
      (cell r.cur (start+5)) (cell r.cur (start+6)) :=
  (Arrays.expression_array store.batch store.expressions store.arrays store.agrees
    (h.record mem)).2.2.1

/-- The row that closes over the last local. The two binder kinds share it. -/
theorem closeSnoc_read (store : Store key params pvs heights traces events d)
    (abs : Judgment.Binders.ReadsAbs d traces events) {sel mult bus : Nat} {tag : F}
    (live : Active params events (closeSnoc sel mult bus tag) r) :
    let e := readExpr d traces (cell r.cur 44)
    let ty := readExpr d traces (cell r.cur 16)
    let body := readExpr d traces (cell r.cur 32)
    let depth := (cell r.cur 41).val
    Arrays.readArray d traces (cell r.cur 94) =
        Arrays.readArray d traces (cell r.cur 69) ++ [.fvar depth ty] ∧
      body.fvb ≤ depth ∧ Abs e [.fvar depth ty] depth 0 body ∧ e.lbr = 0 ∧
      (readExpr d traces (cell r.cur 60)).lbr = 0 ∧ cell r.cur 77 = tag ∧
      cell r.cur 78 = cell r.cur 16 ∧ cell r.cur 79 = cell r.cur 32 := by
  intro e ty body depth
  have entry := fvar_read store (live.expr (start := 85) (by simp [closeSnoc, exprRecord]))
    (live.column (col := 86) (rhs := k 1) (by simp [closeSnoc]))
  rw [live.column (col := 87) (rhs := c 41) (by simp [closeSnoc]),
    live.column (col := 88) (rhs := c 16) (by simp [closeSnoc])] at entry
  have whole := array_snoc live store (start := 94) (prior := 69) (entry := 85)
    (by simp [closeSnoc, arrayRecord]) (live.column (rhs := k 1) (by simp [closeSnoc]))
    (live.column (rhs := c 69) (by simp [closeSnoc]))
    (live.column (rhs := c 85) (by simp [closeSnoc]))
  have nil := array_nil live store (start := 53) (by simp [closeSnoc, arrayRecord])
    (live.poly (e := c 54) (by simp [closeSnoc]))
  have single := array_snoc live store (start := 25) (prior := 53) (entry := 85)
    (by simp [closeSnoc, arrayRecord]) (live.column (rhs := k 1) (by simp [closeSnoc]))
    (live.column (rhs := c 53) (by simp [closeSnoc]))
    (live.column (rhs := c 85) (by simp [closeSnoc]))
  rw [nil, entry, List.nil_append] at single
  have abstracted := abs (live.request (bus := 11) (message := [c 44, c 25, c 41, k 0, c 32])
    (by simp [closeSnoc]))
  simp only [total] at abstracted
  rw [single] at abstracted
  have attrBody := attributes_read store (live.expr (start := 32) (by simp [closeSnoc, exprRecord]))
  have attrE := attributes_read store (live.expr (start := 44) (by simp [closeSnoc, exprRecord]))
  have attrOut := attributes_read store (live.expr (start := 60) (by simp [closeSnoc, exprRecord]))
  have diff := live.bound (s := Nested.Occur.splitAt sel (c 38 *ₑ k (-1) +ₑ c 41) 101)
    (by simp [closeSnoc]) live.live
  refine ⟨by rw [whole, entry]; rfl, ?_, abstracted, ?_, ?_,
    live.column (rhs := k tag) (by simp [closeSnoc]),
    live.column (rhs := c 16) (by simp [closeSnoc]),
    live.column (rhs := c 32) (by simp [closeSnoc])⟩
  · rw [show body.fvb = _ from attrBody.2.1]
    exact le28 (Arrays.entry_bounds store.batch store.expressions
      (live.expr (start := 32) (by simp [closeSnoc, exprRecord])).fields).2 diff
      (by simp only [Nested.Occur.splitAt, total]; grind)
  · exact attrE.1.trans (congrArg Fin.val (live.poly (e := c 49) (by simp [closeSnoc])))
  · exact attrOut.1.trans (congrArg Fin.val (live.poly (e := c 65) (by simp [closeSnoc])))

/-- The row that closes over no local. -/
theorem closeNil_read (store : Store key params pvs heights traces events d) {sel mult bus : Nat}
    (live : Active params events (closeNil sel mult bus) r) :
    Arrays.readArray d traces (cell r.cur 25) = [] ∧
      (readExpr d traces (cell r.cur 16)).lbr = 0 := by
  have attr := attributes_read store (live.expr (start := 16) (by simp [closeNil, exprRecord]))
  exact ⟨array_nil live store (start := 25) (by simp [closeNil, arrayRecord])
    (live.poly (e := c 26) (by simp [closeNil])),
    attr.1.trans (congrArg Fin.val (live.poly (e := c 21) (by simp [closeNil])))⟩

theorem readsClosePi (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (abs : Judgment.Binders.ReadsAbs d traces events)
    {e args out : F} (sent : ((62, [e, args, out]), (1 : F)) ∈ events) :
    ClosePi Abs (readExpr d traces e) (Arrays.readArray d traces args) (readExpr d traces out) := by
  induction n : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing e args out with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 62) (members := closePiMembers) (by simp [rules]))
      (by decide) sent
    simp only [closePiMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [closeNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      obtain ⟨nil, closed⟩ := closeNil_read store live
      rw [nil]
      exact .close_pi_nil _ closed
    · simp only [closeSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      obtain ⟨snoc, bound, abstracted, src, dst, tag, domain, body⟩ := closeSnoc_read store abs live
      have binder := pi_read store (live.expr (start := 76) (by decide)) tag
      rw [domain, body] at binder
      have prev := ih _ (by rw [← n, snoc]; simp [total])
        (live.request (bus := 62) (message := [c 76, c 69, c 60]) (by decide)) rfl
      simp only [total] at prev
      rw [binder] at prev
      rw [snoc]
      exact .close_pi_snoc _ _ _ _ _ _ bound abstracted prev src dst

theorem readsCloseLam (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (abs : Judgment.Binders.ReadsAbs d traces events)
    {e args out : F} (sent : ((63, [e, args, out]), (1 : F)) ∈ events) :
    CloseLam Abs (readExpr d traces e) (Arrays.readArray d traces args)
      (readExpr d traces out) := by
  induction n : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing e args out with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 63) (members := closeLamMembers) (by simp [rules]))
      (by decide) sent
    simp only [closeLamMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [closeNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      obtain ⟨nil, closed⟩ := closeNil_read store live
      rw [nil]
      exact .close_lam_nil _ closed
    · simp only [closeSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      obtain ⟨snoc, bound, abstracted, src, dst, tag, domain, body⟩ := closeSnoc_read store abs live
      have binder := lam_read store (live.expr (start := 76) (by decide)) tag
      rw [domain, body] at binder
      have prev := ih _ (by rw [← n, snoc]; simp [total])
        (live.request (bus := 63) (message := [c 76, c 69, c 60]) (by decide)) rfl
      simp only [total] at prev
      rw [binder] at prev
      rw [snoc]
      exact .close_lam_snoc _ _ _ _ _ _ bound abstracted prev src dst

theorem readsOrder (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) {xs depth : F}
    (sent : ((64, [xs, depth]), (1 : F)) ∈ events) :
    LocalsAfter (Arrays.readArray d traces xs) depth.val := by
  induction n : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
    generalizing xs depth with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 64) (members := orderMembers) (by simp [rules]))
      (by decide) sent
    simp only [orderMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [orderNil, orderSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl⟩ := payload
    · rw [array_nil live store (start := 19) (by decide) (live.poly (e := c 20) (by decide))]
      exact .locals_after_nil _
    · have snoc := array_snoc live store (start := 35) (prior := 19) (entry := 26) (by decide)
        (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 19) (by decide))
        (live.column (rhs := c 26) (by decide))
      have entry := fvar_read store (live.expr (start := 26) (by decide))
        (live.column (col := 27) (rhs := k 1) (by decide))
      have attr := array_attributes live store (start := 19) (by decide)
      have ordered := live.bound (s := Nested.Occur.splitAt 5 (c 25 *ₑ k (-1) +ₑ c 28) 42)
        (by decide) live.live
      have lower := live.bound (s := Nested.Occur.splitAt 5 (c 16 *ₑ k (-1) +ₑ c 28) 44)
        (by decide) live.live
      have prev := ih _ (by rw [← n, snoc]; simp [total])
        (live.request (bus := 64) (message := [c 19, c 16]) (by decide)) rfl
      rw [snoc, entry]
      refine .locals_after_snoc _ _ _ _ ?_ ?_ prev
      · rw [show arrayFvb (Arrays.readArray d traces (cell r.cur 19)) = _ from attr.fvb_eq]
        exact le28 attr.fvb_lt ordered (by simp only [Nested.Occur.splitAt, total]; grind)
      · exact le28 (live.natBound (col := 16) (by decide)) lower
          (by simp only [Nested.Occur.splitAt, total]; grind)

/-- A zero ArrayOccurs flag: no entry contains the block. -/
theorem readsClear (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (occurs : ReadsOccurs d traces events) {xs block : F}
    (sent : ((80, [xs, block, 0]), (1 : F)) ∈ events) :
    ∀ a ∈ Arrays.readArray d traces xs, Occurs a (Arrays.readArray d traces block) false := by
  suffices all : ∀ {xs block b : F}, ((80, [xs, block, b]), (1 : F)) ∈ events →
      ∃ v, b = bit v ∧ (v = false → ∀ a ∈ Arrays.readArray d traces xs,
        Occurs a (Arrays.readArray d traces block) false) by
    obtain ⟨v, flag, clear⟩ := all sent
    cases v with
    | false => exact clear rfl
    | true => exact ((by decide : (0 : F) ≠ 1) flag).elim
  clear sent
  intro xs block b sent
  induction n : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
    generalizing xs block b with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 80) (members := clearMembers) (by simp [rules]))
      (by decide) sent
    simp only [clearMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [clearNil, clearSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [array_nil live store (start := 23) (by decide) (live.poly (e := c 24) (by decide))]
      exact ⟨false, rfl, fun _ => by simp⟩
    · have snoc := array_snoc live store (start := 48) (prior := 41) (entry := 26) (by decide)
        (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 41) (by decide))
        (live.column (rhs := c 26) (by decide))
      obtain ⟨x, hx, ox⟩ := occurs
        (live.request (bus := 47) (message := [c 26, c 19, c 35]) (by decide))
      obtain ⟨y, hy, prior⟩ := ih _ (by rw [← n, snoc]; simp [total])
        (live.request (bus := 80) (message := [c 41, c 19, c 38]) (by decide)) rfl
      refine ⟨x || y, or_of_flags hx hy (live.poly (e := c 35 *ₑ c 38 -ₑ c 55) (by decide))
        (live.poly (e := c 35 +ₑ c 38 +ₑ c 55 *ₑ k (-1) -ₑ c 16) (by decide)), fun off => ?_⟩
      obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.mp off
      rw [snoc]
      intro a mem
      rcases List.mem_append.mp mem with before | last
      · exact prior rfl a before
      · rw [List.mem_singleton] at last
        subst last
        exact ox

end VLean.K.Family.Recursive
