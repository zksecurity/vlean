import Proof.K.Nested.Replace.Read
import Proof.K.LevelNorm.Facts

/-! Interpretation of K48, including the canonical all-zero negative payload. -/

set_option autoImplicit false
namespace VLean.K.Nested.Replace
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def PhResult (names : Names) (d : Decoders)
    (ok slot us : F) (result : Option (ConLeche.Name × List ConLeche.Level)) : Prop :=
  (ok = 0 ∧ slot = 0 ∧ us = 0 ∧ result = none) ∨
    (ok = 1 ∧ result = some (names.constant (d.slot slot), readLevels names d us))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {names : Names}

local notation "atC" => cell r.cur

private theorem ph_no_fvar (t f : ConLeche.Expr) (b n : Nat)
    (notVar : ∀ i ty, t ≠ .fvar i ty) :
    (ConLeche.Expr.app f t).phApp? b (n+1) = none := by
  cases t <;> simp_all [ConLeche.Expr.phApp?]

private theorem notFvar_at (store : Store key params pvs heights traces events d)
    (live : Active params events phBadKind r) (ne : atC 108 ≠ 1) :
    ∀ i ty, readTerm names d traces (atC 107) ≠ .fvar i ty := by
  obtain ⟨row, value, ht, _, _, _⟩ := Apps.expr_at store live (start := 107) (by decide)
  have notOne : (atC 108).val ≠ 1 := fun h => ne (Fin.ext h)
  intro i ty
  rw [readTerm, value]
  unfold construct
  rw [ht]
  split <;> simp_all [term, Core.Primitive.Literal.expr]

private theorem other_at (store : Store key params pvs heights traces events d)
    (live : Active params events phOther r) (noConst : atC 87 ≠ 3) (noApp : atC 87 ≠ 4)
    (count : Nat) : (readTerm names d traces (atC 86)).phApp? count (atC 95).val = none := by
  obtain ⟨row, value, ht, _, _, _⟩ := Apps.expr_at store live (start := 86) (by decide)
  have nc : (atC 87).val ≠ 3 := fun h => noConst (Fin.ext h)
  have na : (atC 87).val ≠ 4 := fun h => noApp (Fin.ext h)
  rw [readTerm, value]
  unfold construct
  rw [ht]
  split <;> simp_all [term, ConLeche.Expr.phApp?, Core.Primitive.Literal.expr]

theorem npPhApp_of_request (store : Store key params pvs heights traces events d)
    (checked : checkPh key = true) (names : Names) {e b n ok slot us : F}
    (sent : ((178, [e, b, n, ok, slot, us]), (1 : F)) ∈ events) :
    PhResult names d ok slot us ((readTerm names d traces e).phApp? b.val n.val) := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e n ok slot us with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 178 ≠ 2) sent
    simp only [phMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [phBase, phStep, phBadIndex, phBadKind, phZero, phConstSucc, phOther,
        member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · have src := const_at (names := names) store live (start := 110) (by decide) (by decide)
      have slot := live.column (col := 112) (rhs := c 86) (by decide)
      have levels := live.column (col := 113) (rhs := c 119) (by decide)
      exact .inr ⟨rfl, by simp [src, total, slot, levels, ConLeche.Expr.phApp?]⟩
    · have src := app_at (names := names) store live (start := 89) (f := 98) (x := 116)
        (by decide) (by decide) (by decide) (by decide)
      have arg := fvar_at (names := names) store live (start := 116) (index := .add (c 83) (c 107))
        (by decide) (by decide) (by decide)
      have count := valAddOne (live.natBound (col := 107) (by decide))
      have index := LevelNorm.val_add (live.natBound (col := 83) (by decide))
        (live.natBound (col := 107) (by decide))
      have child := ih _ (rank ▸ (by rw [src]; simp +arith [total]))
        (live.request (message := [c 98, c 83, c 107, c 110, c 86, c 113]) (by decide)) rfl
      simpa [src, arg, total, count, index, ConLeche.Expr.phApp?] using child
    · have src := app_at (names := names) store live (start := 86) (f := 95) (x := 110)
        (by decide) (by decide) (by decide) (by decide)
      have arg := fvar_at (names := names) store live (start := 110) (index := c 104)
        (by decide) (by decide) (by decide)
      have count := valAddOne (live.natBound (col := 107) (by decide))
      have different := reject_of_live live (bit := 119)
        (value := .add (.add (.mul (c 83) (k (-1))) (c 104)) (.mul (c 107) (k (-1))))
        (fun p hp => List.mem_append_right _ hp)
      have unequal : (cell r.cur 104).val ≠ (cell r.cur 83).val + (cell r.cur 107).val := by
        intro same
        have field : cell r.cur 104 = cell r.cur 83 + cell r.cur 107 := by
          apply Fin.ext
          rw [Fin.val_add, ← same, Nat.mod_eq_of_lt (cell r.cur 104).isLt]
        apply different
        simp only [total, field]
        grind
      exact .inl ⟨rfl, rfl, rfl, by simp [src, arg, total, count, ConLeche.Expr.phApp?, unequal]⟩
    · obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live (start := 86) (by decide)
      have tag := live.column (col := 87) (rhs := k 4) (by decide)
      have arg := live.column (col := 89) (rhs := c 107) (by decide)
      have bad := field_ne_of_reject live (col := 108) (bit := 116) (tag := 1)
        (fun p hp => List.mem_append_right _ hp)
      have count := valAddOne (live.natBound (col := 104) (by decide))
      refine .inl ⟨rfl, rfl, rfl, ?_⟩
      simp only [total] at tag arg
      rw [count]
      change (term names id (readExpr d traces (cell r.cur 86))).phApp? _ _ = _
      rw [value]
      simp only [construct, ht, hx, hy, tag, arg]
      exact ph_no_fvar _ _ _ _ (notFvar_at store live bad)
    · obtain ⟨row, value, ht, _, _, _⟩ := Apps.expr_at store live (start := 86) (by decide)
      have tag := live.column (col := 87) (rhs := k 4) (by decide)
      exact .inl ⟨rfl, rfl, rfl, by simp [readTerm, value, construct, ht, tag, total, term,
        ConLeche.Expr.phApp?]⟩
    · have src := const_at (names := names) store live (start := 86) (by decide) (by decide)
      have count := valAddOne (live.natBound (col := 95) (by decide))
      exact .inl ⟨rfl, rfl, rfl, by simp [src, count, ConLeche.Expr.phApp?]⟩
    · have nc := field_ne_of_reject live (col := 87) (bit := 98) (tag := 3)
        (fun p hp => List.mem_append_left _ hp)
      have na := field_ne_of_reject live (col := 87) (bit := 100) (tag := 4)
        (fun p hp => List.mem_append_right _ hp)
      exact .inl ⟨rfl, rfl, rfl, other_at store live nc na _⟩

end VLean.K.Nested.Replace
