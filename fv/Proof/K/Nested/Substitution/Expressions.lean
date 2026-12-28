import Proof.K.Nested.Substitution.Arrays
import Proof.K.Nested.Substitution.ExpressionInventory

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions Core
open Judgment.Application (Store)
open Judgment.Normal (Active tagTests)
open Apps (expr_at)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- K22 on decoded expressions, including free-variable annotations. -/
def substExpr (lookup : Nat → Option Level) : VLean.Expr → VLean.Expr
  | .fvar i t => .fvar i (substExpr lookup t)
  | .sort u => .sort (substLevel lookup u)
  | .const s us => .const s (us.map (substLevel lookup))
  | .app f a => .app (substExpr lookup f) (substExpr lookup a)
  | .lam t b => .lam (substExpr lookup t) (substExpr lookup b)
  | .pi t b => .pi (substExpr lookup t) (substExpr lookup b)
  | .letE t v b => .letE (substExpr lookup t) (substExpr lookup v) (substExpr lookup b)
  | .proj s i t => .proj s i (substExpr lookup t)
  | e => e

theorem substLevel_of_lpb_zero (lookup : Nat → Option Level) (u : Level) (h : lpb u = 0) :
    substLevel lookup u = u := by
  induction u <;> simp_all [lpb, substLevel]

private theorem substList_of_lpb_zero (lookup : Nat → Option Level) (us : List Level)
    (h : us.foldr (fun u b => max (lpb u) b) 0 = 0) : us.map (substLevel lookup) = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨hu, hs⟩ := Nat.max_eq_zero_iff.mp h
    simp [substLevel_of_lpb_zero lookup u hu, ih hs]

theorem substExpr_of_lpb_zero (lookup : Nat → Option Level) (e : VLean.Expr)
    (h : exprLpb e = 0) : substExpr lookup e = e := by
  induction e <;>
    simp_all [exprLpb, substExpr, substLevel_of_lpb_zero,
      substList_of_lpb_zero]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

noncomputable abbrev readTerm (d : Decoders) (traces : List (Option Trace)) :=
  readExpr (Arrays.withLevels d traces) traces

private def Below (read : F → VLean.Expr) (traces : List (Option Trace))
    (events : List Event) (parent : F) : Prop :=
  ∀ {src us dst : F}, sizeOf (read src) < sizeOf (read parent) →
    ((174, [src, us, dst]), (1 : F)) ∈ events →
    read dst = substExpr (positionalLookup (Arrays.readLevels traces us)) (read src)

private theorem readSkip (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events exprSkip r) :
    readTerm d traces (cell r.cur 100) =
      substExpr (positionalLookup (Arrays.readLevels traces (cell r.cur 109)))
        (readTerm d traces (cell r.cur 100)) := by
  have sent := (live.expr (start := 100) (by decide)).fields
  have attrs := store.batch.unit_attributes store.expressions store.agrees sent
  have gap := live.bound (s := ⟨c 56, .mul (c 107) (k (-1)), 115, 116⟩)
    List.mem_cons_self live.live
  have le := le28 (right := 0) attrs.2.2.2 gap (by simp only [total]; grind)
  have zero : exprLpb (readTerm d traces (cell r.cur 100)) = 0 := by
    exact attrs.2.2.1.trans (Nat.eq_zero_of_le_zero le)
  exact (substExpr_of_lpb_zero _ _ zero).symm

private theorem readBvar (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events exprBvar r) :
    readTerm d traces (cell r.cur 100) =
      substExpr (positionalLookup (Arrays.readLevels traces (cell r.cur 109)))
        (readTerm d traces (cell r.cur 100)) := by
  obtain ⟨row, src, tag, _, _, _⟩ := expr_at store live (start := 100) (by decide)
  have zero : cell r.cur 101 = 0 := live.poly (e := c 101) (by decide)
  rw [show readTerm d traces (cell r.cur 100) = _ from src]
  simp [construct, tag, zero, substExpr]

private theorem readLit (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (live : Active params events exprLit r) :
    readTerm d traces (cell r.cur 100) =
      substExpr (positionalLookup (Arrays.readLevels traces (cell r.cur 109)))
        (readTerm d traces (cell r.cur 100)) := by
  have testNat := live.test (value := .add (k (-9)) (c 101)) (bit := 115) (inverse := 116)
    (fun e mem => by
      simp only [tagTests, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> decide)
  have testStr := live.test (value := .add (k (-10)) (c 101)) (bit := 117) (inverse := 118)
    (fun e mem => by
      simp only [tagTests, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> decide)
  have one := live.poly (e := .sub (.add (c 115) (c 117)) (k 1)) (by decide)
  have kind : cell r.cur 101 = 9 ∨ cell r.cur 101 = 10 := by
    by_cases hn : -9 + cell r.cur 101 = 0
    · exact .inl (LevelMax.eq_of_shift hn)
    · by_cases hs : -10 + cell r.cur 101 = 0
      · exact .inr (LevelMax.eq_of_shift hs)
      · simp only [total, hn, hs, ite_false] at testNat testStr
        simp only [total, testNat, testStr] at one
        exact (by decide : (0 : F) + 0 - 1 ≠ 0) one |>.elim
  obtain ⟨row, src, tag, _, _, _⟩ := expr_at store live (start := 100) (by decide)
  rw [show readTerm d traces (cell r.cur 100) = _ from src]
  rcases kind with h | h <;> simp [construct, tag, h, substExpr, Primitive.Literal.expr]

private theorem readBinary (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    {sel src us dst left left' right right' air mult : Nat} {tag : F}
    (kind : tag = 4 ∨ tag = 5 ∨ tag = 6)
    (live : Active params events (exprBinary sel src us dst left left' right right' tag air mult) r)
    (ih : Below (readTerm d traces) traces events (cell r.cur src)) :
    readTerm d traces (cell r.cur dst) =
      substExpr (positionalLookup (Arrays.readLevels traces (cell r.cur us)))
        (readTerm d traces (cell r.cur src)) := by
  obtain ⟨_, srcEq, st, sx, sy, _⟩ := expr_at store live (start := src) (by simp [exprBinary, exprMember])
  obtain ⟨_, dstEq, dt, dx, dy, _⟩ := expr_at store live (start := dst) (by simp [exprBinary, exprMember])
  have st' := live.column (col := src+1) (rhs := k tag) (by simp [exprBinary, exprMember])
  have dt' := live.column (col := dst+1) (rhs := k tag) (by simp [exprBinary, exprMember])
  have sl := live.column (col := src+2) (rhs := c left) (by simp [exprBinary, exprMember])
  have sr := live.column (col := src+3) (rhs := c right) (by simp [exprBinary, exprMember])
  have dl := live.column (col := dst+2) (rhs := c left') (by simp [exprBinary, exprMember])
  have dr := live.column (col := dst+3) (rhs := c right') (by simp [exprBinary, exprMember])
  simp only [total] at st' dt' sl sr dl dr
  rcases kind with h | h | h
  all_goals
    simp [construct, st, sx, sy, st', sl, sr, h] at srcEq
    simp [construct, dt, dx, dy, dt', dl, dr, h] at dstEq
    have l := ih (src := cell r.cur left) (us := cell r.cur us) (dst := cell r.cur left')
      (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [srcEq]; simp +arith)
      (live.request (bus := 174) (message := [c left, c us, c left']) (by simp [exprBinary, exprMember]))
    have r := ih (src := cell r.cur right) (us := cell r.cur us) (dst := cell r.cur right')
      (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [srcEq]; simp +arith)
      (live.request (bus := 174) (message := [c right, c us, c right']) (by simp [exprBinary, exprMember]))
    simp only [readTerm] at *
    rw [dstEq, srcEq, l, r, substExpr]

/-- Every checked unit request on bus 174 gives K22 on the shared expression
reader, with the level and array payloads read from the same batch. -/
theorem npLInst_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (level : K.Levels.checkAir key = true) (get : Arrays.checkGet key = true)
    (concat : Levels.checkLConcat key = true)
    (subst : checkSubst key = true) (substArray : checkSubstArray key = true)
    (inventory : checkExpr key = true)
    {e us out : F} (sent : ((174, [e, us, out]), (1 : F)) ∈ events) :
    readTerm d traces out =
      substExpr (positionalLookup (Arrays.readLevels traces us)) (readTerm d traces e) := by
  induction rank : sizeOf (readTerm d traces e) using Nat.strong_induction_on generalizing e us out with
  | ind _ ih =>
    have below : Below (readTerm d traces) traces events e :=
      fun lt req => ih _ (rank ▸ lt) req rfl
    obtain ⟨m, among, row, live, message⟩ :=
      Judgment.Normal.provider_of_request store.batch inventory (by decide : 174 ≠ 2) sent
    simp only [exprMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change [cell row.cur _, cell row.cur _, cell row.cur _] = [e, us, out] at message
       simp only [List.cons.injEq, and_true] at message
       obtain ⟨rfl, rfl, rfl⟩ := message)
    · exact readSkip store live
    · exact readBvar store live
    · obtain ⟨_, src, st, sx, sy, _⟩ := expr_at store live (start := 100) (by decide)
      obtain ⟨_, dst, dt, dx, dy, _⟩ := expr_at store live (start := 109) (by decide)
      have kind := live.column (col := 101) (rhs := k 1) (by decide)
      have kind' := live.column (col := 110) (rhs := k 1) (by decide)
      have ty := live.column (col := 103) (rhs := c 118) (by decide)
      have ty' := live.column (col := 112) (rhs := c 127) (by decide)
      have idx := live.column (col := 111) (rhs := c 102) (by decide)
      simp [construct, st, sx, sy, kind, ty, total] at src
      simp [construct, dt, dx, dy, kind', ty', idx, total] at dst
      have child := below (src := cell row.cur 118) (us := cell row.cur 136) (dst := cell row.cur 127)
        (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [src]; simp +arith)
        (live.request (bus := 174) (message := [c 118, c 136, c 127]) (by decide))
      simp only [readTerm] at *
      rw [src, dst, substExpr]
      rw [child]
    · obtain ⟨_, src, st, sx, _, _⟩ := expr_at store live (start := 100) (by decide)
      obtain ⟨_, dst, dt, dx, _, _⟩ := expr_at store live (start := 109) (by decide)
      have kind := live.column (col := 101) (rhs := k 2) (by decide)
      have kind' := live.column (col := 110) (rhs := k 2) (by decide)
      have u := live.column (col := 102) (rhs := c 118) (by decide)
      have u' := live.column (col := 111) (rhs := c 125) (by decide)
      simp [construct, st, sx, kind, u, total] at src
      simp [construct, dt, dx, kind', u', total] at dst
      have child := npLSubst_of_request store.batch level store.arrays get subst
        (live.request (bus := 207) (message := [c 118, c 132, c 125]) (by decide))
      simp only [total] at child
      simp only [readTerm] at *
      rw [src, dst, substExpr]
      exact congrArg VLean.Expr.sort child
    · obtain ⟨_, src, st, sx, sy, _⟩ := expr_at store live (start := 100) (by decide)
      obtain ⟨_, dst, dt, dx, dy, _⟩ := expr_at store live (start := 121) (by decide)
      have kind := live.column (col := 101) (rhs := k 3) (by decide)
      have kind' := live.column (col := 122) (rhs := k 3) (by decide)
      have u := live.column (col := 103) (rhs := c 109) (by decide)
      have u' := live.column (col := 124) (rhs := c 115) (by decide)
      have name := live.column (col := 123) (rhs := c 102) (by decide)
      simp [construct, st, sx, sy, kind, u, total] at src
      simp [construct, dt, dx, dy, kind', u', name, total] at dst
      have child := npLSubstA_of_request store.batch level store.arrays get concat subst substArray
        (live.request (bus := 208) (message := [c 109, c 130, c 115]) (by decide))
      simp only [total] at child
      simp only [readTerm] at *
      rw [src, dst, substExpr]
      exact congrArg (VLean.Expr.const (d.slot (cell row.cur 102))) child
    · exact readLit store live
    · exact readBinary store (.inl rfl) live below
    · exact readBinary store (.inr (.inl rfl)) live below
    · exact readBinary store (.inr (.inr rfl)) live below
    · obtain ⟨_, src, st, sx, sy, sz⟩ := expr_at store live (start := 118) (by decide)
      obtain ⟨_, dst, dt, dx, dy, dz⟩ := expr_at store live (start := 127) (by decide)
      have kind := live.column (col := 119) (rhs := k 7) (by decide)
      have kind' := live.column (col := 128) (rhs := k 7) (by decide)
      have t := live.column (col := 120) (rhs := c 136) (by decide)
      have v := live.column (col := 121) (rhs := c 160) (by decide)
      have b := live.column (col := 122) (rhs := c 100) (by decide)
      have t' := live.column (col := 129) (rhs := c 145) (by decide)
      have v' := live.column (col := 130) (rhs := c 169) (by decide)
      have b' := live.column (col := 131) (rhs := c 109) (by decide)
      simp [construct, st, sx, sy, sz, kind, t, v, b, total] at src
      simp [construct, dt, dx, dy, dz, kind', t', v', b', total] at dst
      have rt := below (src := cell row.cur 136) (us := cell row.cur 154) (dst := cell row.cur 145)
        (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [src]; simp +arith)
        (live.request (bus := 174) (message := [c 136, c 154, c 145]) (by decide))
      have rv := below (src := cell row.cur 160) (us := cell row.cur 154) (dst := cell row.cur 169)
        (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [src]; simp +arith)
        (live.request (bus := 174) (message := [c 160, c 154, c 169]) (by decide))
      have rb := below (src := cell row.cur 100) (us := cell row.cur 154) (dst := cell row.cur 109)
        (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [src]; simp +arith)
        (live.request (bus := 174) (message := [c 100, c 154, c 109]) (by decide))
      simp only [readTerm] at *
      rw [src, dst, rt, rv, rb, substExpr]
    · obtain ⟨_, src, st, sx, sy, sz⟩ := expr_at store live (start := 100) (by decide)
      obtain ⟨_, dst, dt, dx, dy, dz⟩ := expr_at store live (start := 109) (by decide)
      have kind := live.column (col := 101) (rhs := k 8) (by decide)
      have kind' := live.column (col := 110) (rhs := k 8) (by decide)
      have t := live.column (col := 104) (rhs := c 118) (by decide)
      have t' := live.column (col := 113) (rhs := c 127) (by decide)
      have owner := live.column (col := 111) (rhs := c 102) (by decide)
      have idx := live.column (col := 112) (rhs := c 103) (by decide)
      simp [construct, st, sx, sy, sz, kind, t, total] at src
      simp [construct, dt, dx, dy, dz, kind', t', owner, idx, total] at dst
      have child := below (src := cell row.cur 118) (us := cell row.cur 136) (dst := cell row.cur 127)
        (by change sizeOf (readExpr _ traces _) < sizeOf (readExpr _ traces _); rw [src]; simp +arith)
        (live.request (bus := 174) (message := [c 118, c 136, c 127]) (by decide))
      simp only [readTerm] at *
      rw [src, dst, substExpr]
      rw [child]

end VLean.K.Nested.Substitution
