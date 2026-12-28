import Proof.K.Nested.Substitution.ComparisonArrays
import ConLeche.Kernel.Inductives.IotaRead

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions CoreSoundness
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member eq need)
open Apps (exprRecord expr_at)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def lvlEqMember (sel : Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction := []) : Member :=
  { air := 241, selector := sel, mult := 286 + sel, bus := 219, message := [c 118, c 127],
    zeros, splits := [], reads := [exprRecord sel 118, exprRecord sel 127] ++ requests }

private def tags (sel : Nat) (tag : F) : List Swirl.Expr :=
  [eq sel 119 (k tag), eq sel 128 (k tag)]

def lvlEqId := lvlEqMember 77 [eq 77 118 (c 127)]
def lvlEqSort := lvlEqMember 78 (tags 78 2) [need 78 214 [c 120, c 129, k 2]]
def lvlEqConst := lvlEqMember 79 (tags 79 3 ++ [eq 79 129 (c 120)])
  [need 79 215 [c 121, c 130, k 0, k 2]]
def lvlEqBinary (sel : Nat) (tag : F) := lvlEqMember sel (tags sel tag)
  [need sel 219 [c 120, c 129], need sel 219 [c 121, c 130]]
def lvlEqLet := lvlEqMember 83 (tags 83 7)
  [need 83 219 [c 120, c 129], need 83 219 [c 121, c 130], need 83 219 [c 122, c 131]]
def lvlEqProj := lvlEqMember 84 (tags 84 8 ++ [eq 84 129 (c 120), eq 84 130 (c 121)])
  [need 84 219 [c 122, c 131]]

def lvlEqMembers : List Member :=
  [lvlEqId, lvlEqSort, lvlEqConst, lvlEqBinary 80 4, lvlEqBinary 81 5, lvlEqBinary 82 6,
    lvlEqLet, lvlEqProj]

def checkLvlEq (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 219 lvlEqMembers

private theorem namedLevel_eq (constant : Nat → ConLeche.Name) (u : Level) :
    level (positionalNames constant) u = namedLevel u := by
  induction u <;> simp_all [namedLevel, level, positionalNames]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npLvlEq_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (levelStore : K.Levels.checkAir key = true) (get : Arrays.checkGet key = true)
    (neq : Levels.checkClNeq key = true) (top : checkLeqTop key = true)
    (equiv : checkEquiv key = true) (equivList : checkEquivList key = true)
    (inventory : checkLvlEq key = true)
    (simpReads : ReadsClSimp traces events) (leqReads : ReadsClLeq traces events)
    (constant : Nat → ConLeche.Name) (index : Nat → Nat)
    {a b : F} (sent : ((219, [a, b]), (1 : F)) ∈ events) :
    (term (positionalNames constant) index (readTerm d traces a)).lvlEq
      (term (positionalNames constant) index (readTerm d traces b)) = true := by
  induction rank : sizeOf (readTerm d traces a) using Nat.strong_induction_on generalizing a b with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      Judgment.Normal.provider_of_request store.batch inventory (by decide : 219 ≠ 2) sent
    simp only [lvlEqMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (change [cell row.cur 118, cell row.cur 127] = [a, b] at message
       simp only [List.cons.injEq, and_true] at message
       obtain ⟨rfl, rfl⟩ := message)
    · have h := live.column (col := 118) (rhs := c 127) (by decide)
      change cell row.cur 118 = cell row.cur 127 at h
      rw [h]
      cases term (positionalNames constant) index (readTerm d traces (cell row.cur 127)) <;>
        simp [ConLeche.Expr.lvlEq]
    all_goals
      obtain ⟨_, src, st, sx, sy, sz⟩ := expr_at store live (start := 118) (by decide)
      obtain ⟨_, dst, dt, dx, dy, dz⟩ := expr_at store live (start := 127) (by decide)
      simp only [readTerm]
    · have lt := live.column (col := 119) (rhs := k 2) (by decide)
      have rt := live.column (col := 128) (rhs := k 2) (by decide)
      simp [construct, st, sx, lt, total] at src
      simp [construct, dt, dx, rt, total] at dst
      have head := code_eq_two (clEq_of_request store.batch levelStore neq top equiv simpReads leqReads
        (live.request (bus := 214) (message := [c 120, c 129, k 2]) (by decide)))
      simp only [total] at head
      rw [src, dst]
      change (ConLeche.Expr.sort (level (positionalNames constant)
          (K.Levels.read traces (cell row.cur 120)))).lvlEq
        (ConLeche.Expr.sort (level (positionalNames constant)
          (K.Levels.read traces (cell row.cur 129)))) = true
      simp [ConLeche.Expr.lvlEq, namedLevel_eq, head]
    · have lt := live.column (col := 119) (rhs := k 3) (by decide)
      have rt := live.column (col := 128) (rhs := k 3) (by decide)
      have name := live.column (col := 129) (rhs := c 120) (by decide)
      simp [construct, st, sx, sy, lt, total] at src
      simp [construct, dt, dx, dy, rt, name, total] at dst
      have head := code_eq_two (clEqL_of_request store.batch levelStore store.arrays get
        neq top equiv equivList simpReads leqReads
          (live.request (bus := 215) (message := [c 121, c 130, k 0, k 2]) (by decide)))
      simp only [total, tailLevels, Fin.val_zero, List.drop_zero] at head
      rw [src, dst]
      change (ConLeche.Expr.const _ ((Arrays.readLevels traces (cell row.cur 121)).map
          (level (positionalNames constant)))).lvlEq
        (ConLeche.Expr.const _ ((Arrays.readLevels traces (cell row.cur 130)).map
          (level (positionalNames constant)))) = true
      rw [show level (positionalNames constant) = namedLevel from funext (namedLevel_eq constant)]
      simp [ConLeche.Expr.lvlEq, head]
    next =>
      have lt := live.column (col := 119) (rhs := k 4) (by decide)
      have rt := live.column (col := 128) (rhs := k 4) (by decide)
      simp [construct, st, sx, sy, lt, total] at src
      simp [construct, dt, dx, dy, rt, total] at dst
      have f := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 120, c 129]) (by decide)) rfl
      have a := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 121, c 130]) (by decide)) rfl
      simp only [readTerm, total] at f a
      rw [src, dst]
      simp [term, ConLeche.Expr.lvlEq, f, a]
    next =>
      have lt := live.column (col := 119) (rhs := k 5) (by decide)
      have rt := live.column (col := 128) (rhs := k 5) (by decide)
      simp [construct, st, sx, sy, lt, total] at src
      simp [construct, dt, dx, dy, rt, total] at dst
      have t := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 120, c 129]) (by decide)) rfl
      have b := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 121, c 130]) (by decide)) rfl
      simp only [readTerm, total] at t b
      rw [src, dst]
      simp [term, ConLeche.Expr.lvlEq, t, b]
    next =>
      have lt := live.column (col := 119) (rhs := k 6) (by decide)
      have rt := live.column (col := 128) (rhs := k 6) (by decide)
      simp [construct, st, sx, sy, lt, total] at src
      simp [construct, dt, dx, dy, rt, total] at dst
      have t := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 120, c 129]) (by decide)) rfl
      have b := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 121, c 130]) (by decide)) rfl
      simp only [readTerm, total] at t b
      rw [src, dst]
      simp [term, ConLeche.Expr.lvlEq, t, b]
    · have lt := live.column (col := 119) (rhs := k 7) (by decide)
      have rt := live.column (col := 128) (rhs := k 7) (by decide)
      simp [construct, st, sx, sy, sz, lt, total] at src
      simp [construct, dt, dx, dy, dz, rt, total] at dst
      have t := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 120, c 129]) (by decide)) rfl
      have v := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 121, c 130]) (by decide)) rfl
      have b := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 122, c 131]) (by decide)) rfl
      simp only [readTerm, total] at t v b
      rw [src, dst]
      simp [term, ConLeche.Expr.lvlEq, t, v, b]
    · have lt := live.column (col := 119) (rhs := k 8) (by decide)
      have rt := live.column (col := 128) (rhs := k 8) (by decide)
      have name := live.column (col := 129) (rhs := c 120) (by decide)
      have idx := live.column (col := 130) (rhs := c 121) (by decide)
      simp [construct, st, sx, sy, sz, lt, total] at src
      simp [construct, dt, dx, dy, dz, rt, name, idx, total] at dst
      have e := ih _ (by rw [← rank]; simp only [readTerm, total, src]; simp +arith)
        (live.request (bus := 219) (message := [c 122, c 131]) (by decide)) rfl
      simp only [readTerm, total] at e
      rw [src, dst]
      simp [term, ConLeche.Expr.lvlEq, e]

end VLean.K.Nested.Substitution
