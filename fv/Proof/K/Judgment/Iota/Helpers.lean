import Proof.K.Judgment.Iota.Premises

/-! The Apps providers of AIR 226 and the PiTail providers of AIR 218.
Both relations are read from their own provider rows, by induction on
the array of arguments and on the number of binders. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- `apps-nil`. Fields head 5, args 14. The array is empty. -/
private def appsNil : LevelNorm.Member where
  air := 226
  selector := 2
  mult := 102
  bus := 61
  message := [c 5, c 14, c 5]
  zeros := [on 2 (c 15)]
  reads := [record 2 5 14 7]
  splits := []

/-- `apps-snoc`. Fields head 5, function 14, out 23, prior 32, last 39,
args 48. The array ends in `last`, and `out` applies the result for the
prior array to it. -/
private def appsSnoc : LevelNorm.Member where
  air := 226
  selector := 3
  mult := 103
  bus := 61
  message := [c 5, c 48, c 23]
  zeros := [eq 3 49 (k 1), eq 3 50 (c 32), eq 3 51 (c 39),
    eq 3 24 (k 4), eq 3 25 (c 14), eq 3 26 (c 39)]
  reads := [record 3 3 23 9, record 3 5 48 7, need 3 61 [c 5, c 32, c 14]]
  splits := []

def checkApps (key : OracleCircuit) : Bool := Normal.checkBus key 61 [appsNil, appsSnoc]

/-- `pi-tail-nil`. Field type 16. -/
private def piTailNil : LevelNorm.Member where
  air := 218
  selector := 12
  mult := 115
  bus := 105
  message := [c 16, k 0, c 16]
  zeros := []
  reads := []
  splits := []

/-- `pi-tail-step`. Fields body 16, depth 25, type 28, tail 37. The type
is a pi with this body, and the depth has a predecessor. -/
private def piTailStep : LevelNorm.Member where
  air := 218
  selector := 13
  mult := 116
  bus := 105
  message := [c 28, c 25, c 37]
  zeros := [eq 13 29 (k 6), eq 13 31 (c 16)]
  reads := [record 13 3 28 9, need 13 105 [c 16, k (-1) +ₑ c 25, c 37]]
  splits := [⟨c 13, k (-1) +ₑ c 25, 46, 47⟩]

def checkPiTail (key : OracleCircuit) : Bool := Normal.checkBus key 105 [piTailNil, piTailStep]

#guard Generated.candidateCircuit.any checkApps
#guard Generated.candidateCircuit.any checkPiTail

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem readsApps (store : Store key params pvs heights traces events d)
    (checked : checkApps key = true) : ReadsApps d traces events := by
  intro head args out sent
  induction n : (Arrays.readArray d traces args).length using Nat.strong_induction_on
    generalizing head args out with
  | ind length ih =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [appsNil, appsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have nil := Stuck.array_nil h store (start := 14) (by decide)
        (h.poly (e := c 15) (by decide))
      rw [nil]
      rfl
    · have argsSnoc := Stuck.array_snoc h store (start := 48) (prior := 32) (entry := 39)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 32) (by decide))
        (h.column (rhs := c 39) (by decide))
      have smaller : (Arrays.readArray d traces (cell r.cur 32)).length < length := by
        rw [← n, argsSnoc, List.length_append]
        simp
      have prior := ih _ smaller (h.request (message := [c 5, c 32, c 14]) (by decide)) rfl
      simp only [total] at prior
      have outApp : readExpr d traces (cell r.cur 23) =
          .app (readExpr d traces (cell r.cur 25)) (readExpr d traces (cell r.cur 26)) :=
        store.app (h.expr (start := 23) (by decide)).fields (h.column (rhs := k 4) (by decide))
      have fn : cell r.cur 25 = cell r.cur 14 := h.column (rhs := c 14) (by decide)
      have arg : cell r.cur 26 = cell r.cur 39 := h.column (rhs := c 39) (by decide)
      rw [outApp, fn, arg, argsSnoc, List.foldl_append, prior]
      rfl

/-- A value with a range-checked predecessor is its successor. -/
private theorem predecessor {x : F} (bound : ((-1 : F) + x).val < 2 ^ 28) :
    ((-1 : F) + x).val + 1 = x.val := by
  have back : (1 : F) + ((-1 : F) + x) = x := by grind
  have val := valAddOne bound
  rw [back] at val
  exact val.symm

theorem readsPiTail (store : Store key params pvs heights traces events d)
    (checked : checkPiTail key = true) : ReadsPiTail d traces events := by
  intro ty depth tail sent
  induction n : depth.val using Nat.strong_induction_on generalizing ty depth tail with
  | ind count ih =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [piTailNil, piTailStep, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · subst n
      exact .pi_tail_nil _
    · subst n
      have bound : ((-1 : F) + cell r.cur 25).val < 2 ^ 28 :=
        h.bound (s := ⟨c 13, k (-1) +ₑ c 25, 46, 47⟩) (by decide) h.live
      have step := predecessor bound
      have prior := ih ((-1 : F) + cell r.cur 25).val (by omega)
        (h.request (message := [c 16, k (-1) +ₑ c 25, c 37]) (by decide)) rfl
      have tyPi : readExpr d traces (cell r.cur 28) =
          .pi (readExpr d traces (cell r.cur 30)) (readExpr d traces (cell r.cur 31)) :=
        store.pi (h.expr (start := 28) (by decide)).fields (h.column (rhs := k 6) (by decide))
      have body : cell r.cur 31 = cell r.cur 16 := h.column (rhs := c 16) (by decide)
      rw [tyPi, body, ← step]
      exact .pi_tail_step _ _ _ _ prior

end VLean.K.Judgment.Iota
