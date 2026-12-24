import Proof.K.Judgment.Iota.Premises

/-! The two PiTail providers of AIR 218, from `Rule::binder_tail`. The
relation is read from the provider rows by induction on the number of
binders. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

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

#guard Generated.candidateCircuit.any checkPiTail

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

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
