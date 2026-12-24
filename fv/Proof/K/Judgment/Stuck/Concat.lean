import Proof.K.Judgment.Stuck.Inventory
import Proof.K.Judgment.Normal.Premises

/-! The two Concat providers of AIR 226 supply the argument splits used
by the quotient and recursor Stuck rows. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Expressions
open Application (Store)
open LevelNorm (Member on eq need)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def concatNil : Member where
  air := 226
  selector := 0
  mult := 100
  bus := 60
  message := [c 5, c 12, c 5]
  zeros := [on 0 (c 13)]
  reads := [record 0 5 12 7]
  splits := []

private def concatSnoc : Member where
  air := 226
  selector := 1
  mult := 101
  bus := 60
  message := [c 5, c 12, c 19]
  zeros := [eq 1 13 (k 1), eq 1 14 (c 26), eq 1 15 (c 40),
    eq 1 20 (k 1), eq 1 21 (c 33), eq 1 22 (c 40)]
  reads := [record 1 5 12 7, record 1 5 19 7, need 1 60 [c 5, c 26, c 33]]
  splits := []

def checkConcat (key : OracleCircuit) : Bool := Normal.checkBus key 60 [concatNil, concatSnoc]

#guard Generated.candidateCircuit.any checkConcat

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

theorem array_nil (h : Active params events m r) (store : Store key params pvs heights traces events d)
    {start : Nat} (mem : record m.selector 5 start 7 ∈ m.reads)
    (tag : cell r.cur (start+1) = 0) : Arrays.readArray d traces (cell r.cur start) = [] := by
  have sent := h.record mem
  rw [show L.cols r.cur start 7 = [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
    cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)] from rfl, tag] at sent
  rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees sent).2.2.2 with
    ⟨_, nil⟩ | ⟨bad, _⟩
  · exact nil
  · exact ((by decide : (0 : F) ≠ 1) bad).elim

theorem array_snoc (h : Active params events m r) (store : Store key params pvs heights traces events d)
    {start prior entry : Nat} (mem : record m.selector 5 start 7 ∈ m.reads)
    (tag : cell r.cur (start+1) = 1) (prev : cell r.cur (start+2) = cell r.cur prior)
    (last : cell r.cur (start+3) = cell r.cur entry) :
    Arrays.readArray d traces (cell r.cur start) =
      Arrays.readArray d traces (cell r.cur prior) ++ [readExpr d traces (cell r.cur entry)] := by
  have sent := h.record mem
  rw [show L.cols r.cur start 7 = [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
    cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)] from rfl, tag, prev, last] at sent
  rcases (Arrays.expression_array store.batch store.expressions store.arrays store.agrees sent).2.2.2 with
    ⟨bad, _⟩ | ⟨_, _, snoc⟩
  · exact ((by decide : (1 : F) ≠ 0) bad).elim
  · exact snoc

def ReadsConcat (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {xs ys out : F}, ((60, [xs, ys, out]), (1 : F)) ∈ events →
    Arrays.readArray d traces out = Arrays.readArray d traces xs ++ Arrays.readArray d traces ys

theorem readsConcat (store : Store key params pvs heights traces events d)
    (checked : checkConcat key = true) : ReadsConcat d traces events := by
  intro xs ys out sent
  induction n : (Arrays.readArray d traces ys).length using Nat.strong_induction_on generalizing xs ys out with
  | ind length ih =>
    obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [concatNil, concatSnoc, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 12) (by decide) (h.poly (e := c 13) (by decide))
      rw [nil, List.append_nil]
    · have ysSnoc := array_snoc h store (start := 12) (prior := 26) (entry := 40) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 26) (by decide))
        (h.column (rhs := c 40) (by decide))
      have outSnoc := array_snoc h store (start := 19) (prior := 33) (entry := 40) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 33) (by decide))
        (h.column (rhs := c 40) (by decide))
      have smaller : (Arrays.readArray d traces (cell r.cur 26)).length < length := by
        rw [← n, ysSnoc, List.length_append]
        simp
      have prior := ih _ smaller (h.request (message := [c 5, c 26, c 33]) (by decide)) rfl
      simp only [total] at prior
      rw [ysSnoc, outSnoc, prior, List.append_assoc]

end VLean.K.Judgment.Stuck
