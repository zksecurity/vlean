import Proof.K.Literals.Rows

set_option autoImplicit false
set_option maxRecDepth 30000
namespace VLean.K.Literals
open Swirl J0 Expressions Stores
open private store_of_commit from Proof.K.ClosedExpr.Literal
local notation "c" => Swirl.Expr.cur

private def countChecks : List Requirement :=
  [.split (c 54) (c 10) 55 56, .split (c 79) (c 10) 80 81]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem count_bound (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (found : ReadAt traces (.expr 1) trace j id fields)
    (tag : cell (frameAt trace #[] j).cur 9 = 9 ∨ cell (frameAt trace #[] j).cur 9 = 10) :
    (cell (frameAt trace #[] j).cur 10).val < 2 ^ 28 := by
  have inv := (Bool.and_eq_true_iff.mp checked).2
  have inv' : (key.circuit.airs[(Store.expr 1).air]?).any
      (fun a => countChecks.all (Requirement.matches a)) = true := by
    change (key.circuit.airs[47]?).any _ = true
    simpa [countChecks, Requirement.matches] using inv
  have row := batch.checkedStore (by decide : countChecks.all Requirement.current = true) inv' found
  have shape := batch.checkedRow exprChecked found
  rcases tag with nat | str
  · exact row.splitAt (gate := c 54) (value := c 10) (lo := 55) (hi := 56)
      (by simp [countChecks]) (shape.gate9.1 nat)
  · exact row.splitAt (gate := c 79) (value := c 10) (lo := 80) (hi := 81)
      (by simp [countChecks]) (shape.gate10.1 str)

theorem Active.store {s : Site} {a : Air} {r : Frame} {out : List Event}
    (h : Active key params events s a r out) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true) :
    ∃ trace j, ReadAt traces (.expr 1) trace j (cell r.cur 1) (L.cols r.cur 2 8) := by
  obtain ⟨arity, trace, j, found⟩ := batch.lookupExpr (h.expr checked)
  have tag := congrArg List.head? (fields_eq found)
  change some (cell r.cur 2) = some (cell (frameAt trace #[] j).cur 9) at tag
  have kind : cell (frameAt trace #[] j).cur 9 = 9 ∨ cell (frameAt trace #[] j).cur 9 = 10 := by
    rw [← Option.some.inj tag]
    exact (h.kind checked).imp And.left And.left
  have shape := batch.checkedRow exprChecked found
  fin_cases arity
  · have eq := shape.kind0
    rw [eq] at kind
    exact (by decide : ¬ ((0 : F) = 9 ∨ (0 : F) = 10)).elim kind
  · exact ⟨trace, j, found⟩
  · have eq := shape.kind2
    rcases kind with tag | tag <;> rw [tag] at eq
    · exact (by decide : ¬ ((9 : F) = 1 ∨ (9 : F) = 3 ∨ (9 : F) = 4 ∨
        (9 : F) = 5 ∨ (9 : F) = 6)).elim eq
    · exact (by decide : ¬ ((10 : F) = 1 ∨ (10 : F) = 3 ∨ (10 : F) = 4 ∨
        (10 : F) = 5 ∨ (10 : F) = 6)).elim eq
  · have eq := shape.kind3
    rcases kind with tag | tag <;> rw [tag] at eq
    · exact (by decide : ¬ ((9 : F) = 7 ∨ (9 : F) = 8)).elim eq
    · exact (by decide : ¬ ((10 : F) = 7 ∨ (10 : F) = 8)).elim eq

theorem store_kind_count {trace : Trace} {j : Nat} {id : F} {r : Frame}
    (found : ReadAt traces (.expr 1) trace j id (L.cols r.cur 2 8)) :
    cell r.cur 2 = cell (frameAt trace #[] j).cur 9 ∧
    cell r.cur 3 = cell (frameAt trace #[] j).cur 10 := by
  have eq := fields_eq found
  change cell r.cur 2 :: cell r.cur 3 :: _ = _ at eq
  exact ⟨(List.cons.inj eq).1, (List.cons.inj (List.cons.inj eq).2).1⟩

theorem Active.countBound {s : Site} {a : Air} {r : Frame} {out : List Event}
    (h : Active key params events s a r out) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true) :
    (cell r.cur 3).val < 2 ^ 28 := by
  obtain ⟨trace, j, found⟩ := h.store batch checked exprChecked
  obtain ⟨tag, count⟩ := store_kind_count found
  rw [count]
  apply count_bound batch checked exprChecked found
  rw [← tag]
  exact (h.kind checked).imp And.left And.left

theorem Active.commit_eq {a : Air} {r : Frame} {out : List Event} {trace : Trace} {j : Nat}
    (h : Active key params events .header a r out) (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (commitChecked : ClosedExpr.checkCommitInventory key = true)
    (found : ReadAt traces (.expr 1) trace j (cell r.cur 1) (L.cols r.cur 2 8)) :
    L.cols r.cur 217 8 = L.cols (frameAt trace #[] j).cur 102 8 := by
  obtain ⟨_, _, _, read, eq, _⟩ := store_of_commit batch commitChecked exprChecked (h.commit checked)
  obtain ⟨_, rfl, rfl, _⟩ := found.unique batch.stores batch.evaluation batch.bounds rfl read
  exact eq

theorem Active.sameFields {s t : Site} {a b : Air} {r q : Frame} {out results : List Event}
    (h : Active key params events s a r out) (other : Active key params events t b q results)
    (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (id : cell r.cur 1 = cell q.cur 1) :
    cell r.cur 2 = cell q.cur 2 ∧ cell r.cur 3 = cell q.cur 3 := by
  obtain ⟨rt, rj, readR⟩ := h.store batch checked exprChecked
  obtain ⟨qt, qj, readQ⟩ := other.store batch checked exprChecked
  rw [← id] at readQ
  obtain ⟨_, rfl, rfl, _⟩ := readR.unique batch.stores batch.evaluation batch.bounds rfl readQ
  exact ⟨(store_kind_count readR).1.trans (store_kind_count readQ).1.symm,
    (store_kind_count readR).2.trans (store_kind_count readQ).2.symm⟩

end VLean.K.Literals
