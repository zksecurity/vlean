import Proof.K.OpenExpr.Rows

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl J0 Expressions Stores
local notation "c" => Swirl.Expr.cur

private theorem kind_injective {k l : Kind} (h : ofNat k.val = ofNat l.val) : k = l := by
  apply Fin.ext
  have eq := congrArg Fin.val h
  change k.val % 2013265921 = l.val % 2013265921 at eq
  rwa [Nat.mod_eq_of_lt (by omega : k.val < 2013265921),
    Nat.mod_eq_of_lt (by omega : l.val < 2013265921)] at eq

private theorem store_descent {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    {k : Kind} {col : Nat}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : Expressions.checkInventory key = true)
    (found : ReadAt traces (.expr arity) trace j id fields)
    (kind : cell (frameAt trace #[] j).cur 9 = ofNat k.val)
    (child : col ∈ k.children.map ChildSite.idCol) :
    (cell (frameAt trace #[] j).cur (col + 7)).val < id.val := by
  have h := batch.checkedRow checked found
  have identify (l : Kind) (eq : cell (frameAt trace #[] j).cur 9 = ofNat l.val) : k = l :=
    kind_injective (kind.symm.trans eq)
  fin_cases arity
  · rw [identify 0 h.kind0] at child
    exact False.elim (List.not_mem_nil child)
  · rcases h.kind1 with sort | nat | string
    · rw [identify 2 sort] at child
      exact False.elim (List.not_mem_nil child)
    · rw [identify 9 nat] at child
      exact False.elim (List.not_mem_nil child)
    · rw [identify 10 string] at child
      exact False.elim (List.not_mem_nil child)
  · rcases h.kind2 with fvar | const | binary
    · rw [identify 1 fvar] at child
      change col ∈ [4] at child
      have := List.mem_singleton.mp child
      subst col
      exact (batch.childAt checked found h (gate := c 25) (col := 11)
        (start := 30) (lo := 28) (hi := 29) (by decide)
        (requirements_subset (by decide)) (h.gate1.1 fvar)).1
    · rw [identify 3 const] at child
      exact False.elim (List.not_mem_nil child)
    · have choices : col ∈ [3, 4] := by
        rcases binary with app | lam | pi
        · rw [identify 4 app] at child
          exact child
        · rw [identify 5 lam] at child
          exact child
        · rw [identify 6 pi] at child
          exact child
      have on := (h.binaryGates binary).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
      rcases choices with rfl | rfl
      · exact (batch.childAt checked found h (gate := binaryGate) (col := 10)
          (start := 124) (lo := 120) (hi := 121) (by decide)
          (requirements_subset (by decide)) on).1
      · exact (batch.childAt checked found h (gate := binaryGate) (col := 11)
          (start := 132) (lo := 122) (hi := 123) (by decide)
          (requirements_subset (by decide)) on).1
  · rcases h.kind3 with letE | proj
    · rw [identify 7 letE] at child
      change col ∈ [3, 4, 5] at child
      simp only [List.mem_cons, List.not_mem_nil, or_false] at child
      have on := h.gate7.1 letE
      rcases child with rfl | rfl | rfl
      · exact (batch.childAt checked found h (gate := c 25) (col := 10)
          (start := 30) (lo := 26) (hi := 27) (by decide)
          (requirements_subset (by decide)) on).1
      · exact (batch.childAt checked found h (gate := c 25) (col := 11)
          (start := 38) (lo := 28) (hi := 29) (by decide)
          (requirements_subset (by decide)) on).1
      · exact (batch.childAt checked found h (gate := c 25) (col := 12)
          (start := 48) (lo := 46) (hi := 47) (by decide)
          (requirements_subset (by decide)) on).1
    · rw [identify 8 proj] at child
      change col ∈ [5] at child
      have := List.mem_singleton.mp child
      subst col
      exact (batch.childAt checked found h (gate := c 84) (col := 12)
        (start := 112) (lo := 110) (hi := 111) (by decide)
        (requirements_subset (by decide)) (h.gate8.1 proj)).1

/-- The non-strict bound check and strict Expr-index descent are separate.
The latter follows by routing the exact Expr record back to its store. -/
theorem RowFacts.child_descent {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {r : Frame} {s : ChildSite}
    (facts : RowFacts events k r) (mem : s ∈ k.children)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : Expressions.checkInventory key = true) :
    (s.id r).val < (cell r.cur 1).val := by
  obtain ⟨arity, trace, j, found⟩ := batch.lookupExpr facts.expr
  let a := (frameAt trace #[] j).cur
  have record := Expressions.fields_eq found
  change [cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5,
      cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 9] =
    [cell a 9, cell a 10, cell a 11, cell a 12,
      cell a 13, cell a 14, cell a 15, cell a 16] at record
  simp only [List.cons.injEq, and_true] at record
  obtain ⟨kind, x, y, z, _, _, _, _⟩ := record
  have pos := List.mem_map_of_mem (f := ChildSite.idCol) mem
  have desc := store_descent batch checked found (kind.symm.trans facts.kind) pos
  have cols : ∀ t ∈ k.children, t.idCol ∈ [3, 4, 5] := by
    intro t ht
    have check : k.children.all (fun child => [3, 4, 5].contains child.idCol) = true := by
      fin_cases k <;> decide
    exact List.contains_iff_mem.mp (List.all_eq_true.mp check t ht)
  have col := cols s mem
  change (cell r.cur s.idCol).val < _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at col
  rcases col with eq | eq | eq
  · rw [eq] at desc ⊢
    exact x.symm ▸ (show (cell a 10).val < _ from desc)
  · rw [eq] at desc ⊢
    exact y.symm ▸ (show (cell a 11).val < _ from desc)
  · rw [eq] at desc ⊢
    exact z.symm ▸ (show (cell a 12).val < _ from desc)

theorem bound_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id bound : F} {digest : Digest}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (sent : UnitRequest events id bound digest) :
    bound.val < 2 ^ 28 := by
  obtain ⟨_, _, _, _, _, _, provider⟩ := provider_of_request batch checked sent
  exact provider.boundEq ▸ (provider.facts checked batch.bounds).bound

theorem RowFacts.child_obligation {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {k : Kind} {r : Frame} {s : ChildSite}
    (facts : RowFacts events k r) (mem : s ∈ k.children)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true) :
    UnitRequest events (s.id r) (s.bound r) (s.digest r) ∧
    (s.id r).val < (cell r.cur 1).val ∧ (s.bound r).val ≤ (cell r.cur 10).val := by
  obtain ⟨sent, diff⟩ := facts.children s mem
  exact ⟨sent, facts.child_descent mem batch exprChecked,
    Expressions.le28 (bound_of_request batch checked sent) diff rfl⟩

end VLean.K.OpenExpr
