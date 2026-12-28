import Proof.K.Abstraction
import Proof.K.Family.Fields.Contains

/-! Occurrences of an expression identifier, and what abstraction does to them.

Two identifiers of the expression store may hold the same free variable, so an
occurrence in the decoded term does not say which identifier occurs. `Mentions`
follows the stored child identifiers instead. An abstraction row replaces an
identifier only if it is an entry of the abstracted array (`Get`, bus 8), and
every other free variable stays in the result under its own identifier. No
injectivity of `readExpr` is used. See docs/rules.md §3.5 and §4.1. -/

set_option autoImplicit false
namespace VLean.K.Family.Visibility
open Swirl Core Expressions
open Judgment.Application (Store)
open Abstraction (Active Layout)
open Fields (entries)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The child identifiers of an expression record. The type that a free
variable carries is not a child. -/
def children (tag x y z : F) : List F :=
  if tag = 4 ∨ tag = 5 ∨ tag = 6 then [x, y]
  else if tag = 7 then [x, y, z]
  else if tag = 8 then [z]
  else []

/-- The first identifier is the second one, or it is reachable from it through
the child identifiers of stored records. -/
inductive Mentions (events : List Event) (y : F) : F → Prop
  | here : Mentions events y y
  | step {e tag a b z l f p ax x : F}
      (record : ((3, [e, tag, a, b, z, l, f, p, ax]), (1 : F)) ∈ events)
      (child : x ∈ children tag a b z) (deeper : Mentions events y x) : Mentions events y e

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- An identifier has one record. -/
theorem record_unique (batch : Batch key params pvs heights traces events) {id : F}
    {fields fields' : List F} (left : ((3, id :: fields), (1 : F)) ∈ events)
    (right : ((3, id :: fields'), (1 : F)) ∈ events) : fields = fields' := by
  obtain ⟨arity, _, _, found⟩ := batch.lookupExpr left
  obtain ⟨arity', _, _, found'⟩ := batch.lookupExpr right
  exact (found.unique batch.stores batch.evaluation batch.bounds
    (show (Stores.Store.expr arity).bus = (Stores.Store.expr arity').bus from rfl) found').2.2.2

/-- The children of an identifier are those of any of its records. -/
theorem Mentions.child (store : Store key params pvs heights traces events d)
    {y e tag a b z l f p ax : F} (h : Mentions events y e)
    (record : ((3, [e, tag, a, b, z, l, f, p, ax]), (1 : F)) ∈ events) :
    y = e ∨ ∃ x ∈ children tag a b z, Mentions events y x := by
  cases h with
  | here => exact .inl rfl
  | step other child deeper =>
    have same := record_unique store.batch other record
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := same
    exact .inr ⟨_, child, deeper⟩

/-- A mentioned identifier contributes its free variables. -/
theorem Mentions.fvb_le (store : Store key params pvs heights traces events d) {y e : F}
    (h : Mentions events y e) : (readExpr d traces y).fvb ≤ (readExpr d traces e).fvb := by
  induction h with
  | here => exact le_rfl
  | @step e tag a b z _ _ _ _ x record child _ ih =>
    refine ih.trans ?_
    obtain ⟨row, eq, ht, hx, hy, hz⟩ :=
      store.batch.unit_constructor store.expressions store.agrees record
    rw [eq]
    simp only [children] at child
    split at child
    · rename_i tags
      rcases tags with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at child <;>
        rcases child with rfl | rfl <;> simp [construct, ht, hx, hy, VLean.Expr.fvb]
    · split at child
      · rename_i tags
        subst tags
        simp only [List.mem_cons, List.not_mem_nil, or_false] at child
        rcases child with rfl | rfl | rfl <;> simp [construct, ht, hx, hy, hz, VLean.Expr.fvb]
      · split at child
        · rename_i tags
          subst tags
          obtain rfl := List.mem_singleton.mp child
          simp [construct, ht, hz, VLean.Expr.fvb]
        · cases child

/-- The record at column `start` of an abstraction row, in the form of `Mentions`. -/
private theorem node {l : Layout} (h : Active l params events r) {start : Nat}
    (mem : Abstraction.record 3 l.gate start 9 ∈ l.sends) :
    ((3, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
      cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6), cell r.cur (start+7),
      cell r.cur (start+8)]), (1 : F)) ∈ events :=
  h.recordAt (bus := 3) (start := start) (width := 9) mem h.live

private theorem mem_of_indexed {xs : List F} {i : Nat} {x : F} (h : Arrays.Indexed xs i x) :
    x ∈ xs := by
  induction h with
  | last p x i _ => simp
  | prev p x tail i _ _ ih => simp [ih]

/-- A checked abstraction keeps every free variable whose identifier is not in
the abstracted array, even if the array has another identifier for the same
free variable. -/
theorem Mentions.abs (store : Store key params pvs heights traces events d)
    (inv : Abstraction.checkInventory key = true) {y e : F} (h : Mentions events y e)
    {depth : Nat} {A : VLean.Expr} (var : readExpr d traces y = .fvar depth A)
    {args first shift out : F} (absent : y ∉ entries traces args)
    (sent : ((11, [e, args, first, shift, out]), (1 : F)) ∈ events) : Mentions events y out := by
  have absCheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1).2
  have getCheck := (Bool.and_eq_true_iff.mp inv).2
  have isVar {tag a b z l f p ax : F}
      (record : ((3, [y, tag, a, b, z, l, f, p, ax]), (1 : F)) ∈ events) : tag = 1 := by
    obtain ⟨row, eq, ht, _⟩ := store.read_ctor record
    rw [eq] at var
    unfold construct at var
    simp only [ht] at var
    split at var <;> simp [Primitive.Literal.expr] at var
    exact Fin.ext (by assumption)
  induction h generalizing args first shift out with
  | here =>
    obtain ⟨l, mem, r, h, fields⟩ := Abstraction.receive store.batch (by decide) absCheck sent
    simp only [Abstraction.layouts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Abstraction.skip, Abstraction.hit, Abstraction.keep, Abstraction.app,
        Abstraction.binder, Abstraction.projection, Abstraction.letE, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at fields <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fields
    · exact .here
    · exact absurd (mem_of_indexed (Arrays.indexed (b := .expr) store.batch store.arrays getCheck
        (h.requestAt (bus := 8) (msg := [c 40, c 34, c 13]) (by decide) h.live))) absent
    · exact .here
    · exact absurd ((show cell r.cur 23 = 4 from h.column (gate := 0) (rhs := k 4) (by decide)
        h.live).symm.trans (isVar (node h (start := 22) (by decide)))) (by decide)
    · exact absurd ((show cell r.cur 41 = 5 from h.column (gate := 0) (rhs := k 5) (by decide)
        h.live).symm.trans (isVar (node h (start := 40) (by decide)))) (by decide)
    · exact absurd ((show cell r.cur 41 = 6 from h.column (gate := 0) (rhs := k 6) (by decide)
        h.live).symm.trans (isVar (node h (start := 40) (by decide)))) (by decide)
    · exact absurd ((show cell r.cur 31 = 8 from h.column (gate := 1) (rhs := k 8) (by decide)
        h.live).symm.trans (isVar (node h (start := 30) (by decide)))) (by decide)
    · exact absurd ((show cell r.cur 43 = 7 from h.column (gate := 1) (rhs := k 7) (by decide)
        h.live).symm.trans (isVar (node h (start := 42) (by decide)))) (by decide)
  | @step e tag a b z _ _ _ _ x record child deeper ih =>
    have whole : Mentions events y e := .step record child deeper
    obtain ⟨l, mem, r, h, fields⟩ := Abstraction.receive store.batch (by decide) absCheck sent
    simp only [Abstraction.layouts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Abstraction.skip, Abstraction.hit, Abstraction.keep, Abstraction.app,
        Abstraction.binder, Abstraction.projection, Abstraction.letE, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at fields <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fields
    · exact whole
    · have same := record_unique store.batch record (node h (start := 13) (by decide))
      simp only [List.cons.injEq, and_true] at same
      have tag : cell r.cur 14 = 1 := h.column (gate := 0) (rhs := k 1) (by decide) h.live
      rw [same.1, tag] at child
      simp [children] at child
    · exact whole
    · have same := record_unique store.batch record (node h (start := 22) (by decide))
      simp only [List.cons.injEq, and_true] at same
      have tag : cell r.cur 23 = 4 :=
        h.column (gate := 0) (rhs := k 4) (by decide) h.live
      have tag' : cell r.cur 32 = 4 :=
        h.column (gate := 0) (rhs := k 4) (by decide) h.live
      have src0 : cell r.cur 24 = cell r.cur 40 :=
        h.column (gate := 0) (rhs := c 40) (by decide) h.live
      have dst0 : cell r.cur 33 = cell r.cur 49 :=
        h.column (gate := 0) (rhs := c 49) (by decide) h.live
      have src1 : cell r.cur 25 = cell r.cur 1 :=
        h.column (gate := 0) (rhs := c 1) (by decide) h.live
      have dst1 : cell r.cur 34 = cell r.cur 10 :=
        h.column (gate := 0) (rhs := c 10) (by decide) h.live
      rw [same.1, same.2.1, same.2.2.1, tag, src0, src1] at child
      simp [children] at child
      rcases child with rfl | rfl
      · exact .step (node h (start := 31) (by decide)) (by simp [children, total, tag', dst0])
          (ih absent (h.requestAt (bus := 11) (msg := [c 40, c 61, c 19, c 58, c 49])
            (by decide) h.live))
      · exact .step (node h (start := 31) (by decide)) (by simp [children, total, tag', dst1])
          (ih absent (h.requestAt (bus := 11) (msg := [c 1, c 61, c 19, c 58, c 10])
            (by decide) h.live))
    · have same := record_unique store.batch record (node h (start := 40) (by decide))
      simp only [List.cons.injEq, and_true] at same
      have tag : cell r.cur 41 = 5 :=
        h.column (gate := 0) (rhs := k 5) (by decide) h.live
      have tag' : cell r.cur 50 = 5 :=
        h.column (gate := 0) (rhs := k 5) (by decide) h.live
      have src0 : cell r.cur 42 = cell r.cur 1 :=
        h.column (gate := 0) (rhs := c 1) (by decide) h.live
      have dst0 : cell r.cur 51 = cell r.cur 10 :=
        h.column (gate := 0) (rhs := c 10) (by decide) h.live
      have src1 : cell r.cur 43 = cell r.cur 19 :=
        h.column (gate := 0) (rhs := c 19) (by decide) h.live
      have dst1 : cell r.cur 52 = cell r.cur 28 :=
        h.column (gate := 0) (rhs := c 28) (by decide) h.live
      rw [same.1, same.2.1, same.2.2.1, tag, src0, src1] at child
      simp [children] at child
      rcases child with rfl | rfl
      · exact .step (node h (start := 49) (by decide)) (by simp [children, total, tag', dst0])
          (ih absent (h.requestAt (bus := 11) (msg := [c 1, c 61, c 37, c 58, c 10])
            (by decide) h.live))
      · exact .step (node h (start := 49) (by decide)) (by simp [children, total, tag', dst1])
          (ih absent (h.requestAt (bus := 11) (msg := [c 19, c 61, c 37, k 1 +ₑ c 58, c 28])
            (by decide) h.live))
    · have same := record_unique store.batch record (node h (start := 40) (by decide))
      simp only [List.cons.injEq, and_true] at same
      have tag : cell r.cur 41 = 6 :=
        h.column (gate := 0) (rhs := k 6) (by decide) h.live
      have tag' : cell r.cur 50 = 6 :=
        h.column (gate := 0) (rhs := k 6) (by decide) h.live
      have src0 : cell r.cur 42 = cell r.cur 1 :=
        h.column (gate := 0) (rhs := c 1) (by decide) h.live
      have dst0 : cell r.cur 51 = cell r.cur 10 :=
        h.column (gate := 0) (rhs := c 10) (by decide) h.live
      have src1 : cell r.cur 43 = cell r.cur 19 :=
        h.column (gate := 0) (rhs := c 19) (by decide) h.live
      have dst1 : cell r.cur 52 = cell r.cur 28 :=
        h.column (gate := 0) (rhs := c 28) (by decide) h.live
      rw [same.1, same.2.1, same.2.2.1, tag, src0, src1] at child
      simp [children] at child
      rcases child with rfl | rfl
      · exact .step (node h (start := 49) (by decide)) (by simp [children, total, tag', dst0])
          (ih absent (h.requestAt (bus := 11) (msg := [c 1, c 61, c 37, c 58, c 10])
            (by decide) h.live))
      · exact .step (node h (start := 49) (by decide)) (by simp [children, total, tag', dst1])
          (ih absent (h.requestAt (bus := 11) (msg := [c 19, c 61, c 37, k 1 +ₑ c 58, c 28])
            (by decide) h.live))
    · have same := record_unique store.batch record (node h (start := 30) (by decide))
      simp only [List.cons.injEq, and_true] at same
      have tag : cell r.cur 31 = 8 :=
        h.column (gate := 1) (rhs := k 8) (by decide) h.live
      have tag' : cell r.cur 40 = 8 :=
        h.column (gate := 1) (rhs := k 8) (by decide) h.live
      have src0 : cell r.cur 34 = cell r.cur 61 :=
        h.column (gate := 1) (rhs := c 61) (by decide) h.live
      have dst0 : cell r.cur 43 = cell r.cur 70 :=
        h.column (gate := 1) (rhs := c 70) (by decide) h.live
      rw [same.1, same.2.2.2.1, tag, src0] at child
      simp [children] at child
      subst child
      exact .step (node h (start := 39) (by decide)) (by simp [children, total, tag', dst0])
        (ih absent (h.requestAt (bus := 11) (msg := [c 61, c 54, c 27, c 51, c 70])
          (by decide) h.live))
    · have same := record_unique store.batch record (node h (start := 42) (by decide))
      simp only [List.cons.injEq, and_true] at same
      have tag : cell r.cur 43 = 7 :=
        h.column (gate := 1) (rhs := k 7) (by decide) h.live
      have tag' : cell r.cur 52 = 7 :=
        h.column (gate := 1) (rhs := k 7) (by decide) h.live
      have src0 : cell r.cur 44 = cell r.cur 3 :=
        h.column (gate := 1) (rhs := c 3) (by decide) h.live
      have dst0 : cell r.cur 53 = cell r.cur 12 :=
        h.column (gate := 1) (rhs := c 12) (by decide) h.live
      have src1 : cell r.cur 45 = cell r.cur 70 :=
        h.column (gate := 1) (rhs := c 70) (by decide) h.live
      have dst1 : cell r.cur 54 = cell r.cur 79 :=
        h.column (gate := 1) (rhs := c 79) (by decide) h.live
      have src2 : cell r.cur 46 = cell r.cur 21 :=
        h.column (gate := 1) (rhs := c 21) (by decide) h.live
      have dst2 : cell r.cur 55 = cell r.cur 30 :=
        h.column (gate := 1) (rhs := c 30) (by decide) h.live
      rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1, tag, src0, src1, src2] at child
      simp [children] at child
      rcases child with rfl | rfl | rfl
      · exact .step (node h (start := 51) (by decide)) (by simp [children, total, tag', dst0])
          (ih absent (h.requestAt (bus := 11) (msg := [c 3, c 63, c 39, c 60, c 12])
            (by decide) h.live))
      · exact .step (node h (start := 51) (by decide)) (by simp [children, total, tag', dst1])
          (ih absent (h.requestAt (bus := 11) (msg := [c 70, c 63, c 39, c 60, c 79])
            (by decide) h.live))
      · exact .step (node h (start := 51) (by decide)) (by simp [children, total, tag', dst2])
          (ih absent (h.requestAt (bus := 11) (msg := [c 21, c 63, c 39, k 1 +ₑ c 60, c 30])
            (by decide) h.live))

end VLean.K.Family.Visibility
