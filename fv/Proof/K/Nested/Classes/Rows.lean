import Proof.K.Nested.Classes.Reads

/-! Expression records read by the `classes` rows: the node kinds which con-leche's
`classReadMinor` and `classReadSlots` match on, with their negations, and the spine and
array readings they are applied to. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active)
open CoreSoundness (Names term level)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {m : LevelNorm.Member} {r : Frame} {names : Names}

local notation "v" => cell r.cur

/-- A free-variable record, whose index the store bounds. -/
theorem fvar_row (store : Store key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros) :
    readTerm names d traces (v start) =
      .fvar (v (start+2)).val (readTerm names d traces (v (start+3))) ∧
    (v (start+2)).val < 2 ^ 28 := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at store live record
  have one := live.column tag
  simp only [total] at one
  have src : readExpr d traces (v start) =
      .fvar (v (start+2)).val (readExpr d traces (v (start+3))) := by
    rw [decoded]
    simp only [construct, ht, hx, hy, one]
    rfl
  refine ⟨by simp only [readTerm, src, term, id_eq], ?_⟩
  have sent := (live.expr (start := start) record).fields
  have attr := (store.batch.unit_attributes store.expressions store.agrees sent).2.1
  obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr sent
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
  rw [← fields.2.2.2.2.2.1, ← attr, src] at bound
  simp only [VLean.Expr.fvb] at bound
  omega

theorem const_row (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 3) ∈ m.zeros) :
    readTerm names d traces (v start) = .const (names.constant (d.slot (v (start+2))))
      ((Arrays.readLevels traces (v (start+3))).map (level names)) := by
  obtain ⟨row, decoded, ht, hx, hy, _⟩ := Apps.expr_at store live record
  have three := live.column tag
  simp only [total] at three
  simp only [readTerm, decoded, construct, ht, hx, hy, three, ← reader]
  rfl

theorem bvar_row (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) :
    readExpr d traces (v start) = .bvar (v (start+2)).val := by
  obtain ⟨row, decoded, ht, hx, _, _⟩ := Apps.expr_at store live record
  have zero : v (start+1) = 0 := live.poly tag
  rw [decoded]
  simp only [construct, ht, hx, zero]
  rfl

theorem sort_row (store : Store key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 2) ∈ m.zeros) :
    ∃ u, readTerm names d traces (v start) = .sort u := by
  obtain ⟨row, decoded, ht, _, _, _⟩ := Apps.expr_at store live record
  have two := live.column tag
  simp only [total] at two
  simp only [readTerm, decoded, construct, ht, two]
  exact ⟨_, rfl⟩

theorem not_fvar_row (store : Store key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (tag : v (start+1) ≠ 1) (i : Nat)
    (ty : ConLeche.Expr) : readTerm names d traces (v start) ≠ .fvar i ty := by
  obtain ⟨row, decoded, ht, _, _, _⟩ := Apps.expr_at store live record
  intro same
  rw [readTerm, decoded] at same
  have kind : (cell row 9).val ≠ 1 := by
    rw [ht]
    exact fun h => tag (Fin.ext h)
  unfold construct at same
  split at same <;> simp [term] at same
  · exact kind ‹_›
  · rename_i nat
    generalize ((d.readNat _ _ _).val) = value at same
    cases value
    simp [Core.Primitive.Literal.expr, term] at same

theorem not_sort_row (store : Store key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Apps.exprRecord m.selector start ∈ m.reads) (tag : v (start+1) ≠ 2)
    (u : ConLeche.Level) : readTerm names d traces (v start) ≠ .sort u := by
  obtain ⟨row, decoded, ht, _, _, _⟩ := Apps.expr_at store live record
  intro same
  rw [readTerm, decoded] at same
  have kind : (cell row 9).val ≠ 2 := by
    rw [ht]
    exact fun h => tag (Fin.ext h)
  unfold construct at same
  split at same <;> simp [term] at same
  · exact kind ‹_›
  · generalize ((d.readNat _ _ _).val) = value at same
    cases value
    simp [Core.Primitive.Literal.expr, term] at same

/-- con-leche's spine of the term of a unit Spine request. -/
theorem spine_row (store : Store key params pvs heights traces events d)
    (spines : Spine.checkInventory key = true) (names : Names) {e head args : F}
    (sent : ((15, [e, head, args]), (1 : F)) ∈ events) :
    (readTerm names d traces e).getAppFn = readTerm names d traces head ∧
      (readTerm names d traces e).getAppArgs = readTerms names d traces args :=
  Families.NestedRestoredSignatures.spine_term names id
    (Spine.readsSpine store spines sent)

/-- The last entry of a nonempty array record. -/
theorem last_row (store : Store key params pvs heights traces events d) (names : Names)
    (live : Active params events m r) {start : Nat}
    (record : Judgment.Normal.record m.selector 5 start 7 ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros) :
    readTerms names d traces (v start) = readTerms names d traces (v (start+2)) ++
        [readTerm names d traces (v (start+3))] ∧
      (readTerms names d traces (v start)).getLast? = some (readTerm names d traces (v (start+3))) := by
  have view := Infer.arrayView store live record
  have one := live.column tag
  simp only [total] at one
  have split : Arrays.readArray d traces (v start) =
      Arrays.readArray d traces (v (start+2)) ++ [readExpr d traces (v (start+3))] := by
    rcases view.cases with ⟨zero, _⟩ | ⟨_, _, h⟩
    · rw [one] at zero
      exact ((by decide : (1 : F) ≠ 0) zero).elim
    · simpa [Arrays.readArray] using congrArg (List.map (readExpr d traces)) h
  have terms : readTerms names d traces (v start) = readTerms names d traces (v (start+2)) ++
      [readTerm names d traces (v (start+3))] := by
    simp only [readTerms, split, List.map_append, List.map_cons, List.map_nil]
  exact ⟨terms, by rw [terms]; exact List.getLast?_concat⟩

theorem nil_row (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (record : Judgment.Normal.record m.selector 5 start 7 ∈ m.reads)
    (tag : on m.selector (c (start+1)) ∈ m.zeros) :
    Arrays.readArray d traces (v start) = [] :=
  Judgment.Stuck.array_nil live store record (live.poly tag)

/-- A zero test whose flag the row fixes to 0. -/
theorem nonzero_row (live : Active params events m r) {value : Swirl.Expr} {flag inverse : Nat}
    (tests : ∀ e ∈ Judgment.Normal.tagTests m.selector value flag inverse, e ∈ m.zeros)
    (off : on m.selector (c flag) ∈ m.zeros) : total params r value ≠ 0 := by
  intro zero
  have test := live.test tests
  rw [ite_eq_left zero, show v flag = 0 from live.poly off] at test
  exact (by decide : (0 : F) ≠ 1) test

theorem get_row (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) {xs j x : F}
    (sent : ((8, [xs, j, x]), (1 : F)) ∈ events) :
    (Arrays.readArray d traces xs)[j.val]? = some (readExpr d traces x) :=
  CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get sent (readExpr d traces))

theorem snoc_row (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start prior entry : Nat}
    (record : Judgment.Normal.record m.selector 5 start 7 ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros)
    (pre : eq m.selector (start+2) (c prior) ∈ m.zeros)
    (last : eq m.selector (start+3) (c entry) ∈ m.zeros) :
    Arrays.readArray d traces (v start) =
      Arrays.readArray d traces (v prior) ++ [readExpr d traces (v entry)] :=
  Judgment.Stuck.array_snoc live store record (live.column tag) (live.column pre) (live.column last)

theorem piResult_eq (e : ConLeche.Expr) : e.piResult = e.piBinders.2 := by
  induction e <;> simp_all [ConLeche.Expr.piResult, ConLeche.Expr.piBinders]

end VLean.K.Nested.Classes
