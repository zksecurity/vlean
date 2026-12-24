import Proof.K.Family.Fields.Rows
import Proof.K.Family.Fields.Import
import Spec.Rules.Families.Indexed

/-! The constructor field fold of a checked K batch, docs/rules.md §9.3.

A unit FamilyFields request (bus 66) comes from a live row of
`family-fields-nil`, `family-fields-prop` or `family-fields-snoc`. Induction
on its rank reads the whole fold as `Core.Families.IndexedFieldSorts`, the
field relation of the frozen family rules. The judgments of the staged
context are assumed only strictly below the rank of the request.

Two premises remain.

* `LevelMeaning`: a universe comparison in an entry of an earlier batch holds.
  `Fields/Import.lean` proves it again for every judgment export of a batch.
* `Visible`: a field whose expression is a result index occurs there under
  its own identifier. Only the negative case of the erasability bit uses it,
  because the `Contains` bus compares identifiers. Rust leaves this to the
  closing rows of `family-ctor` (docs/rules.md §4.1). -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl Core Core.Families Expressions
open Judgment (Routing)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The checks of the exported key that the field fold relies on. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  predicates : Levels.Predicates.checkInventory key = true
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  get : Arrays.checkGet key = true
  norm : LevelNorm.checkInventory key = true
  levelMax : LevelMax.checkInventory key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true

/-- The judgment inventory has all but the two checks of this rule. -/
theorem Checks.of_inventory {key : OracleCircuit} (inv : Judgment.Inventory key)
    (rows : checkInventory key = true)
    (predicates : Levels.Predicates.checkInventory key = true) : Checks key :=
  ⟨rows, predicates, inv.expressions, inv.levels, inv.arrays, inv.get, inv.norm, inv.levelMax,
    inv.judgments, inv.ranks⟩

theorem Checks.fields {key : OracleCircuit} (h : Checks key) : checkFields key = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.rows).1).1

theorem Checks.comparisons {key : OracleCircuit} (h : Checks key) : checkComparisons key = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.rows).1).2

theorem Checks.contains {key : OracleCircuit} (h : Checks key) :
    Nested.RootWalk.checkContains key = true :=
  (Bool.and_eq_true_iff.mp h.rows).2

/-- What a field request says about its arrays. `sorts` has the universe of
each field. The erasability bit is exact on identifiers. -/
structure Reading (Γ : Context) (d : Decoders) (traces : List (Option Trace))
    (fields domains indices l erasable : F) (sorts : List Level) (all : Bool) : Prop where
  bit : erasable = flag all
  fieldCount : (entries traces fields).length = sorts.length
  count : (Arrays.readArray d traces domains).length = sorts.length
  locals : ∀ x ∈ Arrays.readArray d traces fields, ∃ depth A, x = .fvar depth A
  formed : ∀ (i : Nat) a u, (Arrays.readArray d traces domains)[i]? = some a →
    sorts[i]? = some u → HasSort Γ a u ∧ (Zero (d.readLevel l) ∨ Leq u (d.readLevel l))
  visible : all = true ↔ ∀ (i : Nat) x u, (entries traces fields)[i]? = some x →
    sorts[i]? = some u → u.isZero = true ∨ x ∈ entries traces indices

/-- A field whose expression is among the result indices is there under its
own identifier. -/
def Visible (d : Decoders) (traces : List (Option Trace)) (fields indices : F) : Prop :=
  ∀ x ∈ entries traces fields, readExpr d traces x ∈ Arrays.readArray d traces indices →
    x ∈ entries traces indices

/-- It suffices that a field and a result index with one expression have one identifier. -/
theorem Visible.of_distinct {d : Decoders} {traces : List (Option Trace)} {fields indices : F}
    (distinct : ∀ x ∈ entries traces fields, ∀ y ∈ entries traces indices,
      readExpr d traces x = readExpr d traces y → x = y) : Visible d traces fields indices := by
  intro x field mem
  obtain ⟨y, index, same⟩ := List.mem_map.mp mem
  exact distinct x field y index same.symm ▸ index

private theorem forall_snoc {α β : Type} {P : α → β → Prop} {xs : List α} {ys : List β} {x : α}
    {y : β} (len : xs.length = ys.length) :
    (∀ (i : Nat) a b, (xs ++ [x])[i]? = some a → (ys ++ [y])[i]? = some b → P a b) ↔
      (∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → P a b) ∧ P x y := by
  constructor
  · intro h
    refine ⟨fun i a b ha hb => h i a b ?_ ?_, h xs.length x y (by simp) (by simp [len])⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1, ha]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1, hb]
  · rintro ⟨h, last⟩ i a b ha hb
    rcases Nat.lt_trichotomy i xs.length with lt | rfl | gt
    · rw [List.getElem?_append_left lt] at ha
      rw [List.getElem?_append_left (len ▸ lt)] at hb
      exact h i a b ha hb
    · rw [List.getElem?_concat_length] at ha
      rw [len, List.getElem?_concat_length] at hb
      cases ha
      cases hb
      exact last
    · rw [List.getElem?_eq_none (by simp; omega)] at ha
      cases ha

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

theorem Reading.nil (h : Active params events nil r)
    (store : Store key params pvs heights traces events d) {indices l : F} :
    Reading Γ d traces (cell r.cur 17) (cell r.cur 10) indices l 1 [] true := by
  have fields := entries_nil h store (start := 17) (by decide) (h.poly (e := c 18) (by decide))
  have domains := array_nil h store (start := 10) (by decide) (h.poly (e := c 11) (by decide))
  refine ⟨rfl, by rw [fields]; rfl, by rw [domains]; rfl, ?_, by simp, by simp⟩
  rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 17) = [] from fields]
  simp

/-- A step row extends the reading of its premise [0] by one field. -/
theorem Reading.snoc {sorts : List Level} {all : Bool} (row : Step events d traces Γ r)
    (before : Reading Γ d traces (cell r.cur 59) (cell r.cur 69) (cell r.cur 76) (cell r.cur 52)
      (cell r.cur 66) sorts all)
    (fits : Zero (d.readLevel (cell r.cur 52)) ∨
      Leq (d.readLevel (cell r.cur 38)) (d.readLevel (cell r.cur 52))) :
    Reading Γ d traces (cell r.cur 45) (cell r.cur 28) (cell r.cur 76) (cell r.cur 52)
      (cell r.cur 35) (sorts ++ [d.readLevel (cell r.cur 38)])
      (all && ((d.readLevel (cell r.cur 38)).isZero ||
        decide (cell r.cur 95 ∈ entries traces (cell r.cur 76)))) := by
  refine ⟨row.erasable before.bit, by simp [row.fields, before.fieldCount],
    by simp [row.domains, before.count], ?_, ?_, ?_⟩
  · intro x mem
    rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 45) = _ from row.fields,
      List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact before.locals x old
    · exact row.isLocal
  · rw [row.domains]
    exact (forall_snoc before.count).mpr ⟨before.formed, row.formed, fits⟩
  · rw [row.fields, forall_snoc before.fieldCount, ← before.visible]
    simp

/-- Every unit field request of a checked batch reads as the whole fold. The
judgments are used only below the rank of the request. -/
theorem reading_of_request (checks : Checks key)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevel = Levels.read traces) (imports : ImportedLeq params traces events)
    {block fields domains indices l erasable rank : F}
    (sent : ((66, [block, fields, domains, indices, l, erasable, rank]), (1 : F)) ∈ events)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    ∃ sorts all, Reading Γ d traces fields domains indices l erasable sorts all := by
  have routing := Routing.of_batch store.batch checks.judgments checks.ranks
  have reads := levelReads_of_batch store.batch checks.levels checks.arrays checks.get
    checks.norm checks.levelMax
  induction size : rank.val using Nat.strong_induction_on
    generalizing block fields domains indices l erasable rank with
  | ind _ ih =>
    subst size
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch checks.fields (by decide : 66 ≠ 2) sent
    have extend (shape : m = prop ∨ m = Fields.snoc)
        (message : [cell r.cur 21, cell r.cur 45, cell r.cur 28, cell r.cur 76, cell r.cur 52,
          cell r.cur 35, cell r.cur 104] = [block, fields, domains, indices, l, erasable, rank])
        (fits : Zero (d.readLevel (cell r.cur 52)) ∨
          Leq (d.readLevel (cell r.cur 38)) (d.readLevel (cell r.cur 52))) :
        ∃ sorts all, Reading Γ d traces fields domains indices l erasable sorts all := by
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
      have row := step_of_active live shape store reader checks.levels checks.fields
        checks.contains routing below
      obtain ⟨sorts, all, before⟩ :=
        ih _ row.previousBefore row.previous (below.mono row.previousBefore.le) rfl
      exact ⟨_, _, before.snoc row fits⟩
    simp only [members, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · change [cell r.cur 3, cell r.cur 17, cell r.cur 10, cell r.cur 31, cell r.cur 24, 1,
        cell r.cur 38] = _ at payload
      simp only [List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      exact ⟨_, _, .nil live store⟩
    · exact extend (.inl rfl) payload
        (.inl (by rw [reader]; exact prop_zero live store.batch checks.levels checks.predicates))
    · exact extend (.inr rfl) payload
        (.inr (by
          rw [reader]
          exact (snoc_leq live store.batch checks.comparisons reads imports).2))

section Relation

variable {fields domains indices l erasable : F} {sorts : List Level} {all : Bool}

/-- The reading is the field relation of the family rules. The premise about
identifiers matters only when the bit is zero. -/
theorem Reading.fieldSorts (h : Reading Γ d traces fields domains indices l erasable sorts all)
    (visible : all = false → Visible d traces fields indices) :
    IndexedFieldSorts Γ (Arrays.readArray d traces fields) (Arrays.readArray d traces domains)
      (Arrays.readArray d traces indices) (d.readLevel l) sorts all where
  count := h.count
  formed := h.formed
  visible := by
    constructor
    · intro on i x u atField atSort
      rw [Arrays.readArray, List.getElem?_map, Option.map_eq_some_iff] at atField
      obtain ⟨id, atField, rfl⟩ := atField
      exact (h.visible.mp on i id u atField atSort).imp_right contains_expr
    · intro each
      cases all with
      | true => rfl
      | false =>
        refine h.visible.mpr fun i id u atField atSort => ?_
        refine (each i (readExpr d traces id) u ?_ atSort).imp_right fun mem =>
          visible rfl id (List.mem_of_getElem? atField) mem
        rw [Arrays.readArray, List.getElem?_map, show (Arrays.Kind.expr.read traces fields)[i]? = _
          from atField]
        rfl

/-- A bit of one needs no premise about identifiers. -/
theorem Reading.fieldSorts_erasable
    (h : Reading Γ d traces fields domains indices l 1 sorts all) :
    IndexedFieldSorts Γ (Arrays.readArray d traces fields) (Arrays.readArray d traces domains)
      (Arrays.readArray d traces indices) (d.readLevel l) sorts true := by
  obtain rfl : all = true := flag_true.mp h.bit.symm
  exact h.fieldSorts (fun off => absurd off (by decide))

/-- Without that premise the fold still states the relation, with a bit that
is at least the one that it sends. -/
theorem Reading.fieldSorts_some
    (h : Reading Γ d traces fields domains indices l erasable sorts all) :
    ∃ visible, (all = true → visible = true) ∧
      IndexedFieldSorts Γ (Arrays.readArray d traces fields) (Arrays.readArray d traces domains)
        (Arrays.readArray d traces indices) (d.readLevel l) sorts visible := by
  cases all with
  | true => exact ⟨true, id, h.fieldSorts (fun off => absurd off (by decide))⟩
  | false =>
    by_cases each : ∀ (i : Nat) x u, (Arrays.readArray d traces fields)[i]? = some x →
        sorts[i]? = some u → u.isZero = true ∨ x ∈ Arrays.readArray d traces indices
    · exact ⟨true, fun _ => rfl, h.count, h.formed, ⟨fun _ => each, fun _ => rfl⟩⟩
    · exact ⟨false, id, h.count, h.formed,
        ⟨fun on => absurd on (by decide), fun all => absurd all each⟩⟩

end Relation

/-- A unit field request of a checked batch states the field relation of the
frozen family rules, with the erasability bit that it sends. -/
theorem fieldSorts_of_request (checks : Checks key)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevel = Levels.read traces) (imports : ImportedLeq params traces events)
    {block fields domains indices l erasable rank : F}
    (sent : ((66, [block, fields, domains, indices, l, erasable, rank]), (1 : F)) ∈ events)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (visible : erasable = 0 → Visible d traces fields indices) :
    ∃ sorts all, erasable = flag all ∧
      IndexedFieldSorts Γ (Arrays.readArray d traces fields) (Arrays.readArray d traces domains)
        (Arrays.readArray d traces indices) (d.readLevel l) sorts all := by
  obtain ⟨sorts, all, reading⟩ := reading_of_request checks store reader imports sent below
  exact ⟨sorts, all, reading.bit, reading.fieldSorts fun off => visible (by
    rw [reading.bit, off]; rfl)⟩

/-- The same statement for the decoder of the batch. The store reads follow
from the checks, and imported comparisons from the entries of earlier batches. -/
theorem fieldSorts_of_batch {arena : Nat → Vector F 8} {log : J0.Log} {valid : Entry → Prop}
    (checks : Checks key) (hashes : LevelHash.checkInventory key = true)
    (batch : Batch key params pvs heights traces events) (slot : J0.Digest → Nat)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → LevelMeaning log e)
    {block fields domains indices l erasable rank : F}
    (sent : ((66, [block, fields, domains, indices, l, erasable, rank]), (1 : F)) ∈ events) :
    let d := Judgment.decoder key params events slot traces
    Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
    (erasable = 0 → Visible d traces fields indices) →
    rank.val < 2 ^ 28 ∧ ∃ sorts all, erasable = flag all ∧
      IndexedFieldSorts Γ (Arrays.readArray d traces fields) (Arrays.readArray d traces domains)
        (Arrays.readArray d traces indices) (Levels.read traces l) sorts all := by
  intro d below visible
  have imports : ImportedLeq params traces events :=
    importedLeq batch hashes checks.levels checks.arrays replay compress good prior sound
  have agrees : d.Agrees traces events := Arrays.agrees batch checks.levels checks.arrays d
  exact ⟨fields_bound batch checks.fields sent, fieldSorts_of_request checks
    ⟨batch, checks.expressions, checks.arrays, agrees⟩ rfl imports sent below visible⟩

end VLean.K.Family.Fields

#print axioms VLean.K.Family.Fields.reading_of_request
#print axioms VLean.K.Family.Fields.Reading.fieldSorts_some
#print axioms VLean.K.Family.Fields.fieldSorts_of_request
#print axioms VLean.K.Family.Fields.fieldSorts_of_batch
