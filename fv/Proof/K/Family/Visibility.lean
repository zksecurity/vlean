import Proof.K.Family.Visibility.Closing

/-! Visible fields of a checked `family-ctor` row, docs/rules.md §4.1 and §9.3.

`Fields.Visible` says that a field whose expression is a result index is a
result index under its own identifier. The `Contains` bus compares
identifiers, so the field fold alone does not give this when the erasability
bit is zero. A `family-ctor` row does. It applies the motive to the result
indices, and it closes this application over the fields and the induction
hypotheses. Suppose that an index `y` and a field `x` hold one variable under
two identifiers.

* `y` is not a binder. The fields and hypotheses have increasing levels, so
  the only binder at the level of `x` is `x`.
* So closing keeps `y` in every abstracted body (`Mentions.abs`), and the row
  that abstracts `x` bounds the level of `y` strictly by the level of `x`
  (`below_of_close`). The two levels are equal.

Two identifiers may still hold one expression elsewhere in the store: no
statement here assumes that `readExpr` is injective. -/

set_option autoImplicit false
namespace VLean.K.Family.Visibility
open Swirl Core Core.Families Expressions ExportCore
open Judgment.Application (Store)
open Judgment.Normal (Active previous childDifference provider_of_request)
open Fields (entries Visible flag)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- A chain request past the start of its member comes from a `family-ctor` row. -/
theorem constructor_of_chain (checks : Checks key)
    (batch : Batch key params pvs heights traces events) {message : List F}
    (sent : ((71, message), (1 : F)) ∈ events) (past : message[31]? ≠ some 0) :
    ∃ r, Active params events constructor r ∧
      constructor.message.map (total params r) = message := by
  obtain ⟨m, among, r, live, payload⟩ := provider_of_request batch checks.chain (by decide) sent
  simp only [chainMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · exact absurd (by rw [← payload]; rfl) past
  · exact ⟨r, live, payload⟩

/-- The hypotheses of a constructor row lie above all its fields. -/
theorem fields_below (h : Active params events constructor r)
    (store : Store key params pvs heights traces events d) :
    arrayFvb (Arrays.readArray d traces (cell r.cur 113)) ≤
      (cell r.cur 292 + cell r.cur 462).val := by
  have sent : ((5, [cell r.cur 113, cell r.cur 114, cell r.cur 115, cell r.cur 116, cell r.cur 117,
      cell r.cur 118, cell r.cur 119]), (1 : F)) ∈ events :=
    h.record (bus := 5) (start := 113) (width := 7) (by decide)
  have attributes := (Arrays.expression_array store.batch store.expressions store.arrays
    store.agrees sent).2.2.1
  rw [arrayFvb, attributes.fvb_eq]
  have bit := h.poly (e := c 461 *ₑ (k (-1) +ₑ c 461)) (by decide)
  have product := h.poly (e := .sub (c 461 *ₑ (c 119 +ₑ c 292 *ₑ k (-1))) (c 462)) (by decide)
  have gap := h.bound (s := ⟨c 1, c 119 *ₑ k (-1) +ₑ c 292 +ₑ c 462 *ₑ k 2, 463, 464⟩)
    (by decide) h.live
  simp only [total] at bit product gap
  rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
  · have zero : cell r.cur 462 = 0 := by
      rw [off] at product
      grind
    rw [zero] at gap ⊢
    exact le28 attributes.fvb_lt gap (by grind)
  · have one : cell r.cur 461 = 1 := by grind
    rw [one] at product
    exact le_of_eq (congrArg Fin.val (by grind))

/-- A checked constructor row proves the visibility premise of its field fold. -/
theorem visible_of_row (checks : Checks key)
    (store : Store key params pvs heights traces events d)
    (h : Active params events constructor r) :
    Visible d traces (cell r.cur 113) (cell r.cur 361) := by
  intro x field seen
  obtain ⟨y, index, same⟩ := List.mem_map.mp seen
  have fieldOrder := Direct.localsAfter_of_request store checks.helpers
    (h.request (bus := 64) (message := [c 113, c 292]) (by decide))
  have hypOrder := Direct.localsAfter_of_request store checks.helpers
    (h.request (bus := 64) (message := [c 141, c 292 +ₑ c 462]) (by decide))
  simp only [total] at fieldOrder hypOrder
  obtain ⟨level, A, var, _⟩ := local_above fieldOrder (List.mem_map_of_mem field)
  have binders := concat_entries store checks.concat
    (h.request (bus := 60) (message := [c 113, c 141, c 218]) (by decide))
  simp only [total] at binders
  by_cases binder : y ∈ entries traces (cell r.cur 218)
  · rw [binders, List.mem_append] at binder
    rcases binder with old | hyp
    · exact List.inj_on_of_nodup_map (nodup_of_order fieldOrder) old field same ▸ index
    · obtain ⟨depth, B, eq, above⟩ := local_above hypOrder (List.mem_map_of_mem hyp)
      have low := (fvb_le_of_mem (List.mem_map_of_mem (f := readExpr d traces) field)).trans
        ((fields_below h store).trans above)
      rw [same, var] at eq
      rw [var] at low
      injection eq with depths
      simp only [VLean.Expr.fvb] at low
      omega
  · have applied : Mentions events y (cell r.cur 11) := apps_mentions store checks.apps
      (h.request (bus := 61) (message := [c 250, c 361, c 11]) (by decide)) index
    have tag : cell r.cur 226 = 4 := h.column (rhs := k 4) (by decide)
    have fn : cell r.cur 227 = cell r.cur 11 := h.column (rhs := c 11) (by decide)
    have result : Mentions events y (cell r.cur 225) :=
      .step (h.expr (start := 225) (by decide)).fields (by simp [children, tag, fn]) applied
    obtain ⟨depth, B, eq, lt⟩ := below_of_close store checks.close checks.abs
      (h.request (bus := 62) (message := [c 225, c 218, c 234]) (by decide)) result
      (same.trans var) binder x (by
        simp only [total]
        rw [binders]
        exact List.mem_append_left _ field)
    rw [var] at eq
    injection eq with depths
    omega

/-- The field fold that a constructor row requests, and where its rank lies. -/
theorem fields_request (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (h : Active params events constructor r) :
    ((66, [cell r.cur 31, cell r.cur 113, cell r.cur 103, cell r.cur 361, cell r.cur 199,
      cell r.cur 110, cell r.cur 456]), (1 : F)) ∈ events ∧
    (cell r.cur 456).val ≤ (cell r.cur 317).val ∧ (cell r.cur 456).val < (cell r.cur 424).val := by
  have sent := h.request (bus := 66)
    (message := [c 31, c 113, c 103, c 361, c 199, c 110, c 456]) (by decide)
  have small := Fields.fields_bound batch checks.fields.fields sent
  exact ⟨sent, le28 small
    (h.bound (s := ⟨c 1, c 317 +ₑ c 456 *ₑ k (-1), 472, 473⟩) (by decide) h.live)
    (by simp only [total]; grind), h.child_lt (parent := 424) (child := 456) (lo := 457) (hi := 458)
      (by decide) (by decide) small⟩

/-- The field relation of the frozen family rules at a checked constructor row,
for either value of the erasability bit. The judgments of the staged context
are assumed only below the rank of the fold. -/
theorem fieldSorts_of_row (checks : Checks key)
    (store : Store key params pvs heights traces events d)
    (reader : d.readLevel = Levels.read traces)
    (imports : Fields.ImportedLeq params traces events) (h : Active params events constructor r)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 456).val) :
    ∃ sorts all, cell r.cur 110 = flag all ∧
      IndexedFieldSorts Γ (Arrays.readArray d traces (cell r.cur 113))
        (Arrays.readArray d traces (cell r.cur 103)) (Arrays.readArray d traces (cell r.cur 361))
        (d.readLevel (cell r.cur 199)) sorts all :=
  Fields.fieldSorts_of_request checks.fields store reader imports
    (fields_request checks store.batch h).1 below fun _ => visible_of_row checks store h

/-- The same statement for the decoder of the batch. -/
theorem fieldSorts_of_batch {arena : Nat → Vector F 8} {log : J0.Log} {valid : Entry → Prop}
    (checks : Checks key) (hashes : LevelHash.checkInventory key = true)
    (batch : Batch key params pvs heights traces events) (slot : J0.Digest → Nat)
    (replay : ExportCore.SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → Fields.LevelMeaning log e) (h : Active params events constructor r) :
    let d := Judgment.decoder key params events slot traces
    Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 456).val →
    ∃ sorts all, cell r.cur 110 = flag all ∧
      IndexedFieldSorts Γ (Arrays.readArray d traces (cell r.cur 113))
        (Arrays.readArray d traces (cell r.cur 103)) (Arrays.readArray d traces (cell r.cur 361))
        (Levels.read traces (cell r.cur 199)) sorts all := by
  intro d below
  have store : Store key params pvs heights traces events d :=
    ⟨batch, checks.fields.expressions, checks.fields.arrays,
      Arrays.agrees batch checks.fields.levels checks.fields.arrays d⟩
  exact (Fields.fieldSorts_of_batch checks.fields hashes batch slot replay compress good prior sound
    (fields_request checks batch h).1 below fun _ => visible_of_row checks store h).2

end VLean.K.Family.Visibility

#print axioms VLean.K.Family.Visibility.constructor_of_chain
#print axioms VLean.K.Family.Visibility.visible_of_row
#print axioms VLean.K.Family.Visibility.fieldSorts_of_row
#print axioms VLean.K.Family.Visibility.fieldSorts_of_batch
