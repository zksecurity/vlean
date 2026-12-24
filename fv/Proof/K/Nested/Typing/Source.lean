import Proof.K.Nested.View
import Proof.K.Shape

/-! The source rows of `NpViewAny` and `NpViewDefn`, read against the
declaration history alone.

`View.viewAny_of_request` and `View.viewDefn_of_request` read the slot kinds
through `View.SourceObservations`, and the metadata of source inductives
through `View.SourceData`. Both quantify over every slot, class and metadata
request of the batch, so both fail in a batch that also requests the record of
a declaration which `before` does not hold. The former of the certificate's
own block is such a declaration (`not_sourceObservations_of_fresh`,
`not_sourceData_of_fresh`).

A typing rule reads only the type of an `NpViewAny` answer, which every source
row takes from its ranked `ConstType` premise. A definition also needs its
kind, which is read here only at a slot with a type in `before`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active record)
open LevelNorm (need)
open View

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {r : Frame}

theorem not_sourceObservations_of_fresh {i : F} {tail : List F}
    (sent : ((7, i :: 4 :: tail), (1 : F)) ∈ events) (fresh : before.2.isInd (d.slot i) = false) :
    ¬SourceObservations before d events :=
  fun all => Bool.false_ne_true (fresh.symm.trans (all.inductiveSlot sent))

theorem not_sourceData_of_fresh {i np ni nc flag rank : F}
    (sent : ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ events)
    (fresh : ∀ a b e f, ¬before.2.indData (d.slot i) a b e f) : ¬SourceData events d before :=
  fun all => fresh _ _ _ _ (all.ind sent).2

/-- The kind and class of a definition slot. The kind is read only at a slot
with a type in `before`. `Shape.ReadsNatOp` constrains only the slots that
`before` holds as primitives or eliminators. -/
structure DefinitionSlots (events : List Event) (d : Decoders) (before : Context) : Prop where
  kind : ∀ {i : F} {tail : List F} {n : Nat} {t : VLean.Expr} {q : Nat},
    ((7, i :: 1 :: tail), (1 : F)) ∈ events → before.1.constType (d.slot i) n t q →
    before.1.kind (d.slot i) = .definition
  natOp : Shape.ReadsNatOp d before.1 events

theorem DefinitionSlots.ordinary (reads : DefinitionSlots events d before) {i : F}
    (sent : ((147, [i, 0, 0]), (1 : F)) ∈ events) :
    before.1.natOpClass (d.slot i) = 0 ∧ before.1.eliminator (d.slot i) = false := by
  constructor
  · by_contra pinned
    exact pinned (reads.natOp.natOpClass sent pinned).symm
  · by_contra on
    exact reads.natOp.eliminator sent (Bool.not_eq_false _ ▸ on) rfl

/-! ### Types -/

/-- The entry selected for a level-zero request carries the requested type. -/
private theorem selected_type {b first i u ty : F} {src : Sources before groups}
    (selection : SourceSelection events d b first src)
    (sent : ((240, [b, first, 0, i, u, ty]), (1 : F)) ∈ events) {q : Nat}
    (typed : before.1.constType (d.slot i) u.val (readExpr d traces ty) q) :
    ViewType src.environment (d.slot i) u.val (readExpr d traces ty) := by
  obtain ⟨e, mem, slot⟩ := selection.covered sent
  obtain ⟨arity, raw⟩ := selection.typeUnique e mem (slot.symm ▸ typed)
  simpa only [slot, arity, raw] using sourceRecord_type mem

/-- A unit `NpViewAny` request, without a premise on slot kinds or inductive
metadata. -/
theorem viewAny_of_history (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true)
    {b first level i u ty : F} {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}
    (history : Prefix key params pvs traces events d before first.val)
    (selection : SourceSelection events d b first src) (tables : BlockTables events d traces b first p w)
    (unique : ∀ s, ((introView src p w s).consts.map (·.name)).Nodup)
    (sent : ((240, [b, first, level, i, u, ty]), (1 : F)) ∈ events) :
    level.val < 4 ∧ ViewType (introView src p w level.val) (d.slot i) u.val (readExpr d traces ty) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus240) (by simp [buses]) (by decide) sent
  simp only [bus240, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [srcThm, srcIndAny, srcCtorAny, srcAliasAny, srcDefnAny, srcInd, srcCtor, srcAlias, srcDefn,
      blkFormer, blkCtor, genRec, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
    refine ⟨by decide, ?_⟩
  · have same : cell r.cur 129 = cell r.cur 114 := live.column (col := 129) (rhs := c 114) (by decide)
    exact selected_type selection sent (constType_of_live store live (first := 129) (same.symm ▸ history)
      (slot := 90) (ty := 117) (rank := 134) (lo := 135) (arity := c 126)
      (by decide) (by decide) (by decide)).2
  · have same : cell r.cur 161 = cell r.cur 131 := live.column (col := 161) (rhs := c 131) (by decide)
    exact selected_type selection sent (constType_of_live store live (first := 161) (same.symm ▸ history)
      (slot := 97) (ty := 149) (rank := 174) (lo := 175) (arity := c 158)
      (by decide) (by decide) (by decide)).2
  · have same : cell r.cur 168 = cell r.cur 93 := live.column (col := 168) (rhs := c 93) (by decide)
    exact selected_type selection sent (constType_of_live store live (first := 168) (same.symm ▸ history)
      (slot := 126) (ty := 156) (rank := 181) (lo := 182) (arity := c 165)
      (by decide) (by decide) (by decide)).2
  · have same : cell r.cur 172 = cell r.cur 114 := live.column (col := 172) (rhs := c 114) (by decide)
    exact selected_type selection sent (constType_of_live store live (first := 172) (same.symm ▸ history)
      (slot := 90) (ty := 130) (rank := 177) (lo := 178) (arity := k 0)
      (by decide) (by decide) (by decide)).2
  · have same : cell r.cur 138 = cell r.cur 114 := live.column (col := 138) (rhs := c 114) (by decide)
    exact selected_type selection sent (constType_of_live store live (first := 138) (same.symm ▸ history)
      (slot := 90) (ty := 117) (rank := 143) (lo := 144) (arity := c 126)
      (by decide) (by decide) (by decide)).2
  · exact blkFormer_of_live live tables (unique 1)
  · exact blkCtor_of_live live tables (unique 2)
  · exact genRec_of_live live tables (unique 3)

/-! ### Definitions -/

private theorem value_at (store : Store key params pvs heights traces events d)
    {m : LevelNorm.Member} (live : Active params events m r) {first slot value rank : Nat}
    (ranks : Judgment.Delta.checkValueProviders key = true)
    (values : Judgment.Delta.ReadsConstValue key params pvs traces events d before (cell r.cur first).val)
    (history : Prefix key params pvs traces events d before (cell r.cur first).val)
    (slotRead : record m.selector 7 slot 24 ∈ m.reads)
    (valueRead : need m.selector 25 [c slot, c value, c rank] ∈ m.reads)
    (smaller : (cell r.cur rank).val < (cell r.cur first).val) :
    before.1.constValue (d.slot (cell r.cur slot)) (readExpr d traces (cell r.cur value))
      (cell r.cur rank).val := by
  have sent := live.request valueRead
  simp only [List.map_cons, List.map_nil, total] at sent
  obtain ⟨_, _, found⟩ := Judgment.LiteralTyping.slotRow store.batch (live.record slotRead)
  rcases Judgment.Delta.value_provider store.batch ranks sent with ⟨rankZero, _, _, _, imp⟩ | ⟨_, _, _, defn⟩
  · rw [rankZero] at sent ⊢
    exact values.imported sent found imp
  · exact values.localDef sent found defn smaller
      ⟨fun h => history.below.check (h.trans smaller), fun h => history.below.infer (h.trans smaller),
       fun h => history.below.red (h.trans smaller), fun h => history.below.defeq (h.trans smaller)⟩

/-- A unit `NpViewDefn` request is a definition of the history, at level zero. -/
theorem viewDefn_of_history (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true) (ranks : Judgment.Delta.checkValueProviders key = true)
    {b first level i u ty value : F}
    (history : Prefix key params pvs traces events d before first.val)
    (values : Judgment.Delta.ReadsConstValue key params pvs traces events d before first.val)
    (slots : DefinitionSlots events d before)
    (reader : d.readLevels = Arrays.readLevels traces) (groups : List SourceGroup)
    (sent : ((243, [b, first, level, i, u, ty, value]), (1 : F)) ∈ events) :
    level = 0 ∧ SourceDefinition before groups (d.slot i) u.val (readExpr d traces ty)
      (readExpr d traces value) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus243) (by simp [buses]) (by decide) sent
  simp only [bus243, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [srcAlias, srcDefn, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
    refine ⟨rfl, ?_⟩
  · have same : cell r.cur 172 = cell r.cur 114 := live.column (col := 172) (rhs := c 114) (by decide)
    have type := constType_of_live store live (first := 172) (same.symm ▸ history)
      (slot := 90) (ty := 130) (rank := 177) (lo := 178) (arity := k 0) (by decide) (by decide) (by decide)
    have rankEq : cell r.cur 182 = cell r.cur 177 := live.column (col := 182) (rhs := c 177) (by decide)
    have body := value_at store live (first := 114) ranks values history (slot := 90) (value := 163)
      (rank := 182) (by decide) (by decide) (by rw [rankEq, ← same]; exact type.1)
    have bounds := syntax_of_live store live (start := 130) (lo := 180) (arity := k 0)
      (diff := c 137 *ₑ k (-1)) (by decide) (by decide) (by decide) (by decide)
      (by simp only [total]; grind)
    obtain ⟨node, dec, ht, hx, _⟩ := store.read_ctor (live.expr (start := 130) (by decide)).fields
    have tag : cell r.cur 131 = 2 := live.column (col := 131) (rhs := k 2) (by decide)
    have lev : cell r.cur 132 = cell r.cur 123 := live.column (col := 132) (rhs := c 123) (by decide)
    have sort : readExpr d traces (cell r.cur 130) = .sort (d.readLevel (cell r.cur 123)) := by
      simpa [construct, ht, hx, tag, lev] using dec
    have target := const_nil store live (start := 163) (slot := 139) (levels := 117)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) reader
    have slot := live.record (bus := 7) (start := 90) (width := 24) (by decide)
    change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at slot
    rw [show cell r.cur 91 = 1 from live.column (col := 91) (rhs := k 1) (by decide)] at slot
    have nat := slots.ordinary (live.request (bus := 147) (message := [c 90, k 0, k 0]) (by decide))
    rw [rankEq, target] at body
    rw [sort] at bounds
    have typed := type.2
    rw [sort] at typed
    exact .inl ⟨_, _, rfl, sort, target, ⟨_, typed⟩, bounds,
      slots.kind slot type.2, nat.1, nat.2, ⟨_, typed, body⟩⟩
  · have same : cell r.cur 138 = cell r.cur 114 := live.column (col := 138) (rhs := c 114) (by decide)
    have type := constType_of_live store live (first := 138) (same.symm ▸ history)
      (slot := 90) (ty := 117) (rank := 143) (lo := 144) (arity := c 126) (by decide) (by decide) (by decide)
    have rankEq : cell r.cur 150 = cell r.cur 143 := live.column (col := 150) (rhs := c 143) (by decide)
    have body := value_at store live (first := 114) ranks values history (slot := 90) (value := 129)
      (rank := 150) (by decide) (by decide) (by rw [rankEq, ← same]; exact type.1)
    have typeSyntax := syntax_of_live store live (start := 117) (lo := 146) (arity := c 126)
      (diff := (c 124 *ₑ k (-1)) +ₑ c 126) (by decide) (by decide) (by decide) (by decide)
      (by simp only [total]; grind)
    have bodySyntax := syntax_of_live store live (start := 129) (lo := 148) (arity := c 126)
      (diff := c 126 +ₑ (c 136 *ₑ k (-1))) (by decide) (by decide) (by decide) (by decide)
      (by simp only [total]; grind)
    have slot := live.record (bus := 7) (start := 90) (width := 24) (by decide)
    change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at slot
    rw [show cell r.cur 91 = 1 from live.column (col := 91) (rhs := k 1) (by decide)] at slot
    have nat := slots.ordinary (live.request (bus := 147) (message := [c 90, k 0, k 0]) (by decide))
    rw [rankEq] at body
    exact .inr ⟨⟨_, type.2⟩, typeSyntax, bodySyntax, slots.kind slot type.2, nat.1, nat.2, ⟨_, type.2, body⟩⟩

end VLean.K.Nested.Typing
