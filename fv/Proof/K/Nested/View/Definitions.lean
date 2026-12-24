import Proof.K.Nested.View.Stage
import Proof.K.Judgment.Delta

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active record)
open LevelNorm (need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {r : Frame}

/-- The two premises of a source definition are matched independently and
then the row forces their provider ranks to coincide. -/
structure DefinitionReads (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (before : Context) (first : Nat) : Prop where
  observers : SourceObservations before d events
  ranks : Judgment.Delta.checkValueProviders key = true
  values : Judgment.Delta.ReadsConstValue key params pvs traces events d before first

private theorem value_of_live (store : Store key params pvs heights traces events d)
    {m : LevelNorm.Member} (live : Active params events m r) {first slot value rank : Nat}
    (reads : DefinitionReads key params pvs traces events d before (cell r.cur first).val)
    (history : Prefix key params pvs traces events d before (cell r.cur first).val)
    (slotRead : record m.selector 7 slot 24 ∈ m.reads)
    (valueRead : need m.selector 25 [c slot, c value, c rank] ∈ m.reads)
    (smaller : (cell r.cur rank).val < (cell r.cur first).val) :
    before.1.constValue (d.slot (cell r.cur slot)) (readExpr d traces (cell r.cur value))
      (cell r.cur rank).val := by
  have sent := live.request valueRead
  simp only [List.map_cons, List.map_nil, total] at sent
  obtain ⟨_, _, found⟩ := Judgment.LiteralTyping.slotRow store.batch (live.record slotRead)
  rcases Judgment.Delta.value_provider store.batch reads.ranks sent with ⟨rankZero, _, _, _, imp⟩ |
    ⟨_, _, _, defn⟩
  · rw [rankZero] at sent ⊢
    exact reads.values.imported sent found imp
  · exact reads.values.localDef sent found defn smaller
      ⟨fun h => history.below.check (h.trans smaller), fun h => history.below.infer (h.trans smaller),
       fun h => history.below.red (h.trans smaller), fun h => history.below.defeq (h.trans smaller)⟩

/-- The selected source entry has the exact index, arity and stored type
encoded by the View register. -/
def SourceRecord (before : Context) (groups : List SourceGroup)
    (i arity : Nat) (type : VLean.Expr) (entry : SourceEntry) : Prop :=
  entry.valid before groups ∧ entry.index = i ∧ entry.arity = arity ∧ entry.type = type

/-- The source definition register can be supplied by an alias (sort, target
with empty universes) or by a full definition. -/
def SourceDefinition (before : Context) (groups : List SourceGroup)
    (i arity : Nat) (type value : VLean.Expr) : Prop :=
  (∃ target u, arity = 0 ∧ type = .sort u ∧ value = .const target [] ∧
    (.alias i target u : SourceEntry).valid before groups) ∨
    (.definition i arity type value : SourceEntry).valid before groups

theorem srcThm_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events srcThm r)
    (history : Prefix key params pvs traces events d before (cell r.cur 114).val)
    (groups : List SourceGroup) :
    (.typeOnly (d.slot (cell r.cur 90)) (cell r.cur 126).val
      (readExpr d traces (cell r.cur 117)) : SourceEntry).valid before groups := by
  have same : cell r.cur 129 = cell r.cur 114 := live.column (col := 129) (rhs := c 114) (by decide)
  have ty := constType_of_live store live (first := 129) (same.symm ▸ history)
    (slot := 90) (ty := 117) (rank := 134) (lo := 135) (arity := c 126) (by decide) (by decide) (by decide)
  have syntaxBound := syntax_of_live store live (start := 117) (lo := 137) (arity := c 126)
    (diff := (c 124 *ₑ k (-1)) +ₑ c 126) (by decide) (by decide) (by decide) (by decide)
    (by simp only [total]; grind)
  exact ⟨⟨_, ty.2⟩, syntaxBound, trivial⟩

theorem srcAlias_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events srcAlias r)
    (history : Prefix key params pvs traces events d before (cell r.cur 114).val)
    (reads : DefinitionReads key params pvs traces events d before (cell r.cur 114).val)
    (reader : d.readLevels = Arrays.readLevels traces) (groups : List SourceGroup) :
    SourceDefinition before groups (d.slot (cell r.cur 90)) 0
      (readExpr d traces (cell r.cur 130)) (readExpr d traces (cell r.cur 163)) := by
  have same : cell r.cur 172 = cell r.cur 114 := live.column (col := 172) (rhs := c 114) (by decide)
  have ty := constType_of_live store live (first := 172) (same.symm ▸ history)
    (slot := 90) (ty := 130) (rank := 177) (lo := 178) (arity := k 0) (by decide) (by decide) (by decide)
  have rankEq : cell r.cur 182 = cell r.cur 177 := live.column (col := 182) (rhs := c 177) (by decide)
  have value := value_of_live store live (first := 114) reads history (slot := 90) (value := 163) (rank := 182)
    (by decide) (by decide) (by rw [rankEq, ← same]; exact ty.1)
  have bounds := syntax_of_live store live (start := 130) (lo := 180) (arity := k 0)
    (diff := c 137 *ₑ k (-1)) (by decide) (by decide) (by decide) (by decide)
    (by simp only [total]; grind)
  obtain ⟨node, dec, ht, hx, _⟩ := store.read_ctor (live.expr (start := 130) (by decide)).fields
  have tag : cell r.cur 131 = 2 := live.column (col := 131) (rhs := k 2) (by decide)
  have lev : cell r.cur 132 = cell r.cur 123 := live.column (col := 132) (rhs := c 123) (by decide)
  have sort : readExpr d traces (cell r.cur 130) = .sort (d.readLevel (cell r.cur 123)) := by
    simpa [construct, ht, hx, tag, lev] using dec
  have body := const_nil store live (start := 163) (slot := 139) (levels := 117)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) reader
  have slot := live.record (bus := 7) (start := 90) (width := 24) (by decide)
  change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at slot
  rw [show cell r.cur 91 = 1 from live.column (col := 91) (rhs := k 1) (by decide)] at slot
  have nat := reads.observers.natOp (live.request (bus := 147) (message := [c 90, k 0, k 0]) (by decide)) ⟨_, _, _, ty.2⟩
  rw [rankEq, body] at value
  rw [sort] at bounds
  have typed := ty.2
  rw [sort] at typed
  exact .inl ⟨_, _, rfl, sort, body, ⟨_, typed⟩, bounds,
    reads.observers.definition slot ⟨_, _, _, ty.2⟩, nat.1, nat.2, ⟨_, typed, value⟩⟩

theorem srcDefn_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events srcDefn r)
    (history : Prefix key params pvs traces events d before (cell r.cur 114).val)
    (reads : DefinitionReads key params pvs traces events d before (cell r.cur 114).val)
    (groups : List SourceGroup) :
    (.definition (d.slot (cell r.cur 90)) (cell r.cur 126).val (readExpr d traces (cell r.cur 117))
      (readExpr d traces (cell r.cur 129)) : SourceEntry).valid before groups := by
  have same : cell r.cur 138 = cell r.cur 114 := live.column (col := 138) (rhs := c 114) (by decide)
  have ty := constType_of_live store live (first := 138) (same.symm ▸ history)
    (slot := 90) (ty := 117) (rank := 143) (lo := 144) (arity := c 126) (by decide) (by decide) (by decide)
  have rankEq : cell r.cur 150 = cell r.cur 143 := live.column (col := 150) (rhs := c 143) (by decide)
  have value := value_of_live store live (first := 114) reads history (slot := 90) (value := 129) (rank := 150)
    (by decide) (by decide) (by rw [rankEq, ← same]; exact ty.1)
  have typeSyntax := syntax_of_live store live (start := 117) (lo := 146) (arity := c 126)
    (diff := (c 124 *ₑ k (-1)) +ₑ c 126) (by decide) (by decide) (by decide) (by decide)
    (by simp only [total]; grind)
  have bodySyntax := syntax_of_live store live (start := 129) (lo := 148) (arity := c 126)
    (diff := c 126 +ₑ (c 136 *ₑ k (-1))) (by decide) (by decide) (by decide) (by decide)
    (by simp only [total]; grind)
  have slot := live.record (bus := 7) (start := 90) (width := 24) (by decide)
  change ((7, cell r.cur 90 :: cell r.cur 91 :: _), (1 : F)) ∈ events at slot
  rw [show cell r.cur 91 = 1 from live.column (col := 91) (rhs := k 1) (by decide)] at slot
  have nat := reads.observers.natOp (live.request (bus := 147) (message := [c 90, k 0, k 0]) (by decide)) ⟨_, _, _, ty.2⟩
  rw [rankEq] at value
  exact ⟨⟨_, ty.2⟩, typeSyntax, bodySyntax, reads.observers.definition slot ⟨_, _, _, ty.2⟩, nat.1, nat.2, ⟨_, ty.2, value⟩⟩

theorem viewDefn_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    {b first level i u ty v : F}
    (history : Prefix key params pvs traces events d before first.val)
    (reads : DefinitionReads key params pvs traces events d before first.val)
    (reader : d.readLevels = Arrays.readLevels traces) (groups : List SourceGroup)
    (sent : ((243, [b, first, level, i, u, ty, v]), (1 : F)) ∈ events) :
    level = 0 ∧ SourceDefinition before groups (d.slot i) u.val (readExpr d traces ty)
      (readExpr d traces v) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus243) (by simp [buses]) (by decide) sent
  simp only [bus243, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [srcAlias, srcDefn, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  · exact ⟨rfl, srcAlias_of_live store live history reads reader groups⟩
  · exact ⟨rfl, .inr (srcDefn_of_live store live history reads groups)⟩

end VLean.K.Nested.View
