import Proof.K.Nested.Formation.Sources
import Proof.K.History.Start

/-! Every slot that a nested certificate asks the source list about is read
at a rank before the start of the block.

A source row of the View family reads the type of its slot at a provider rank
below the first rank of the block. That rank can be an intermediate stage of
the slot, but no admission span crosses the start of the block, so the final
rank of the slot is below it as well. The rows of the block itself answer only
requests at a positive level and the constructor requests on bus 245. The
latter are the only requests which need the slot to be typed in the history. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (Active record)
open LevelNorm (need)
open TermAdmission (HasType)
open View

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The slots of the unit source requests at a certificate key are read at a
rank before the block. The fields follow the requests of `SourcesSelected`. -/
structure SourceRanks (events : List Event) (d : Decoders) (before : Context) (block first : F) :
    Prop where
  types : ∀ {i u ty : F}, ((240, [block, first, 0, i, u, ty]), (1 : F)) ∈ events →
    EarlierSlot events i first.val
  definitions : ∀ {lvl i u ty value : F},
    ((243, [block, first, lvl, i, u, ty, value]), (1 : F)) ∈ events → EarlierSlot events i first.val
  formers : ∀ {lvl i u ty np ni all cs : F},
    ((241, [block, first, lvl, i, u, ty, np, ni, all, cs]), (1 : F)) ∈ events →
    EarlierSlot events i first.val
  constructors : ∀ {lvl i u ty np nf parent : F},
    ((242, [block, first, lvl, i, u, ty, np, nf, parent]), (1 : F)) ∈ events →
    EarlierSlot events i first.val
  selected : ∀ {i u ty np nf : F}, ((245, [block, first, i, u, ty, np, nf]), (1 : F)) ∈ events →
    HasType before (d.slot i) → EarlierSlot events i first.val

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {tag owner block first finish : F}

/-- A type request at a rank before an admission span reads a slot whose final
rank is before the span. -/
theorem earlierSlot_of_type (layout : History.Layout key) (checks : History.MemberChecks key)
    (span : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events) {i u ty rank : F}
    (sent : ((24, [i, u, ty, rank]), (1 : F)) ∈ b.events)
    (lt : rank.val < 2 ^ 28 → rank.val < first.val) : EarlierSlot b.events i first.val := by
  obtain ⟨bound, matched⟩ := Judgment.Constants.declaration_rank b.evaluated
    (Bool.and_eq_true_iff.mp layout.judgments.delta).2 sent
  obtain ⟨_, _, _, _, _, _, read, available⟩ :=
    Slot.type_of_provider b.evaluated layout.judgments.declarations.types matched
  exact ⟨_, _, _, _, _, _, _, _, read, b.available_before checks span available (lt bound)⟩

/-- The type premise of a source row, with its strict rank decrease. The
column `base` is the copy of the first rank used by the decrease. -/
theorem earlierSlot_of_live (layout : History.Layout key) (checks : History.MemberChecks key)
    {m : LevelNorm.Member} {r : Frame} (live : Active params b.events m r)
    {slot ty rank start base lo : Nat} {arity : Swirl.Expr}
    (span : ((59, [tag, owner, cell r.cur start, finish]), (1 : F)) ∈ b.events)
    (copy : LevelNorm.eq m.selector base (c start) ∈ m.zeros)
    (read : need m.selector 24 [c slot, arity, c ty, c rank] ∈ m.reads)
    (gap : splitAt m.selector ((k (-1) +ₑ c base) +ₑ (c rank *ₑ k (-1))) lo ∈ m.splits) :
    EarlierSlot b.events (cell r.cur slot) (cell r.cur start).val := by
  have same : cell r.cur base = cell r.cur start := live.column copy
  have sent := live.request read
  simp only [List.map_cons, List.map_nil, total] at sent
  exact earlierSlot_of_type layout checks span sent fun bound => same ▸ earlier live gap bound

/-- Bus 240 at level zero is answered by the five source rows. The block and
generated rows send levels one, two and three. -/
theorem earlierSlot_of_viewAny (layout : History.Layout key) (checks : History.MemberChecks key)
    (checked : View.checkInventory key = true)
    (span : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events) {i u ty : F}
    (sent : ((240, [block, first, 0, i, u, ty]), (1 : F)) ∈ b.events) :
    EarlierSlot b.events i first.val := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider b.evaluated checked (rows := bus240) (by simp [buses]) (by decide) sent
  simp only [bus240, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [srcThm, srcIndAny, srcCtorAny, srcAliasAny, srcDefnAny, srcInd, srcCtor, srcAlias, srcDefn,
      blkFormer, blkCtor, genRec, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    exact earlierSlot_of_live layout checks live (slot := 90) (ty := 117) (rank := 134) (start := 114)
      (base := 129) (lo := 135) (arity := c 126) span (by decide) (by decide) (by decide)
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    exact earlierSlot_of_live layout checks live (slot := 97) (ty := 149) (rank := 174) (start := 131)
      (base := 161) (lo := 175) (arity := c 158) span (by decide) (by decide) (by decide)
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    exact earlierSlot_of_live layout checks live (slot := 126) (ty := 156) (rank := 181) (start := 93)
      (base := 168) (lo := 182) (arity := c 165) span (by decide) (by decide) (by decide)
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    exact earlierSlot_of_live layout checks live (slot := 90) (ty := 130) (rank := 177) (start := 114)
      (base := 172) (lo := 178) (arity := k 0) span (by decide) (by decide) (by decide)
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    exact earlierSlot_of_live layout checks live (slot := 90) (ty := 117) (rank := 143) (start := 114)
      (base := 138) (lo := 144) (arity := c 126) span (by decide) (by decide) (by decide)
  all_goals exact absurd msg.2.2.1 (by decide)

/-- Bus 243 is answered by the alias and definition rows, at any level. -/
theorem earlierSlot_of_viewDefn (layout : History.Layout key) (checks : History.MemberChecks key)
    (checked : View.checkInventory key = true)
    (span : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events) {lvl i u ty value : F}
    (sent : ((243, [block, first, lvl, i, u, ty, value]), (1 : F)) ∈ b.events) :
    EarlierSlot b.events i first.val := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider b.evaluated checked (rows := bus243) (by simp [buses]) (by decide) sent
  simp only [bus243, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [srcAlias, srcDefn, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨_, rfl, _, rfl, _, _, _⟩ := msg
  · exact earlierSlot_of_live layout checks live (slot := 90) (ty := 130) (rank := 177) (start := 114)
      (base := 172) (lo := 178) (arity := k 0) span (by decide) (by decide) (by decide)
  · exact earlierSlot_of_live layout checks live (slot := 90) (ty := 117) (rank := 143) (start := 114)
      (base := 138) (lo := 144) (arity := c 126) span (by decide) (by decide) (by decide)

/-- Bus 241 is answered by the inductive source row. -/
theorem earlierSlot_of_viewInd (layout : History.Layout key) (checks : History.MemberChecks key)
    (checked : View.checkInventory key = true)
    (span : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events) {lvl i u ty np ni all cs : F}
    (sent : ((241, [block, first, lvl, i, u, ty, np, ni, all, cs]), (1 : F)) ∈ b.events) :
    EarlierSlot b.events i first.val := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider b.evaluated checked (rows := bus241) (by simp [buses]) (by decide) sent
  obtain rfl : row = srcInd := List.mem_singleton.mp among
  simp only [srcInd, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨_, rfl, _, rfl, _⟩ := msg
  exact earlierSlot_of_live layout checks live (slot := 97) (ty := 149) (rank := 174) (start := 131)
    (base := 161) (lo := 175) (arity := c 158) span (by decide) (by decide) (by decide)

/-- Bus 242 is answered by the constructor source row. -/
theorem earlierSlot_of_viewCtor (layout : History.Layout key) (checks : History.MemberChecks key)
    (checked : View.checkInventory key = true)
    (span : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events) {lvl i u ty np nf parent : F}
    (sent : ((242, [block, first, lvl, i, u, ty, np, nf, parent]), (1 : F)) ∈ b.events) :
    EarlierSlot b.events i first.val := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider b.evaluated checked (rows := bus242) (by simp [buses]) (by decide) sent
  obtain rfl : row = srcCtor := List.mem_singleton.mp among
  simp only [srcCtor, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨_, rfl, _, rfl, _⟩ := msg
  exact earlierSlot_of_live layout checks live (slot := 126) (ty := 156) (rank := 181) (start := 93)
    (base := 168) (lo := 182) (arity := c 165) span (by decide) (by decide) (by decide)

variable {d : Decoders} {traces : List (Option Trace)} {before : Context} {p : PublicBlock}
  {w : RelaxedWitness}

/-- A constructor row of the block names a declaration of the block, which has
no type in the history. -/
theorem untyped_of_blkCtorFCtor {events : List Event} {r : Frame}
    (live : Active params events blkCtorFCtor r) (scope : Typing.BlockScope before p)
    (tables : BlockTables events d traces (cell r.cur 83) (cell r.cur 90) p w) :
    ¬HasType before (d.slot (cell r.cur 144)) := by
  rintro ⟨n, t, q, typed⟩
  obtain ⟨_, ctor, hm, hc, slot, _⟩ := tables.constructors (live.request (bus := 227)
    (message := [c 83, c 90, c 175, c 96, c 144, c 111, c 178, c 187]) (by decide))
  have mem : ctor.toConstant ∈ p.constants :=
    List.mem_append_left _ (List.mem_map_of_mem (FamilySoundness.NestedSourceEnv.ctor_entry hm hc))
  exact scope.fresh _ mem n t q (slot ▸ typed)

/-- Bus 245 is answered by the constructor source row, or by a constructor row
of the block when the slot has no type in the history. -/
theorem earlierSlot_of_viewFCtor (layout : History.Layout key) (checks : History.MemberChecks key)
    (checked : View.checkInventory key = true)
    (span : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events)
    (scope : Typing.BlockScope before p) (tables : BlockTables b.events d traces block first p w)
    {i u ty np nf : F} (sent : ((245, [block, first, i, u, ty, np, nf]), (1 : F)) ∈ b.events)
    (typed : HasType before (d.slot i)) : EarlierSlot b.events i first.val := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider b.evaluated checked (rows := bus245) (by simp [buses]) (by decide) sent
  simp only [bus245, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [srcCtorFCtor, blkCtorFCtor, srcCtor, blkCtor, member, List.map_cons, List.map_nil,
      total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, _⟩ := msg
  · exact earlierSlot_of_live layout checks live (slot := 126) (ty := 156) (rank := 181) (start := 93)
      (base := 168) (lo := 182) (arity := c 165) span (by decide) (by decide) (by decide)
  · exact absurd typed (untyped_of_blkCtorFCtor live scope tables)

/-- All source requests of a certificate at the key of its admission span. The
decoder, the traces and the block enter only through the requests on bus 245. -/
theorem sourceRanks_of_span (layout : History.Layout key) (checks : History.MemberChecks key)
    (checked : View.checkInventory key = true)
    (span : ((59, [1, block, first, finish]), (1 : F)) ∈ b.events)
    (scope : Typing.BlockScope before p) (tables : BlockTables b.events d traces block first p w) :
    SourceRanks b.events d before block first where
  types := earlierSlot_of_viewAny layout checks checked span
  definitions := earlierSlot_of_viewDefn layout checks checked span
  formers := earlierSlot_of_viewInd layout checks checked span
  constructors := earlierSlot_of_viewCtor layout checks checked span
  selected := earlierSlot_of_viewFCtor layout checks checked span scope tables

end VLean.K.Nested.Formation
