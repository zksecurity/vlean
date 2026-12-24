import Proof.K.Nested.Formation.Sources.Choice
import Proof.K.Nested.RootWalk.View

/-! The source list of a certificate. One list, chosen from the declaration
history before any batch, key or block, answers all the source requests of a
nested certificate.

The clauses on definitions, formers and constructors hold for every request.
Coverage of the type requests needs that the requested slot has a type in the
history, since a source list has entries at typed slots only. This is the
only fact read from the circuit: each level-zero `NpViewAny` provider reads the
stored type of its slot. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl Expressions Core Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open TermAdmission (HasType)
open View

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {block first : F} {ds : List Declaration}

/-- The four premises of `Formation.Earlier` on the source list. -/
structure SourcesSelected (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) {before : Context} {groups : List SourceGroup} (src : Sources before groups) :
    Prop where
  requests : Typing.SourceRequests events d traces block first src
  formers : Select.Materialized events d traces block first src
  constructors : RootWalk.MaterializedCtors events d traces block first src
  selected : ∀ {i u ty np nf : F}, Infer.Unit events 245 [block, first, i, u, ty, np, nf] →
    ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries

/-- The level-zero type requests of a certificate are at slots of the history. -/
def RequestsTyped (events : List Event) (d : Decoders) (before : Context) (block first : F) : Prop :=
  ∀ {i u ty : F}, ((240, [block, first, 0, i, u, ty]), (1 : F)) ∈ events → HasType before (d.slot i)

/-- For a covering list, source selection is exactly that the requested slots
have types in the history. No list covers a request at another slot. -/
theorem sourceSelection_iff (cover : Sources.Covers src) :
    View.SourceSelection events d block first src ↔ RequestsTyped events d before block first := by
  constructor
  · intro selection i u ty sent
    obtain ⟨e, mem, slot⟩ := selection.covered sent
    obtain ⟨q, typed⟩ := Sources.valid_typed (src.valid e mem)
    exact slot ▸ ⟨_, _, q, typed⟩
  · intro typed
    exact ⟨fun sent => cover.typed (typed sent), cover.typeUnique⟩

/-- A covering list answers every definition request. -/
theorem definitions_of_covers (cover : Sources.Covers src) {i u : Nat} {ty value : VLean.Expr}
    (decoded : View.SourceDefinition before groups i u ty value) :
    (SourceEntry.definition i u ty value).record ∈ src.environment.consts := by
  rcases decoded with ⟨target, sort, rfl, rfl, rfl, valid⟩ | valid
  · exact cover.record (e := .alias i target sort) valid trivial
  · exact cover.record valid trivial

/-- The four premises, at every batch, decoder and key with typed requests. -/
theorem selected_of_covers (cover : Sources.Covers src)
    (typed : RequestsTyped events d before block first) :
    SourcesSelected events d traces block first src where
  requests := ⟨(sourceSelection_iff cover).mpr typed, fun _ decoded => definitions_of_covers cover decoded⟩
  formers _ _ _ entry _ _ _ _ := cover.record entry.1 trivial
  constructors _ _ _ _ _ entry _ _ := cover.record entry.1 trivial
  selected _ _ _ _ _ entry := cover.family entry.1 trivial

/-- One source list of an admitted history supplies the four premises at every
batch, decoder and certificate key whose level-zero type requests are at slots
of the history. -/
theorem sources_selected (h : Admits ds before) :
    ∃ src : Sources before (sourceGroups ds), Sources.Covers src ∧
      ∀ {events : List Event} {d : Decoders} (traces : List (Option Trace)) {block first : F},
        RequestsTyped events d before block first → SourcesSelected events d traces block first src := by
  obtain ⟨src, cover⟩ := Sources.sources_of_admits h
  exact ⟨src, cover, fun _ => selected_of_covers cover⟩

/-- Every provider of a level-zero type request reads a type of the history. -/
theorem requestsTyped_of_history (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true)
    (history : View.Prefix key params pvs traces events d before first.val) :
    RequestsTyped events d before block first := by
  intro i u ty sent
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus240) (by simp [buses]) (by decide) sent
  simp only [bus240, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [srcThm, srcIndAny, srcCtorAny, srcAliasAny, srcDefnAny, srcInd, srcCtor, srcAlias, srcDefn,
      blkFormer, blkCtor, genRec, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    have same : cell r.cur 129 = cell r.cur 114 := live.column (col := 129) (rhs := c 114) (by decide)
    exact ⟨_, _, _, (constType_of_live store live (first := 129) (same.symm ▸ history)
      (slot := 90) (ty := 117) (rank := 134) (lo := 135) (arity := c 126)
      (by decide) (by decide) (by decide)).2⟩
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    have same : cell r.cur 161 = cell r.cur 131 := live.column (col := 161) (rhs := c 131) (by decide)
    exact ⟨_, _, _, (constType_of_live store live (first := 161) (same.symm ▸ history)
      (slot := 97) (ty := 149) (rank := 174) (lo := 175) (arity := c 158)
      (by decide) (by decide) (by decide)).2⟩
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    have same : cell r.cur 168 = cell r.cur 93 := live.column (col := 168) (rhs := c 93) (by decide)
    exact ⟨_, _, _, (constType_of_live store live (first := 168) (same.symm ▸ history)
      (slot := 126) (ty := 156) (rank := 181) (lo := 182) (arity := c 165)
      (by decide) (by decide) (by decide)).2⟩
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    have same : cell r.cur 172 = cell r.cur 114 := live.column (col := 172) (rhs := c 114) (by decide)
    exact ⟨_, _, _, (constType_of_live store live (first := 172) (same.symm ▸ history)
      (slot := 90) (ty := 130) (rank := 177) (lo := 178) (arity := k 0)
      (by decide) (by decide) (by decide)).2⟩
  · obtain ⟨_, rfl, _, rfl, _, _⟩ := msg
    have same : cell r.cur 138 = cell r.cur 114 := live.column (col := 138) (rhs := c 114) (by decide)
    exact ⟨_, _, _, (constType_of_live store live (first := 138) (same.symm ▸ history)
      (slot := 90) (ty := 117) (rank := 143) (lo := 144) (arity := c 126)
      (by decide) (by decide) (by decide)).2⟩
  all_goals exact absurd msg.2.2.1 (by decide)

/-- The source list of an admitted history supplies the four premises at every
key of a checked batch at which the history interprets the earlier rows. -/
theorem sources_of_history (h : Admits ds before) :
    ∃ src : Sources before (sourceGroups ds), Sources.Covers src ∧
      ∀ {key : OracleCircuit} {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
        {traces : List (Option Trace)} {events : List Event} {d : Decoders} {block first : F},
        Store key params pvs heights traces events d → View.checkInventory key = true →
        View.Prefix key params pvs traces events d before first.val →
        SourcesSelected events d traces block first src := by
  obtain ⟨src, cover⟩ := Sources.sources_of_admits h
  exact ⟨src, cover, fun store checked history =>
    selected_of_covers cover (requestsTyped_of_history store checked history)⟩

/-- The premises on the history in `Typing.BatchFacts`, without its source
requests, interpret the rows before a certificate. -/
theorem history_of_batch {refs : Expressions.References} {log : J0.Log} {arena : Nat → Vector F 8}
    (inv : Judgment.Inventory key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (imports : ImportsBacked log (Judgment.EntryMeaning before refs log) events)
    (types : Judgment.LocalTypes key params pvs traces events d before log first.val)
    (below : Point.Below key params pvs traces events (d.reading traces) before first.val) :
    View.Prefix key params pvs traces events d before first.val where
  ranks := (Bool.and_eq_true_iff.mp inv.delta).2
  types := Judgment.readsConstType_of_local inv.declarations batch replay compress good imports
    store.external store.slots types
  below := below

/-- The source list of an admitted history supplies the four premises at every
certificate of a checked batch, from the other history premises of
`Typing.BatchFacts`. -/
theorem sources_of_batch (h : Admits ds before) :
    ∃ src : Sources before (sourceGroups ds), Sources.Covers src ∧
      ∀ {key : OracleCircuit} {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
        {traces : List (Option Trace)} {events : List Event} {d : Decoders} {block first : F}
        {refs : Expressions.References} {log : J0.Log} {arena : Nat → Vector F 8},
        Judgment.Inventory key → View.checkInventory key = true →
        Batch key params pvs heights traces events → ExportCore.SetupReplay arena params log →
        UnitCompressLogged log events → ¬J0.Bad log → Judgment.StoreFacts d refs log traces events →
        ImportsBacked log (Judgment.EntryMeaning before refs log) events →
        Judgment.LocalTypes key params pvs traces events d before log first.val →
        Point.Below key params pvs traces events (d.reading traces) before first.val →
        SourcesSelected events d traces block first src := by
  obtain ⟨src, cover, supplied⟩ := sources_of_history h
  exact ⟨src, cover, fun inv checked batch replay compress good store imports types below =>
    supplied ⟨batch, inv.expressions, inv.arrays, store.agrees⟩ checked
      (history_of_batch inv batch replay compress good store imports types below)⟩

end VLean.K.Nested.Formation
