import Proof.K.Family.Empty.Block
import Proof.K.Slot.PointNames.Local
import Proof.K.History.Members

/-! An active AIR 213 export row of the empty rule admits the inductive type
without constructors that it exports, and so does the recursor's export of
the same row. The type, the recursor's shape, the closed types, the arities,
the names and the ranks come from the row and the checked stores. The
remaining premises are the meaning of the one judgment that the row requests
and the name denoted by the former's name digest. See docs/rules.md §9.1. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl J0 Core Core.Families Core.Admission Expressions ExportCore
open JudgmentRouting (HasProvider)

/-- The checks of the exported key that the empty rule relies on. -/
structure Checks (key : OracleCircuit) : Prop where
  row : checkInventory key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  spans : Spans.checkInventory key = true
  privacy : Privacy.checkInventory key = true
  slots : Slot.checkInventory key = true
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true

/-- The history's layout has all but the three checks of this rule. -/
theorem Checks.of_layout {key : OracleCircuit} (layout : History.Layout key)
    (row : checkInventory key = true) (levelParams : Nested.HeaderRest.checkLevelParams key = true)
    (spans : Spans.checkInventory key = true) : Checks key :=
  ⟨row, levelParams, spans, layout.privacy, layout.points.slots, layout.judgments.expressions,
    layout.judgments.levels, layout.judgments.arrays, layout.judgments.judgments, layout.judgments.ranks⟩

/-- The staged context of the check on the recursor's type: the fixed
columns of the block and the types of both entries. -/
abbrev staged (roles : Roles) (Γ : Context) (b : Block) : Context :=
  withTypes (withColumns Γ b roles) b roles b.entries

/-- The meaning, in the staged context, of the row's one judgment request.
It is used only at a matched provider of smaller rank. -/
def ReadsFormation (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Δ : Context)
    (r : Frame) : Prop :=
  HasProvider key params pvs traces events 18 [cell r.cur 38, cell r.cur 59, cell r.cur 132] →
    (cell r.cur 132).val < (lastRank r).val →
    Check Δ.1 Δ.2 (readExpr d traces (cell r.cur 38)) (readExpr d traces (cell r.cur 59))

/-- The induction hypothesis of the judgments gives this meaning. -/
theorem ReadsFormation.of_below {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event} {d : Decoders} {Δ : Context} {r : Frame}
    (ih : Point.Below key params pvs traces events (d.reading traces) Δ (lastRank r).val) :
    ReadsFormation key params pvs traces events d Δ r :=
  fun matched before => ih.check before matched

end VLean.K.Family.Empty

namespace VLean.K.ExportCore.ActiveRow
open Swirl J0 Core Core.Families Core.Admission Expressions Family.Empty
open EndToEnd.Encoder (ReadsName nameAt)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {route : Route} {a : Air} {r : Frame} {Γ : Context} {log : Log} {arena : Nat → Vector F 8}
  {slot : Digest → Nat} {name : Digest → ConLeche.Name} {roles : Roles}

/-- The row's block satisfies the empty rule in any context whose staged
extension interprets the row's `Check` request. -/
theorem empty_member (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute route) (formation :
      let d := Judgment.decoder key params events slot traces
      ReadsFormation key params pvs traces events d
        (staged roles Γ (block d traces name r)) r) :
    let d := Judgment.decoder key params events slot traces
    EmptyMember roles (withColumns Γ (block d traces name r) roles) (block d traces name r)
      (Family.Empty.member d traces name r) := by
  intro d
  have active := active_of_row checks.row batch.bounds member provider own
  have agrees : d.Agrees traces events := Arrays.agrees batch checks.levels checks.arrays d
  have store : Judgment.Application.Store key params pvs heights traces events d :=
    ⟨batch, checks.expressions, checks.arrays, agrees⟩
  have ranks := ranks_of_active checks.spans batch
    (Judgment.Routing.of_batch batch checks.judgments checks.ranks) active
  exact {
    single := rfl
    noParams := rfl
    noIndices := rfl
    noConstructors := rfl
    nonrecursive := rfl
    large := rfl
    noK := rfl
    formerSort := ⟨_, former_sort store active⟩
    shape := recursor_shape batch store rfl rfl checks.levels checks.levelParams active
    formed := ⟨_, recursor_sort store active ▸ formation ranks.check ranks.checkBefore⟩ }

/-- The row's block is admitted. `name` gives a name to each digest, and the
premise `named` relates the names of the two members. -/
theorem empty_step {annotations : Nat → Option Nat} (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute route) (replay : SetupReplay arena params log) (good : ¬Bad log)
    (functional : Functional log) (compress : UnitCompressLogged log events)
    (distinct : Function.Injective slot)
    (named : name (rowDigest r 43) = .str (name (rowDigest r 16)) "rec")
    (formation :
      let d := Judgment.decoder key params events slot traces
      ReadsFormation key params pvs traces events d
        (staged roles Γ (block d traces name r)) r) :
    let b := block (Judgment.decoder key params events slot traces) traces name r
    FamilyStep roles annotations Γ b (published roles Γ b) := by
  intro b
  let d := Judgment.decoder key params events slot traces
  have active := active_of_row checks.row batch.bounds member provider own
  have agrees : d.Agrees traces events := Arrays.agrees batch checks.levels checks.arrays d
  have store : Judgment.Application.Store key params pvs heights traces events d :=
    ⟨batch, checks.expressions, checks.arrays, agrees⟩
  have hashes := commitment_of_active replay functional compress batch checks.privacy active
  have arity := (major_read (name := name) batch store rfl checks.levels checks.levelParams active).2
  refine .empty (Family.Empty.member d traces name r)
    (empty_member checks batch member provider own formation) ?_ ?_ named
    (types_closed checks.slots batch store active arity)
  · have ne := slots_ne (slot := slot) (key := key) (params := params) batch active hashes good distinct
    simpa [b, entries_eq, Family.Empty.member] using ne
  · have ne : name (Point.digest r 16) ≠ name (Point.digest r 43) :=
      fun same => name_ne _ "rec" (same.trans named)
    simpa [b, entries_eq, Family.Empty.member] using ne

/-- With the names read back from the hash log, the only premise about names
is that the former's name digest denotes one. -/
theorem empty_step_named {annotations : Nat → Option Nat} (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute route) (replay : SetupReplay arena params log) (good : ¬Bad log)
    (functional : Functional log) (compress : UnitCompressLogged log events)
    (distinct : Function.Injective slot)
    (named : ∃ n, ReadsName log (rowDigest r 16) n)
    (formation :
      let d := Judgment.decoder key params events slot traces
      ReadsFormation key params pvs traces events d
        (staged roles Γ (block d traces (nameAt log) r)) r) :
    let b := block (Judgment.decoder key params events slot traces) traces (nameAt log) r
    FamilyStep roles annotations Γ b (published roles Γ b) :=
  empty_step checks batch member provider own replay good functional compress distinct
    ((commitment_of_active replay functional compress batch checks.privacy
      (active_of_row checks.row batch.bounds member provider own)).nameAt good named) formation

end VLean.K.ExportCore.ActiveRow

namespace VLean.K.Family.Empty
open Swirl J0 Core Core.Families Expressions ExportCore

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {Γ : Context} {d : Decoders} {name : Digest → ConLeche.Name} {roles : Roles}

/-- The facts in the records that the row provides on buses 24, 84 and 81.
The multiplicity of its `RecK` record is zero (`no_recK`). -/
structure Publications (Δ : Context) (d : Decoders) (traces : List (Option Trace)) (r : Frame) :
    Prop where
  formerType : Δ.1.constType (d.slot (cell r.cur 8)) (cell r.cur 10).val
    (readExpr d traces (cell r.cur 11)) (lastRank r).val
  recursorType : Δ.1.constType (d.slot (cell r.cur 35)) (cell r.cur 37).val
    (readExpr d traces (cell r.cur 38)) (lastRank r).val
  indData : Δ.2.indData (d.slot (cell r.cur 8)) 0 0 0 0
  recData : Δ.1.recData (d.slot (cell r.cur 35)) 1 0 (lastRank r).val

/-- The published context has all of them. -/
theorem published_records (h : Judgment.Normal.Active params events rule r)
    (bound : (cell r.cur 10).val < 2 ^ 28) :
    Publications (published roles Γ (block d traces name r)) d traces r where
  formerType := .inr ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩
  recursorType := .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl,
    (recursor_arity h bound).symm, rfl⟩
  indData := .inr ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl, rfl⟩
  recData := .inr ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩

end VLean.K.Family.Empty

#print axioms VLean.K.ExportCore.ActiveRow.empty_member
#print axioms VLean.K.ExportCore.ActiveRow.empty_step
#print axioms VLean.K.ExportCore.ActiveRow.empty_step_named
