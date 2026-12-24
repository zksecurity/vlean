import Proof.K.Family.Direct.Member
import Proof.K.Family.Direct.Commitment
import Proof.K.History.Batch

/-! An active AIR 213 export row of `adm-direct` or `adm-direct-prop` admits
the nonempty inductive type that it exports, and so does the recursor's
export of the same row. The first rule is for a type in a positive sort and
the second for a proposition. A loop without a recursive constructor gives
`FamilyStep.direct`, and a loop with one gives `FamilyStep.directRecursive`.

The former's sort, the recursor's shape, the equations, the closed types,
the arities, the flags, the ranks and the distinct entries come from the row,
the rows on buses 151 and 150, and the checked stores. The premises that do
not come from them are the finished constructor loop
(`Proof.K.Family.Direct.Constructors`), the meaning of the judgments below
the declaration's last rank in the staged context, and what the names say.
See docs/rules.md §9.2. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl J0 Core Core.Families ExportCore
open Expressions hiding childDifference
open Judgment.Normal (Active)

/-- The checks of the exported key that the direct rules rely on. -/
structure Checks (key : OracleCircuit) : Prop where
  row : checkInventory key = true
  helpers : checkHelpers key = true
  apps : Judgment.Grouped.checkApps key = true
  reverse : Nested.ArrayOps.checkReverse key = true
  predicates : Levels.Predicates.checkInventory key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  spans : Spans.checkInventory key = true
  publicNames : Slot.PublicNames.checkInventory key = true
  privacy : Privacy.checkInventory key = true
  slots : Slot.checkInventory key = true
  judgments : Judgment.Inventory key

/-- The checks that are not part of the history's layout. -/
def checkAll (key : OracleCircuit) : Bool :=
  checkInventory key && checkHelpers key && Judgment.Grouped.checkApps key &&
    Nested.ArrayOps.checkReverse key && Levels.Predicates.checkInventory key &&
    Nested.HeaderRest.checkLevelParams key && Spans.checkInventory key &&
    Slot.PublicNames.checkInventory key

theorem Checks.of_layout {key : OracleCircuit} (layout : History.Layout key)
    (checked : checkAll key = true) : Checks key := by
  simp only [checkAll, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨row, helpers⟩, apps⟩, reverse⟩, predicates⟩, levelParams⟩, spans⟩, names⟩ := checked
  exact ⟨row, helpers, apps, reverse, predicates, levelParams, spans, names, layout.privacy,
    layout.points.slots, layout.judgments⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {t : Kind} {route : Route} {a : Air} {r : Frame} {Γ : Context} {log : Log}
  {arena : Nat → Vector F 8} {slot : Digest → Nat} {name : Digest → ConLeche.Name}
  {roles : Roles} {annotations : Nat → Option Nat} {cs : List Record} {minors : List VLean.Expr}

/-- The finished loop of the row, in the context of the declaration: the
fixed columns of the block are known and none of its types is. -/
abbrev Finished (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (events : List Event) (log : Log) (slot : Digest → Nat) (name : Digest → ConLeche.Name)
    (roles : Roles) (annotations : Nat → Option Nat) (Γ : Context) (t : Kind) (r : Frame)
    (cs : List Record) (minors : List VLean.Expr) : Prop :=
  let d := Judgment.decoder key params events slot traces
  Loop annotations (withColumns Γ (block d traces name t r cs) roles) d traces events log
    (site t r) cs minors

/-- The judgments below the declaration's last rank, in the staged context. -/
abbrev StagedBelow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (slot : Digest → Nat)
    (name : Digest → ConLeche.Name) (roles : Roles) (Γ : Context) (t : Kind) (r : Frame)
    (cs : List Record) : Prop :=
  let d := Judgment.decoder key params events slot traces
  Point.Below key params pvs traces events (d.reading traces)
    (staged roles Γ (block d traces name t r cs)) (cell r.cur 97).val

/-- The slot table has every entry of the block, and the address of an entry
opens to a header with its role. -/
theorem items_read (h : Active params events (rule t) r) (hashes : Commitment log r)
    {Δ : Context} {d : Decoders}
    (loop : Loop annotations Δ d traces events log (site t r) cs minors) :
    ∀ x ∈ items r cs, x.Read events log := by
  have slots := slots_of_active h
  intro x mem
  simp only [items, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.mem_map] at mem
  rcases mem with rfl | ⟨⟨x, j⟩, found, rfl⟩ | rfl
  · exact ⟨⟨L.cols r.cur 9 23, slots.former, rfl, rfl⟩, slots.formerPublic, hashes.former⟩
  · have atRecord := List.mem_zipIdx_iff_getElem?.mp found
    have lt := (List.getElem?_eq_some_iff.mp atRecord).1
    have step := loop.step j x _ atRecord (List.getElem?_eq_getElem (loop.minorCount ▸ lt))
    obtain ⟨ordinal, payload, value, opened⟩ := step.address
    have same : ordinal = Fin.ofNat _ j := by
      rw [← value]
      exact Fin.ext (Nat.mod_eq_of_lt ordinal.isLt).symm
    refine ⟨⟨_, step.slot, ?_, ?_⟩, step.isPublic, ⟨payload, same ▸ opened⟩⟩
    · simp [step.nameWidth]
    · simp [step.nameWidth]
  · exact ⟨⟨L.cols r.cur 49 23, slots.recursor, rfl, rfl⟩, slots.recursorPublic, hashes.recursor⟩

private theorem map_zipIdx {α β : Type} (f : α → β) (xs : List α) :
    xs.zipIdx.map (fun x => f x.1) = xs.map f := by
  rw [show (fun x : α × Nat => f x.1) = f ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

theorem entry_indices : (block (Judgment.decoder key params events slot traces) traces name t r
    cs).entries.map (·.constant.index) =
      (items r cs).map fun x => slot (Address.read traces x.id) := by
  rw [entries_eq]
  simp only [items, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, List.cons_append]
  rw [map_zipIdx (fun x : Constructor => x.index), map_zipIdx (fun x : Record =>
    slot (Address.read traces x.id)), List.map_map]
  rfl

theorem entry_names {d : Decoders} : (block d traces name t r cs).entries.map (·.constant.name) =
    (items r cs).map fun x => name x.name := by
  rw [entries_eq]
  simp only [items, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, List.cons_append]
  rw [map_zipIdx (fun x : Constructor => x.name), map_zipIdx (fun x : Record => name x.name),
    List.map_map]
  rfl

end VLean.K.Family.Direct

namespace VLean.K.ExportCore.ActiveRow
open Swirl J0 Core Core.Families Family.Direct
open Expressions hiding childDifference
open EndToEnd.Encoder (ReadsName nameAt)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {t : Kind} {route : Route} {a : Air} {r : Frame} {Γ : Context} {log : Log}
  {arena : Nat → Vector F 8} {slot : Digest → Nat} {name : Digest → ConLeche.Name}
  {roles : Roles} {annotations : Nat → Option Nat} {cs : List Record} {minors : List VLean.Expr}

/-- The row's block is admitted, given its finished loop. The premise `named`
relates the names of the two members, and `apart` says that `name` tells the
name digests of public slots apart. -/
theorem direct_step (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute t route) (replay : SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events) (distinct : Function.Injective slot)
    (named : name (rowDigest r 56) = .str (name (rowDigest r 16)) "rec")
    (apart : Set.InjOn name {x | PublicName events x})
    (loop : Finished key params traces events log slot name roles annotations Γ t r cs minors)
    (below : StagedBelow key params pvs traces events slot name roles Γ t r cs) :
    let b := block (Judgment.decoder key params events slot traces) traces name t r cs
    FamilyStep roles annotations Γ b (published roles Γ b) := by
  intro b
  let d := Judgment.decoder key params events slot traces
  have inv := checks.judgments
  have rows := (Bool.and_eq_true_iff.mp checks.row).1
  have equations := (Bool.and_eq_true_iff.mp checks.row).2
  have active := active_of_row rows batch.bounds member provider own
  have agrees : d.Agrees traces events := Arrays.agrees batch inv.levels inv.arrays d
  have store : Judgment.Application.Store key params pvs heights traces events d :=
    ⟨batch, inv.expressions, inv.arrays, agrees⟩
  have ops : Operations d traces events :=
    operations_of_batch inv checks.helpers checks.apps checks.reverse batch slot
  have routing := Judgment.Routing.of_batch batch inv.judgments inv.ranks
  have ranks := ranks_of_active checks.spans batch routing active
  have read := items_read active (commitment_of_active replay compress active) loop
  have small := (count_eq store active loop).2
  have indexNames : (b.entries.map (·.constant.index)).Nodup := by
    rw [entry_indices]
    exact ids_nodup batch good small read distinct
  have declNames : (b.entries.map (·.constant.name)).Nodup := by
    rw [entry_names]
    exact names_nodup batch checks.privacy checks.publicNames good small read apart
  have types := types_closed (name := name) checks.slots batch store active
    (levels_read batch inv.arrays inv.levels checks.levelParams active).2 loop
  cases recursive : cs.any (·.form.isRecursive) with
  | false =>
    exact .direct _ (direct_member batch store rfl rfl inv.levels checks.predicates checks.levelParams
      equations ops routing ranks active loop below recursive) indexNames declNames named types
  | true =>
    exact .directRecursive _ (direct_recursive_member batch store rfl rfl inv.levels
      checks.predicates checks.levelParams equations ops routing ranks active loop below recursive)
      indexNames declNames named types

/-- The same from the premise on the loop's one request: some constructors
finish the loop, and the block over them is admitted. -/
theorem direct_admission (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute t route) (replay : SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events) (distinct : Function.Injective slot)
    (named : name (rowDigest r 56) = .str (name (rowDigest r 16)) "rec")
    (apart : Set.InjOn name {x | PublicName events x})
    (loop :
      let d := Judgment.decoder key params events slot traces
      ReadsLoop annotations (fun cs => withColumns Γ (block d traces name t r cs) roles) d traces
        events log (site t r))
    (below : ∀ cs minors,
      Finished key params traces events log slot name roles annotations Γ t r cs minors →
      StagedBelow key params pvs traces events slot name roles Γ t r cs) :
    ∃ cs minors, Finished key params traces events log slot name roles annotations Γ t r cs minors ∧
      let b := block (Judgment.decoder key params events slot traces) traces name t r cs
      FamilyStep roles annotations Γ b (published roles Γ b) := by
  have active := active_of_row (Bool.and_eq_true_iff.mp checks.row).1 batch.bounds member provider own
  obtain ⟨cs, minors, finished⟩ := loop (requested_of_active active)
  exact ⟨cs, minors, finished, direct_step checks batch member provider own replay good compress
    distinct named apart finished (below cs minors finished)⟩

/-- With the names read back from the hash log, the premise on the former is
that its name digest denotes a name. -/
theorem direct_admission_named (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (provider : ActiveRow route a params r out events)
    (own : IsRoute t route) (replay : SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events) (distinct : Function.Injective slot)
    (named : ∃ n, ReadsName log (rowDigest r 16) n)
    (apart : Set.InjOn (nameAt log) {x | PublicName events x})
    (loop :
      let d := Judgment.decoder key params events slot traces
      ReadsLoop annotations (fun cs => withColumns Γ (block d traces (nameAt log) t r cs) roles) d
        traces events log (site t r))
    (below : ∀ cs minors,
      Finished key params traces events log slot (nameAt log) roles annotations Γ t r cs minors →
      StagedBelow key params pvs traces events slot (nameAt log) roles Γ t r cs) :
    ∃ cs minors,
      Finished key params traces events log slot (nameAt log) roles annotations Γ t r cs minors ∧
      let b := block (Judgment.decoder key params events slot traces) traces (nameAt log) t r cs
      FamilyStep roles annotations Γ b (published roles Γ b) :=
  direct_admission checks batch member provider own replay good compress distinct
    ((commitment_of_active replay compress (active_of_row (Bool.and_eq_true_iff.mp checks.row).1
      batch.bounds member provider own)).nameAt good named) apart loop below

end VLean.K.ExportCore.ActiveRow

#print axioms VLean.K.ExportCore.ActiveRow.direct_step
#print axioms VLean.K.ExportCore.ActiveRow.direct_admission
#print axioms VLean.K.ExportCore.ActiveRow.direct_admission_named
