import Proof.K.Family.Location.Block
import Proof.K.Family.Location.Names
import Proof.K.Family.Location.Exports
import Proof.K.Family.Empty.History
import Proof.K.History.Ordered
import Proof.K.Nested.Formation.Distinct.History

/-! The decoded ordinary block in an admission history.

The local reader of a batch composes the shared assignment with the addresses
of the slots, and the block takes its names from the same assignment. The rows
of a seal then give distinct indices and names, the address evidence that the
history records, the recursor names, and the declaration of each export of the
block once the history contains it. The proofs do not use `Batch.FamilyIds`,
and no statement assumes that a judgment of a row is true.

`declared_of_package` is the use in `Batch.StepAt`: an export of AIR 212 needs
the block of one seal, whose rank is at most the rank of the need. The step
that admits this block is not proved here. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions Core.Admission
open Family Family.Location
open Nested.Formation.Names (SlotName Extends)
open EndToEnd.Encoder (ReadsName nameAt)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log) (ids : Assignment)
  {r : Frame} {j : Nat} {es : List Seal.Entry} {ds : List Declaration} {Γ : Core.Families.Context}
  {name : Digest → ConLeche.Name}

/-- The checks of the exported key that these theorems need beside `Layout`. -/
structure LocationChecks (key : OracleCircuit) : Prop where
  seal_ : Seal.checkInventory key = true
  names : checkNames key = true

private theorem interfaces (layout : Layout key) : GroupedExport.checkInterfaces key = true := by
  have checked := layout.groupedExports
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.1.1.1

/-- The block of the seal `r` with the rows `es`, read by the local reader of
the batch and named by the shared assignment. -/
noncomputable abbrev familyBlock (r : Frame) (es : List Seal.Entry) : Core.Families.Block :=
  Decoded.block (b.localReader ids) b.w.traces ids.name r es

/-- The assignment names each entry of the block at its own index. -/
theorem family_labels : ∀ x ∈ (b.familyBlock ids r es).entries, ids.name x.constant.index = x.constant.name := by
  have named : ∀ m ∈ (b.familyBlock ids r es).members, ids.name m.former.index = m.former.name ∧
      ids.name m.recursor.index = m.recursor.name ∧ ∀ x ∈ m.ctors, ids.name x.index = x.name := by
    intro m mem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    refine ⟨rfl, rfl, fun x inside => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
    rfl
  have member {m : Core.Families.Member} {i : Nat} (h : (m, i) ∈ (b.familyBlock ids r es).members.zipIdx) :=
    named m (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))
  intro x mem
  simp only [Core.Families.Block.entries, Core.Families.Block.formers, Core.Families.Block.constructors,
    Core.Families.Block.recursors, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists] at mem
  rcases mem with (⟨m, i, inside, rfl⟩ | ⟨m, i, inside, z, n, within, rfl⟩) | ⟨m, i, inside, rfl⟩
  · exact (member inside).1
  · exact (member inside).2.2 z (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp within))
  · exact (member inside).2.1

section Rows
variable (layout : Layout key) (setup : Setup params log)
  (rows : Seal.Rows key params b.w.publicValues b.w.traces b.events r es)
include layout setup rows

/-- The entries of the block have distinct indices. -/
theorem family_indices : ((b.familyBlock ids r es).entries.map (·.constant.index)).Nodup := by
  obtain ⟨_, replay⟩ := setup.replay
  exact indices_nodup b.evaluated (interfaces layout) layout.grouped replay
    b.logged rows setup.good ids.distinct (b.local_addresses ids) ids.name

/-- The entries of the block have distinct names. -/
theorem family_names : ((b.familyBlock ids r es).entries.map (·.constant.name)).Nodup := by
  have names := List.Nodup.map ids.labels (b.family_indices ids layout setup rows)
  have same : (((b.familyBlock ids r es).entries.map (·.constant.index)).map ids.name) =
      (b.familyBlock ids r es).entries.map (·.constant.name) := by
    rw [List.map_map]
    exact List.map_congr_left fun x mem => b.family_labels ids x mem
  exact same ▸ names

/-- The entries of the block have package addresses of their roles. -/
theorem family_bound : Point.BoundDeclaration log (Judgment.references log ids.slot)
    (.family (b.familyBlock ids r es)) := by
  obtain ⟨_, replay⟩ := setup.replay
  exact bound_of_rows (refs := Judgment.references log ids.slot) b.evaluated
    (interfaces layout) layout.grouped replay b.logged rows
    (b.local_addresses ids) ids.name

/-- The recorded history with the block. -/
theorem family_recorded (ok : Admitted ids log ds Γ) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name (.family (b.familyBlock ids r es) :: ds) :=
  ok.family_recorded (b.family_labels ids) (b.family_bound ids layout setup rows)

omit layout in
/-- Each recursor of the block has the name of its type, extended by `rec`. -/
theorem family_recursor_names (checks : LocationChecks key)
    (suffixes : ∀ e ∈ es, ∀ {g}, SlotName b.events (cell e.row.2.cur 29) g → Extends log name g)
    (labeled : Labels b.events (b.localReader ids) es name ids.name) :
    ∀ m ∈ (b.familyBlock ids r es).members, m.recursor.name = .str m.former.name "rec" := by
  obtain ⟨_, replay⟩ := setup.replay
  exact recursor_names b.evaluated checks.names replay b.logged rows suffixes labeled

omit layout in
/-- The same for the names that the digests denote. -/
theorem family_recursor_names_of_named (checks : LocationChecks key)
    (named : ∀ e ∈ es, ∀ {g}, SlotName b.events (cell e.row.2.cur 29) g → ∃ n, ReadsName log g n)
    (labeled : Labels b.events (b.localReader ids) es (nameAt log) ids.name) :
    ∀ m ∈ (b.familyBlock ids r es).members, m.recursor.name = .str m.former.name "rec" := by
  obtain ⟨_, replay⟩ := setup.replay
  exact recursor_names_of_named b.evaluated checks.names replay b.logged setup.good rows named labeled

end Rows

/-! ### The exports -/

section Exports
variable (layout : Layout key) (setup : Setup params log) (checks : LocationChecks key)
include layout setup checks

/-- Each seal has a block. -/
theorem family_block (row : Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group j r) :
    ∃ es, Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es :=
  have facts := b.store ids layout setup
  Seal.block_of_seal ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
    checks.seal_ layout.judgments.get layout.judgments.levels facts.levels row

/-- **The declaration of a package of AIR 212.** One seal has the block of the
export, and its rank is at most the rank of each need. A history that contains
the decoded block of this seal declares the export. -/
theorem declared_of_package (x : Package b) (air : x.route.air = 212) :
    ∃ j r, Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group j r ∧
      (∀ {n}, x.Needed n → (cell r.cur 90).val ≤ n) ∧
      ∀ {es ds}, Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es →
        Declaration.family (b.familyBlock ids r es) ∈ ds → x.Seen ids ds := by
  have facts := b.store ids layout setup
  have store : Judgment.Application.Store key params b.w.publicValues _ b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
  obtain ⟨value, hasValue, ax, last, tail, shape⟩ :=
    record_of_export b.evaluated checks.seal_ x.member x.active air x.read
  have read := x.read
  rw [shape] at read
  obtain ⟨j, r, row, rank, _⟩ := seal_of_export store facts.levels layout.judgments.get layout.judgments.levels
    checks.seal_ x.member x.active air read
  refine ⟨j, r, row, fun need => ?_, fun sealed issued => ?_⟩
  · cases need with
    | source record =>
      have same := shape.symm.trans record
      simp only [List.cons.injEq] at same
      exact le_of_eq (congrArg Fin.val (rank.symm.trans same.2.2.2.1))
    | exported => exact le_of_lt (row.active.natBound (col := 90) (by decide))
  · exact declared_of_export store facts.levels layout.judgments.get layout.judgments.levels checks.seal_
      (interfaces layout) (b.local_addresses ids) x.member x.active air read row
      rank sealed issued

/-- Every package of AIR 212 up to a rank is declared by a history that
contains the block of each seal up to this rank. -/
theorem family_covered {n : Nat}
    (issued : ∀ {j r}, Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group j r →
      (cell r.cur 90).val ≤ n →
      ∃ es, Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es ∧
        Declaration.family (b.familyBlock ids r es) ∈ ds)
    (x : Package b) (air : x.route.air = 212) (need : x.Needed n) : x.Seen ids ds := by
  obtain ⟨j, r, row, below, seen⟩ := b.declared_of_package ids layout setup checks x air
  obtain ⟨_, sealed, listed⟩ := issued row (below need)
  exact seen sealed listed

end Exports

end VLean.K.History.Batch

#print axioms VLean.K.Family.Location.former_located
#print axioms VLean.K.Family.Location.recursor_located
#print axioms VLean.K.Family.Location.ctor_located
#print axioms VLean.K.Family.Location.indices_nodup
#print axioms VLean.K.Family.Location.bound_of_rows
#print axioms VLean.K.Family.Location.names_of_member
#print axioms VLean.K.Family.Location.recursor_names
#print axioms VLean.K.Family.Location.recursor_names_of_named
#print axioms VLean.K.Family.Location.labels_of_slots
#print axioms VLean.K.Family.Location.ctor_listed_of_active
#print axioms VLean.K.Family.Location.slot_of_export
#print axioms VLean.K.Family.Location.declared_of_slot
#print axioms VLean.K.Family.Location.declared_of_export
#print axioms VLean.K.History.Batch.family_labels
#print axioms VLean.K.History.Batch.family_indices
#print axioms VLean.K.History.Batch.family_names
#print axioms VLean.K.History.Batch.family_bound
#print axioms VLean.K.History.Batch.family_recorded
#print axioms VLean.K.History.Batch.family_recursor_names
#print axioms VLean.K.History.Batch.family_recursor_names_of_named
#print axioms VLean.K.History.Batch.family_block
#print axioms VLean.K.History.Batch.declared_of_package
#print axioms VLean.K.History.Batch.family_covered
