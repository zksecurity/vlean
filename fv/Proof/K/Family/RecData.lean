import Proof.K.Family.RecData.Installed
import Proof.K.Family.RecData.Producer
import Proof.K.History.Available

/-! RecData and RecK messages in the admitted history. A message below a cut
names a slot that already has a published type. At rank zero the values are
those of the interface of an earlier entry, and so those of the block that
the producer of the entry publishes. At another rank they are those of the
block of this batch that publishes the recursor. When the history contains
the block, its context has the requested fact.

The hypotheses are those of `slot_published`, the inventories of this
directory, and, for the last step, the presence of the block in the history. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open Family (RecData.checkInventory RecData.Checks RecData.checkImports RecData.DataBlock RecData.KBlock
  RecData.SuppliedRecursor RecData.Records RecData.RecordsK RecData.checkSites RecData.checkHeaders
  RecData.ProducerChecks)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log) {ids : Assignment}
  {id pre np ni rank first : F}

/-! ### Published types -/

/-- The identifier of a RecData message with a rank before `first` has a type
in the admitted history. -/
theorem recData_typed (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : RecData.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds first.val) (members : b.Members ids ds first.val)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ b.events) (early : rank.val < first.val) :
    HasType Γ ((b.localReader ids).slot id) := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := Family.RecData.slot_of_recData b.evaluated checked sent
  obtain ⟨_, typed⟩ := b.slot_published layout setup arities ok imports points members slot (.inr early)
  exact ⟨_, _, _, typed⟩

/-- The same for the identifier of a RecK message. -/
theorem recK_typed (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : RecData.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds first.val) (members : b.Members ids ds first.val)
    (sent : ((83, [id, np, rank]), (1 : F)) ∈ b.events) (early : rank.val < first.val) :
    HasType Γ ((b.localReader ids).slot id) := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := Family.RecData.slot_of_recK b.evaluated checked sent
  obtain ⟨_, typed⟩ := b.slot_published layout setup arities ok imports points members slot (.inr early)
  exact ⟨_, _, _, typed⟩

/-- At the final cut no bound on the rank is needed. -/
theorem recData_typed_at_end (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : RecData.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ b.events) :
    HasType Γ ((b.localReader ids).slot id) := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := Family.RecData.slot_of_recData b.evaluated checked sent
  exact b.typed_at_end layout setup arities ok imports points members slot

theorem recK_typed_at_end (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : RecData.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (sent : ((83, [id, np, rank]), (1 : F)) ∈ b.events) :
    HasType Γ ((b.localReader ids).slot id) := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := Family.RecData.slot_of_recK b.evaluated checked sent
  exact b.typed_at_end layout setup arities ok imports points members slot

/-! ### Values -/

variable (ids) in
private theorem reader_store (layout : Layout key) :
    Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
      (b.localReader ids) :=
  have inv := layout.judgments
  ⟨b.evaluated, inv.expressions, inv.arrays,
    Arrays.agrees b.evaluated inv.levels inv.arrays (b.localReader ids)⟩

/-- A RecData message at rank zero has the counts in the interface of an
entry that an earlier batch produced and that the history interprets. -/
theorem recData_supplied (setup : Setup params log) (checks : RecData.Checks key) (layout : Layout key)
    (headers : RecData.checkImports key = true) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events)
    (sent : ((81, [id, pre, ni, 0]), (1 : F)) ∈ b.events) :
    RecData.SuppliedRecursor log (b.ImportedHere ids Γ) b.w.traces id
      fun _ np' ni' motives minors _ => ni' = ni ∧ pre.val = np'.val + motives.val + minors.val := by
  obtain ⟨_, replay⟩ := setup.replay
  exact Family.RecData.supplied_of_recData b.evaluated headers replay b.logged setup.good
    (b.importedHere ids setup ok imports)
    ((Family.RecData.recData_at checks (b.reader_store ids layout) rfl sent).1 rfl)

/-- A RecK message at rank zero has the parameter count in the interface of
such an entry, whose K flag is 1. -/
theorem recK_supplied (setup : Setup params log) (checks : RecData.Checks key) (layout : Layout key)
    (headers : RecData.checkImports key = true) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events)
    (sent : ((83, [id, np, 0]), (1 : F)) ∈ b.events) :
    RecData.SuppliedRecursor log (b.ImportedHere ids Γ) b.w.traces id
      fun _ np' _ _ _ isK => np' = np ∧ isK = 1 := by
  obtain ⟨_, replay⟩ := setup.replay
  exact Family.RecData.supplied_of_recK b.evaluated headers replay b.logged setup.good
    (b.importedHere ids setup ok imports)
    ((Family.RecData.recK_at checks (b.reader_store ids layout) rfl sent).1 rfl)

/-- The checks for the producer that the layout of the key contains. -/
theorem producerChecks (layout : Layout key) (sites : RecData.checkSites key = true)
    (headers : RecData.checkHeaders key = true) : RecData.ProducerChecks key :=
  ⟨layout.core, layout.groupedExports, layout.judgments.arrays, layout.judgments.get,
    layout.points.theoremRow, sites, headers⟩

/-- **RecData across batches.** The values of a RecData message at rank zero
are those of a block that an earlier batch publishes, and the recursor of this
block has the slot of the message. -/
theorem recData_producer (setup : Setup params log) (checks : RecData.Checks key) (layout : Layout key)
    (headers : RecData.checkImports key = true) (producer : RecData.ProducerChecks key) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (sent : ((81, [id, pre, ni, 0]), (1 : F)) ∈ b.events) :
    ∃ (w : EndToEnd.Witness) (events : List Event) (id' rank' : F),
      let d := Judgment.decoder key params events ids.slot w.traces
      Expressions.Batch key params w.publicValues w.heights w.traces events ∧
        d.slot id' = (b.localReader ids).slot id ∧
        RecData.DataBlock key params w.publicValues w.traces events d id' pre ni rank' := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨e, valid, address, _, np', ni', motives, minors, isK, _, _, _, info, _, _, rfl, sum⟩ :=
    b.recData_supplied setup checks layout headers ok imports sent
  obtain ⟨w, events, p, a, r, out, batch, _, here, source, same, _, rfl, prefix_, _⟩ :=
    Family.RecData.producer_of_header producer checks replay setup.good setup.functional valid.1 info.header
  have inv := layout.judgments
  have store : Judgment.Application.Store key params w.publicValues w.heights w.traces events
      (Judgment.decoder key params events ids.slot w.traces) :=
    ⟨batch, inv.expressions, inv.arrays, Arrays.agrees batch inv.levels inv.arrays
      (Judgment.decoder key params events ids.slot w.traces)⟩
  have total_ : total params r p.recPrefix = pre := by
    rw [prefix_]
    apply Fin.ext
    have := pre.isLt
    rw [Fin.val_add, Fin.val_add]
    omega
  refine ⟨w, events, cell r.cur p.slot, total params r p.rank, batch, ?_, ?_⟩
  · exact congrArg ids.slot (same.trans address.symm)
  · rw [← total_]
    exact Family.RecData.dataBlock_of_source checks store rfl here source

/-- **RecK across batches.** The recursor of a RecK message at rank zero has
the K rule in a block that an earlier batch publishes. -/
theorem recK_producer (setup : Setup params log) (checks : RecData.Checks key) (layout : Layout key)
    (headers : RecData.checkImports key = true) (producer : RecData.ProducerChecks key) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (sent : ((83, [id, np, 0]), (1 : F)) ∈ b.events) :
    ∃ (w : EndToEnd.Witness) (events : List Event) (id' rank' : F),
      let d := Judgment.decoder key params events ids.slot w.traces
      Expressions.Batch key params w.publicValues w.heights w.traces events ∧
        d.slot id' = (b.localReader ids).slot id ∧
        RecData.KBlock key params w.publicValues w.traces events d id' np rank' := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨e, valid, address, _, np', ni', motives, minors, isK, _, _, _, info, _, _, rfl, rfl⟩ :=
    b.recK_supplied setup checks layout headers ok imports sent
  obtain ⟨w, events, p, a, r, out, batch, _, here, source, same, rfl, _, _, flag⟩ :=
    Family.RecData.producer_of_header producer checks replay setup.good setup.functional valid.1 info.header
  have inv := layout.judgments
  have store : Judgment.Application.Store key params w.publicValues w.heights w.traces events
      (Judgment.decoder key params events ids.slot w.traces) :=
    ⟨batch, inv.expressions, inv.arrays, Arrays.agrees batch inv.levels inv.arrays
      (Judgment.decoder key params events ids.slot w.traces)⟩
  exact ⟨w, events, cell r.cur p.slot, total params r p.rank, batch,
    congrArg ids.slot (same.trans address.symm),
    Family.RecData.kBlock_of_source checks store rfl here source flag⟩

/-- A RecData message at another rank describes a recursor of a block of this
batch, with the last rank of the block. -/
theorem recData_block (checks : RecData.Checks key) (layout : Layout key) (ids : Assignment)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ b.events) (here : rank ≠ 0) :
    RecData.DataBlock key params b.w.publicValues b.w.traces b.events (b.localReader ids) id pre ni rank :=
  (Family.RecData.recData_at checks (b.reader_store ids layout) rfl sent).2 here

theorem recK_block (checks : RecData.Checks key) (layout : Layout key) (ids : Assignment)
    (sent : ((83, [id, np, rank]), (1 : F)) ∈ b.events) (here : rank ≠ 0) :
    RecData.KBlock key params b.w.publicValues b.w.traces b.events (b.localReader ids) id np rank :=
  (Family.RecData.recK_at checks (b.reader_store ids layout) rfl sent).2 here

/-- A history that contains the declaration of the recursor has the fact that
`ReadsRecData` asks for. -/
theorem recData_installed (ok : Admitted ids log ds Γ) {d : Declaration} (mem : d ∈ ds)
    (records : RecData.Records ((b.localReader ids).slot id) pre.val ni.val d) :
    Γ.1.recData ((b.localReader ids).slot id) pre.val ni.val rank.val :=
  Family.RecData.recData_of_records records ok.reaches mem

theorem recK_installed (ok : Admitted ids log ds Γ) {d : Declaration} (mem : d ∈ ds)
    (records : RecData.RecordsK ((b.localReader ids).slot id) np.val d) :
    Γ.2.recK ((b.localReader ids).slot id) np.val rank.val :=
  Family.RecData.recK_of_records records ok.reaches mem

end VLean.K.History.Batch
