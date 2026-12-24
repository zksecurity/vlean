import Proof.K.LevelHash.Array
import Proof.K.Arrays.Levels

/-! Agreement between the log-only digest readers and the local store
decoders of a checked K evaluation. -/

set_option autoImplicit false
namespace VLean.K.LevelHash
open Swirl J0

/-- Fill the two universe-level fields using the common compression log. -/
noncomputable def references (log : Log) (refs : Expressions.References) :
    Expressions.References :=
  { refs with level := readLevel log, levels := readLevels log }

/-- The two universe-level fields of `ClosedExpr.ReferenceAgreement`. -/
theorem level_fields_agree {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arena : Nat → Vector F 8} {log : Log} {decoders : Expressions.Decoders}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (levelStore : Levels.Interprets traces decoders.readLevel)
    (arrays : ArrayStore events decoders.readLevel decoders.readLevels)
    (setup : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events) :
    (∀ {id d}, ((30, id :: d), (1 : F)) ∈ events → readLevel log d = decoders.readLevel id) ∧
    (∀ {id d}, ((31, id :: d), (1 : F)) ∈ events → readLevels log d = decoders.readLevels id) := by
  have seeds := seeds_of_replay setup
  have levelReads {id d} (sent : ((30, id :: d), (1 : F)) ∈ events) :
      Reads log d (decoders.readLevel id) :=
    level_reads_of_request batch checked levelStore seeds good compress sent
  exact ⟨fun sent => (levelReads sent).eq, fun sent =>
    (levels_opening_of_request batch checked levelStore arrays seeds good compress sent).eq good⟩

/-- The production specialization uses the canonical level-store reader,
whose constructor semantics follow from the checked AIR 8 evaluation. -/
theorem level_fields_agree_of_evaluate {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arena : Nat → Vector F 8} {log : Log} {decoders : Expressions.Decoders}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (levelChecked : Levels.checkAir key = true)
    (localLevel : decoders.readLevel = Levels.read traces)
    (arrays : ArrayStore events decoders.readLevel decoders.readLevels)
    (setup : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events) :
    (∀ {id d}, ((30, id :: d), (1 : F)) ∈ events → readLevel log d = decoders.readLevel id) ∧
    (∀ {id d}, ((31, id :: d), (1 : F)) ∈ events → readLevels log d = decoders.readLevels id) := by
  obtain ⟨boundary, balance, onlyBus⟩ := batch.balance
  have levelStore := Levels.read_interprets batch.decoded batch.stores levelChecked
    batch.evaluation balance onlyBus
  rw [← localLevel] at levelStore
  exact level_fields_agree batch checked levelStore arrays setup good compress

/-- Combine the two proved fields with independently established slot agreement. -/
theorem referenceAgreement {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arena : Nat → Vector F 8} {log : Log} {decoders : Expressions.Decoders}
    {refs : Expressions.References}
    (batch : Expressions.Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (levelChecked : Levels.checkAir key = true)
    (localLevel : decoders.readLevel = Levels.read traces)
    (arrays : ArrayStore events decoders.readLevel decoders.readLevels)
    (setup : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (compress : UnitCompressLogged log events)
    (slot : ∀ {id d}, ((28, id :: d), (1 : F)) ∈ events → refs.slot d = decoders.slot id) :
    ClosedExpr.ReferenceAgreement events decoders (references log refs) := by
  obtain ⟨level, levels⟩ :=
    level_fields_agree_of_evaluate batch checked levelChecked localLevel arrays setup good compress
  exact ⟨slot, level, levels⟩

/-- Actual unit requests to AIR 10 give the array equations used by
the level chain. No correspondence of array identifiers between batches
is required. -/
theorem arrayStore_of_batch {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Expressions.Batch key params pvs heights traces events)
    (level : Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true) :
    ArrayStore events (Levels.read traces) (Arrays.readLevels traces) := by
  intro id snoc prior entry len lpb sent
  have v := Arrays.view (b := .level) batch arrays sent
  refine ⟨by simp [Arrays.readLevels, v.length], (Arrays.levels_lpb batch level arrays sent).1, ?_⟩
  rcases v.cases with ⟨off, nil⟩ | ⟨on, lt, step⟩
  · exact .inl ⟨off, by simp [Arrays.readLevels, nil]⟩
  · exact .inr ⟨on, lt, by simp [Arrays.readLevels, step]⟩

end VLean.K.LevelHash
