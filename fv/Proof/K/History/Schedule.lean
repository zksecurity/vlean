import Proof.K.History.Locality.Agreement
import Proof.TermAdmission.Publication
import Proof.K.History.Producers
import Proof.K.Point.Transport

/-! Interpretation of the dependency order in a growing admission history.
A judgment can inspect negative facts about a slot. We do not assume that
judgments are monotone under arbitrary extensions. Each scheduled producer
must support its imports in every later compatible history. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd Core.Admission ExportCore
open Core.Families (Context)
open J0.Encoding (logOf unpack)

namespace History

/-- Slot numbers and internal names are shared across the schedule.
The extra invariant can record facts about reserved declarations and
the slots of earlier batches. -/
structure Assignment where
  slot : J0.Digest → Nat
  name : Nat → ConLeche.Name
  distinct : Function.Injective slot
  labels : Function.Injective name
  keep : List Declaration → Context → Prop

structure Admitted (ids : Assignment) (log : J0.Log) (ds : List Declaration) (Γ : Context) : Prop where
  reaches : Admits ds Γ
  recorded : Point.Recorded log (Judgment.references log ids.slot) ids.name ds
  invariant : ids.keep ds Γ

/-- A consumer can have additional observations at untyped slots. Its
publications at typed slots must include those of the history. -/
abbrev Agrees (Γ Δ : Context) :=
  Locality.Agreement Γ.1 Γ.2 Δ.1 Δ.2 (TermAdmission.HasType Γ)

theorem agrees_self (Γ : Context) : Agrees Γ Γ := by
  constructor <;> intros <;> first | rfl | assumption

def Serves (ids : Assignment) (log : J0.Log) (prior : List Declaration) (core : J0.Digest) : Prop :=
  ∀ {ds Γ}, List.IsSuffix prior ds → Admitted ids log ds Γ → ∀ {Δ}, Agrees Γ Δ →
    Backed log (Judgment.EntryMeaning Δ (Judgment.references log ids.slot) log) core

def Supplies (ids : Assignment) (log : J0.Log) (prior : List Declaration)
    (events : List Event) : Prop :=
  ∀ {ds Γ}, List.IsSuffix prior ds → Admitted ids log ds Γ → ∀ {Δ}, Agrees Γ Δ →
    ImportsBacked log (Judgment.EntryMeaning Δ (Judgment.references log ids.slot) log) events

variable {key : OracleCircuit} {params : Array F} {p : Equiv.Perm Block}
  {seen : Finset Block} {ids : Assignment} {log : J0.Log}
  {prior later : List Declaration} {core : J0.Digest} {events : List Event}

theorem Serves.extend (h : Serves ids log prior core) (next : List.IsSuffix prior later) :
    Serves ids log later core := fun inc ok => h (next.trans inc) ok

theorem Supplies.extend (h : Supplies ids log prior events) (next : List.IsSuffix prior later) :
    Supplies ids log later events := fun inc ok => h (next.trans inc) ok

theorem supplies_of_batch {w : Witness} {imports exports : Digest} {trace : Trace}
    (keys : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (has : ∀ i ∈ importRowIndices trace, Serves ids (logOf p seen) prior (importRowCore trace i)) :
    Supplies ids (logOf p seen) prior events := by
  intro ds Γ grows ok Δ agree
  exact batch.imported keys (fun i mem => has i mem grows ok agree)

/-- A single local obligation for the export selected by the accumulator
opening. All earlier production and import routing are handled below. -/
def BatchStep (key : OracleCircuit) (params : Array F) (p : Equiv.Perm Block)
    (seen : Finset Block) (ids : Assignment) : Prop :=
  ∀ {ds Γ w imports exports events trace core route air r out bus occurrence prior},
    Admitted ids (logOf p seen) ds Γ →
    CheckedBatch key params p seen w imports exports events trace →
    Schedule key params p seen prior →
    (∀ i ∈ importRowIndices trace, importRowCore trace i ∈ prior) →
    Supplies ids (logOf p seen) ds events →
    L.ExportUnder (logOf p seen) core (unpack exports) → air ∈ key.circuit.airs →
    ProviderRow route air params r out events bus occurrence core →
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids (logOf p seen) later Δ ∧
      Serves ids (logOf p seen) later core

end History

open History (Assignment BatchStep Serves supplies_of_batch)

theorem Schedule.interpret {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {cores : List J0.Digest}
    {ids : Assignment} (order : Schedule key params p seen cores)
    (keys : KeyChecks key) (start : ids.keep [] Core.Admission.empty)
    (step : BatchStep key params p seen ids) :
    ∃ ds Γ, History.Admitted ids (logOf p seen) ds Γ ∧
      ∀ core ∈ cores, Serves ids (logOf p seen) ds core := by
  induction order with
  | empty => exact ⟨[], _, ⟨.empty, .empty, start⟩, fun _ mem => by contradiction⟩
  | next beforeOrder _ batch earlier opened member provider ih =>
    obtain ⟨ds, Γ, before, previous⟩ := ih
    have inputs : History.Supplies ids (logOf p seen) ds _ := supplies_of_batch keys batch (fun i h => previous _ (earlier i h))
    obtain ⟨later, Δ, inc, after, serves⟩ := step before batch beforeOrder earlier inputs opened member provider
    refine ⟨later, Δ, after, ?_⟩
    intro core mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact serves
    · exact History.Serves.extend (previous _ old) inc

end VLean.K
