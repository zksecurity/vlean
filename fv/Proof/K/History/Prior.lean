import Proof.K.History.Window
import Proof.K.Family.DataRank
import Proof.K.History.SourceTables
import Proof.K.History.SourceView

/-! A single finite declaration view supplies all uses of the history
in a nested certificate, for any choice of the recovered public block. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Nested Nested.Formation
open TermAdmission (HasType)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {block first : F}
  {other : Nat → List Constant} {roots : Digest → SourceGroup}
  {arity : Nat → Nat} (b : Batch key params log)

/-- Each group requested by the block has its recorded member at the
requested position. A member visible before the block belongs to a
family in the prefix. -/
structure GroupsAt (ids : Assignment) (ds : List Declaration) (Γ : Context)
    (roots : Digest → SourceGroup) : Prop where
  blocks : View.BlockMembers b.events (b.localReader ids) roots
  prior : ∀ {root u np count i id}, root.length = 8 →
    ((249, View.blockMessage root u np count i id), (1 : F)) ∈ b.events →
    HasType Γ ((b.localReader ids).slot id) → roots root ∈ sourceGroups ds

theorem nested_prior (layout : Layout key) (setup : Setup params log)
    (checks : CertificateChecks key) (arities : Slot.checkImportArities key = true)
    (names : EndToEnd.Pins.Named params ids) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (points : b.Earlier ids ds first.val)
    (members : b.Members ids ds first.val) (packages : b.Blocks ids Γ first.val)
    (records : b.Metadata ids Γ (temporary Γ ids params log arity))
    (base : View.CtorPositions b.events (b.localReader ids) other)
    (groups : b.GroupsAt ids ds Γ roots) (ranks : Family.DataRank.checkInventory key = true)
    (injective : Function.Injective (b.localReader ids).slot)
    (positive : Formation.SourceRanks b.events (b.localReader ids) Γ block first)
    (ctors : b.EarlierConstructors ids Γ first) :
    ∃ src : Sources Γ (sourceGroups ds), ∀ p w,
      Formation.Earlier key params b.w.publicValues b.w.traces b.events (b.localReader ids)
        (Judgment.references log ids.slot) log block first (canonical ds) src p w roots
        (constructorsAt ds other) (parametersAt ds) := by
  obtain ⟨src, _, all⟩ :=
    b.sources_at_start (block := block) layout setup checks ok imports points packages
  have chosen := Formation.Sources.selected_window all (b.requested_of_ranks positive)
  refine ⟨Formation.Sources.window src (b.Visible ids first), fun p w => ?_⟩
  exact {
    facts := b.source_facts layout setup names ok imports points packages chosen.requests
    source := b.sourceObservations layout setup ok names
    records := b.source_tables ok records base groups.blocks groups.prior
    data := b.sourceData checks ok records
    negative := b.negative_window layout setup ok injective ctors src
    constructors := chosen.constructors
    formers := chosen.formers
    selected := chosen.selected
    pins := b.annotationPins layout setup arities names ok imports points members
    auxiliary := b.source_auxiliary ok records base
      ⟨b.indData_typed layout setup arities ranks ok imports points members,
        b.ctorData_typed layout setup arities ranks ok imports points members⟩ }

end VLean.K.History.Batch
