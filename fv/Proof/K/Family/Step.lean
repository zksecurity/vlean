import Proof.K.Family.Assembly.History
import Proof.K.Family.Singleton
import Proof.K.Family.Location

/-! A staged seal selects exactly one of the singleton or mutual rules.
The constructors are read from the same seal in all three cases. -/
set_option autoImplicit false
namespace VLean.K.Family.Assembly
open Swirl Core Core.Families J0
open Expressions
open Decoded (block)
open Seal (Row)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry}
  {j : Nat} {annotations : Nat → Option Nat} {roles : Roles} {Γ : Context}
  {arena : Nat → Vector F 8} {log : Log} {valid : Entry → Prop} {slot : Digest → Nat}

theorem family_step (checks : Checks key) (slots : Slot.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ x, valid x → Fields.LevelMeaning log x)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot)
    (row : Row key params pvs traces events Seal.group j r) :
    let d := Judgment.decoder key params events slot traces
    let B := block d traces labels r es
    Seal.Block key params pvs d traces events r es →
    Constructor.Annotated params traces events d annotations (cell r.cur 74).val →
    (B.entries.map (·.constant.index)).Nodup →
    (B.entries.map (·.constant.name)).Nodup →
    (∀ m ∈ B.members, m.recursor.name = .str m.former.name "rec") →
    Singleton.Staged key params pvs traces events d roles (withColumns Γ B roles) B r →
    FamilyStep roles annotations Γ B (published roles Γ B) := by
  intro d B sealed annotated indices names recNames staged
  have sup := support_of_batch checks batch replay injective
  by_cases one : cell r.cur 23 = 1
  · obtain ⟨e, rfl⟩ := Singleton.single_entry sealed one
    refine Singleton.single_family_step sup checks.seal_ checks.member checks.constructor.tele row
      slots sealed one (fun _ mem => knownDomains sup checks.member sealed annotated mem)
      indices names recNames staged ?_
    intro entry listed k inside
    obtain rfl := List.mem_singleton.mp listed
    obtain ⟨n, hit⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨own, _, same⟩ := (sealed.rows.constructors _ (List.mem_singleton_self _)).row hit
    exact Singleton.constructs_of_batch checks.constructor checks.constructor.judgments.levelHashes
      batch replay compress good prior sound (fun _ eq => injective eq) sealed inside
      (premises_of_row checks sup injective row sealed (i := 0) rfl own same annotated
        staged.formers staged.entries)
  · have ne : (cell r.cur 23).val ≠ 1 := fun eq => one (Fin.ext eq)
    have pos := sealed.seal_.nonempty
    obtain ⟨_, family⟩ := mutual_family checks batch replay compress good prior sound injective row
      (by omega) sealed annotated staged.early staged.formers staged.entries
    exact .mutual _ family indices names recNames (Singleton.types_closed sup slots sealed) family.bodies

end VLean.K.Family.Assembly

namespace VLean.K.History.Batch

open Swirl J0 Expressions Core Core.Admission Core.Families
open Family Family.Location
open Nested.Formation.Names (SlotName Extends)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {r : Frame} {j : Nat} {es : List Seal.Entry} {Γ : Context}
  {name : Digest → ConLeche.Name}

/-- Family formation at the three stages of this seal. The annotation
map here is the one read from the four setup pins. -/
theorem staged_step (layout : Layout key) (setup : Setup params log)
    (checks : Assembly.Checks key) (names : checkNames key = true)
    (identities : IdentityChecks key) (families : b.FamilyIds)
    (prior : ImportsBacked log (Fields.LevelMeaning log) b.events)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Seal.group j r)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    (suffixes : ∀ e ∈ es, ∀ {g}, SlotName b.events (cell e.row.2.cur 29) g → Extends log name g)
    (labeled : Labels b.events (b.localReader ids) es name ids.name)
    {roles : Roles} :
    let B := b.familyBlock ids r es
    Singleton.Staged key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      roles (withColumns Γ B roles) B r →
    FamilyStep roles (DirectBatch.pinned params ids.slot) Γ B (published roles Γ B) := by
  intro B staged
  obtain ⟨_, replay⟩ := setup.replay
  exact Assembly.family_step checks layout.points.slots b.evaluated replay b.logged setup.good prior
    (fun _ h => h) (b.local_injective ids layout setup identities families) row sealed
    (Assembly.annotated_of_pinned b ids setup _) (b.family_indices ids layout setup sealed.rows)
    (b.family_names ids layout setup sealed.rows)
    (b.family_recursor_names ids setup sealed.rows ⟨checks.seal_, names⟩ suffixes labeled) staged

end VLean.K.History.Batch
