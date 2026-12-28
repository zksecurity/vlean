import Proof.K.Nested.Formation.Certificate
import Proof.K.Nested.Formation.Distinct.History
import Proof.K.Nested.Formation.Names
import Proof.K.History.Tables

/-! Enter the block of a certified nested header into the shared
declaration history. The name assignment is used at the indices read
from the actual slot records, including auxiliary recursors. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {key : OracleCircuit} {params : Array F} {log : Log} {traces : List (Option Trace)}
  {d : Decoders} {r : Frame} {H : Header.Tables} {p : PublicBlock}

/-- All three kinds of declarations and the auxiliaries carry the label
of their own slot. No table length or index hypothesis is needed. -/
theorem public_labels (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (c : Constant) (mem : c ∈ (H.publicBlock d traces r labels isK).constants) :
    labels c.index = c.name := by
  have original : ∀ m ∈ (H.publicBlock d traces r labels isK).original.members,
      labels m.former.index = m.former.name ∧ labels m.recursor.index = m.recursor.name ∧
        ∀ x ∈ m.ctors, labels x.index = x.name := by
    intro m inside
    obtain ⟨i, at_⟩ := List.getElem?_of_mem inside
    simp only [Header.Tables.publicBlock, List.getElem?_zipWith_eq_some] at at_
    obtain ⟨z, y, _, _, rfl⟩ := at_
    refine ⟨rfl, rfl, ?_⟩
    intro x h
    obtain ⟨k, kth⟩ := List.getElem?_of_mem h
    simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at kth
    obtain ⟨a, b, _, _, rfl⟩ := kth
    rfl
  rcases List.mem_append.mp mem with own | aux
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp own
    rcases List.mem_append.mp he with others | recursor
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, h, rfl⟩ := List.mem_map.mp former
        exact (original m (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))).1
      · obtain ⟨⟨m, i⟩, h, xs⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨x, k⟩, hx, rfl⟩ := List.mem_map.mp xs
        exact (original m (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))).2.2 x
          (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
    · obtain ⟨⟨m, i⟩, h, rfl⟩ := List.mem_map.mp recursor
      exact (original m (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h))).2.1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp aux
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    rfl

theorem public_names {labels : Nat → ConLeche.Name} (injective : Function.Injective labels)
    {isK : Nat → Bool} (indices : ((H.publicBlock d traces r labels isK).constants.map (·.index)).Nodup) :
    ((H.publicBlock d traces r labels isK).constants.map (·.name)).Nodup := by
  have names := List.Nodup.map injective indices
  simp only [List.map_map, Function.comp_def] at names
  rw [List.map_congr_left (g := fun c : Constant => c.name)
    (fun c h => public_labels labels isK c h)] at names
  exact names

end VLean.K.Nested.Formation

namespace VLean.K.History
open Swirl J0 Core.Admission
open Core.Families (Context)
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested Core.Families.Nested.PublicCheck
open Nested Nested.Formation
open TermAdmission (historyEntries typeInHistory)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {p : PublicBlock}

theorem Admitted.nested_newNames (ok : Admitted ids log ds Γ)
    (label : ∀ c ∈ p.constants, ids.name c.index = c.name) (named : Labeling Γ p) :
    NewNames ds (.nested p) := by
  intro c hc d hd old ho eq
  obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hc
  have listed : (old.1, old.2) ∈ historyEntries ds := List.mem_flatMap.mpr ⟨d, hd, ho⟩
  have same := ids.labels ((label x mem).trans (eq.trans (ok.recorded.named listed).symm))
  rw [← same] at listed
  obtain ⟨arity, ty, rank, has⟩ := (typeInHistory ok.reaches x.index).mpr ⟨_, listed⟩
  exact (named.fresh x mem).2 arity ty rank has

namespace Batch

variable (b : Batch key params log) (ids : Assignment)
  {H : Header.Tables} {T : HeaderRest.Tables} {r : Frame} {j : Nat}
  {name : Digest → ConLeche.Name}

noncomputable abbrev nestedBlock (H : Header.Tables) (r : Frame) :=
  H.publicBlock (b.localReader ids) b.w.traces r ids.name (fun _ => false)

theorem nested_labeling (layout : Layout key) (setup : Setup params log) (inv : NameChecks key)
    (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
    (suffixes : ∀ m ∈ H.members, ∀ {g}, Names.SlotName b.events m.slot g → Names.Extends log name g)
    (labels : Names.Labels b.events (b.localReader ids) H name ids.name)
    (fresh : ∀ c ∈ (b.nestedBlock ids H r).constants, Γ.1.slotPrivate c.index = false ∧
      Fresh Γ c.index) :
    Labeling Γ (b.nestedBlock ids H r) := by
  obtain ⟨_, replay⟩ := setup.replay
  have indices := b.nested_indices_nodup ids layout setup inv.publication row base
    (b.local_addresses ids) ids.name (fun _ => false)
  have fields : RecursorFields (b.nestedBlock ids H r) :=
    fields_of_header (isK := fun _ => false) inv b.evaluated b.logged replay setup.good
      row base suffixes labels
      (Names.readsFlags_false (d := b.localReader ids) b.evaluated inv.publication inv.chains
        b.logged row base replay setup.good)
  exact ⟨indices, fresh, public_names ids.labels indices, fields.originalNames, fields.auxNames⟩

/-- Step from the checked seal to the frozen nested admission rule. -/
theorem nested_admitted_of_labeling (layout : Layout key) (setup : Setup params log)
    (publication : Publication.checkInventory key = true) (checked : CertificateChecks key)
    (checks : IdentityChecks key) (families : b.FamilyIds)
    (ok : Admitted ids log ds Γ)
    (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
    (tables : HeaderRest.Recovers key params b.w.publicValues b.w.traces b.events r T)
    (certified : Gates.Sent b.events 408 [cell r.cur 56, cell r.cur 80])
    {src : Sources Γ (sourceGroups ds)} {roots : Digest → SourceGroup}
    {ctors : Nat → List Core.Families.Constant} {arity : Nat → Nat} :
    let p := b.nestedBlock ids H r
    let w := T.witness H (b.localReader ids) b.w.traces r p
      (ClassTables.constructorDecl src.environment p)
    let after := p.published Γ (Reserved.roles (canonical ds))
    Labeling Γ p →
    (∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) →
    Formation.Earlier key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      (Judgment.references log ids.slot) log (cell r.cur 56) (cell r.cur 80) (canonical ds)
      src p w roots ctors arity →
    ids.keep (.nested p :: ds) after →
    Admitted ids log (.nested p :: ds) after := by
  intro p w after named protectedNames prior keep
  obtain ⟨_, replay⟩ := setup.replay
  have label : ∀ c ∈ p.constants, ids.name c.index = c.name :=
    public_labels ids.name (fun _ => false)
  have released := Gates.released_of_certified b.evaluated checked.formation.gates
    (HeaderRest.base_check checked.formation.tables.header) row certified
  have cert := certificate_of_header (roles := Reserved.roles (canonical ds))
    checked b.evaluated replay b.logged setup.good (b.store ids layout setup)
    (fun B => identity_of_decoder layout.judgments b.evaluated b.logged setup.good
      setup.functional ids.slot B (b.local_injective ids layout setup checks families))
    row base tables certified released ids.name (fun _ => false) named prior
  exact ⟨.nested ok.reaches (ok.nested_newNames label named) protectedNames cert,
    b.nested_recorded ids layout setup publication row base (b.local_addresses ids)
      ids.name (fun _ => false) ok.recorded label, keep⟩

/-- Recover the recursor names from the checked publication rows. -/
theorem nested_admitted (layout : Layout key) (setup : Setup params log)
    (inv : NameChecks key) (checked : CertificateChecks key)
    (checks : IdentityChecks key) (families : b.FamilyIds)
    (ok : Admitted ids log ds Γ)
    (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
    (tables : HeaderRest.Recovers key params b.w.publicValues b.w.traces b.events r T)
    (certified : Gates.Sent b.events 408 [cell r.cur 56, cell r.cur 80])
    (suffixes : ∀ m ∈ H.members, ∀ {g}, Names.SlotName b.events m.slot g → Names.Extends log name g)
    (labels : Names.Labels b.events (b.localReader ids) H name ids.name)
    {src : Sources Γ (sourceGroups ds)} {roots : Digest → SourceGroup}
    {ctors : Nat → List Core.Families.Constant} {arity : Nat → Nat} :
    let p := b.nestedBlock ids H r
    let w := T.witness H (b.localReader ids) b.w.traces r p
      (ClassTables.constructorDecl src.environment p)
    let after := p.published Γ (Reserved.roles (canonical ds))
    (∀ c ∈ p.constants, Γ.1.slotPrivate c.index = false ∧ Fresh Γ c.index) →
    (∀ c ∈ p.constants, c.name ∉ Reserved.protectedNames) →
    Formation.Earlier key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      (Judgment.references log ids.slot) log (cell r.cur 56) (cell r.cur 80) (canonical ds)
      src p w roots ctors arity →
    ids.keep (.nested p :: ds) after →
    Admitted ids log (.nested p :: ds) after := by
  intro p w after fresh protectedNames prior keep
  exact b.nested_admitted_of_labeling ids layout setup inv.publication checked checks families
    ok row base tables certified (b.nested_labeling ids layout setup inv row base suffixes labels fresh)
    protectedNames prior keep

end Batch
end VLean.K.History
