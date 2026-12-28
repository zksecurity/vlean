import Proof.K.Family.RecFields.Local
import Proof.K.Family.RecData.Imports
import Proof.K.History.Batch

/-! The interface behind a RecData or RecK request. The address of the
requested identifier opens to one interface, with the header of a recursor and
the counts of the request. This needs no interpretation of the history: a row
of this batch declares the recursor, or an imported row takes its entry from
an earlier batch, where a local row declares it. An address opens to at most
one interface, so requests of different batches agree. -/

set_option autoImplicit false
namespace VLean.K.Family.RecFields
open Swirl

/-- The static checks of the key that the layout of the history does not have. -/
structure Checks (key : OracleCircuit) : Prop where
  inventory : Slot.FamilyIds.checkInventory key = true
  blocks : RecData.Checks key
  header : Nested.HeaderRest.checkInventory key = true
  imports : RecData.checkImports key = true
  sites : RecData.checkSites key = true
  headers : RecData.checkHeaders key = true
  gives : checkGives key = true

variable {key : OracleCircuit}

theorem Checks.members (checks : Checks key) (layout : History.Layout key) : Members key :=
  ⟨checks.inventory, checks.blocks.sealing, layout.privacy, layout.judgments.get, layout.groupedExports, checks.gives⟩

theorem Checks.bounds (checks : Checks key) (layout : History.Layout key) : Bounds key :=
  ⟨checks.blocks, layout.judgments.arrays, checks.header⟩

theorem Checks.producer (checks : Checks key) (layout : History.Layout key) : RecData.ProducerChecks key :=
  ⟨layout.core, layout.groupedExports, layout.judgments.arrays, layout.judgments.get,
    layout.points.theoremRow, checks.sites, checks.headers⟩

/-- The address opens to a recursor interface with these counts. The prefix is
the sum of the numbers of parameters, motives and minor premises. -/
def Declares (log : J0.Log) (address : J0.Digest) (pre np ni isK : F) : Prop :=
  ∃ info motives minors, Slot.FamilyIds.Exposes log address info ∧
    RecData.RecHeader log info np ni motives minors isK ∧ pre.val = np.val + motives.val + minors.val

theorem Exposed.declares {log : J0.Log} {params : Array F} {traces : List (Option Trace)} {r : Frame}
    {p : RecData.Provider} (h : Exposed log params traces r p) :
    Declares log (Address.read traces (cell r.cur p.slot)) (total params r p.recPrefix)
      (total params r p.numParams) (total params r p.numIndices) (total params r p.isK) :=
  let ⟨⟨info, exposes, header⟩, sum⟩ := h
  ⟨info, _, _, exposes, header, sum⟩

/-- An address declares one recursor. -/
theorem Declares.unique {log : J0.Log} (good : ¬J0.Bad log) {address : J0.Digest}
    {pre np ni isK pre' np' ni' isK' : F} (left : Declares log address pre np ni isK)
    (right : Declares log address pre' np' ni' isK') : pre = pre' ∧ np = np' ∧ ni = ni' ∧ isK = isK' := by
  obtain ⟨info, motives, minors, exposes, header, sum⟩ := left
  obtain ⟨info', motives', minors', exposes', header', sum'⟩ := right
  obtain rfl := exposes.eq good exposes'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := header.unique good header'
  exact ⟨Fin.ext (sum.trans sum'.symm), rfl, rfl, rfl⟩

end VLean.K.Family.RecFields

namespace VLean.K.History.Batch
open Swirl
open Family (RecData.Provider RecData.Source RecData.RecHeader RecFields.Checks RecFields.Declares
  RecFields.Exposed)
open Nested.Header (RowAt)
open Slot.FamilyIds (Exposes)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : Batch key params log)
  {id pre np ni rank : F} {a : Air} {r : Frame} {out : List Event} {p : RecData.Provider}

/-- **Every local declaration.** A live row that declares a recursor has an
interface with its counts at the address of its slot, also when the
multiplicities of its RecData and RecK messages are zero. -/
theorem declaration_exposed (layout : Layout key) (setup : Setup params log) (checks : RecFields.Checks key)
    (here : p ≠ .imported) {j : Nat} (place : RowAt key b.w.publicValues b.w.traces p.air j a r)
    (live : cell r.cur p.gate = 1) : RecFields.Exposed log params b.w.traces r p :=
  let ⟨_, replay⟩ := setup.replay
  Family.RecFields.exposed_of_row b.evaluated (checks.members layout) (checks.bounds layout) replay b.logged
    setup.good checks.sites here place live

/-- **Every provider.** The row can also be an imported one. Its entry comes
from an earlier batch, and the recursor is a declaration of that batch. -/
theorem source_declares (layout : Layout key) (setup : Setup params log) (checks : RecFields.Checks key)
    (source : RecData.Source key params b.w.publicValues b.w.traces b.events p a r out) :
    RecFields.Declares log (Address.read b.w.traces (cell r.cur p.slot)) (total params r p.recPrefix)
      (total params r p.numParams) (total params r p.numIndices) (total params r p.isK) := by
  obtain ⟨_, replay⟩ := setup.replay
  have members := checks.members layout
  have bounds := checks.bounds layout
  by_cases here : p = .imported
  · subst here
    have row := Family.RecData.importedRow_of_source b.evaluated checks.imports replay b.logged source
    obtain ⟨rules, info, _⟩ := row.info
    have produced := (b.producers.1 _ row.request).read setup.good row.opens
    obtain ⟨w, events, q, a', r', out', batch, compress, local_, source', same, h1, h2, h3, h4⟩ :=
      Family.RecData.producer_of_header (checks.producer layout) checks.blocks replay setup.good
        setup.functional produced info.header
    have declared := (Family.RecFields.exposed_of_source batch members bounds replay compress setup.good
      local_ source').declares
    rw [same, h1, h2, h3, h4, ← row.address] at declared
    exact declared
  · exact (Family.RecFields.exposed_of_source b.evaluated members bounds replay b.logged setup.good
      here source).declares

/-- **RecData.** The interface at the address of the identifier has the index
count of the request, and its parameters, motives and minor premises add up to
the prefix of the request. -/
theorem recData_exposes (layout : Layout key) (setup : Setup params log) (checks : RecFields.Checks key)
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ b.events) :
    ∃ info np motives minors isK, Exposes log (Address.read b.w.traces id) info ∧
      RecData.RecHeader log info np ni motives minors isK ∧ pre.val = np.val + motives.val + minors.val := by
  obtain ⟨p, a, r, out, source, message⟩ :=
    Family.RecData.source_of_recData b.evaluated checks.blocks.requests sent
  obtain ⟨rfl, rfl, rfl, _⟩ := Family.RecData.data_fields message
  obtain ⟨info, motives, minors, h⟩ := b.source_declares layout setup checks source
  exact ⟨info, _, motives, minors, _, h⟩

/-- **RecK.** The interface at the address of the identifier has the parameter
count of the request, and its K flag is 1. -/
theorem recK_exposes (layout : Layout key) (setup : Setup params log) (checks : RecFields.Checks key)
    (sent : ((83, [id, np, rank]), (1 : F)) ∈ b.events) :
    ∃ info ni motives minors, Exposes log (Address.read b.w.traces id) info ∧
      RecData.RecHeader log info np ni motives minors 1 := by
  obtain ⟨p, a, r, out, source, flag, message⟩ :=
    Family.RecData.source_of_recK b.evaluated checks.blocks.requests sent
  obtain ⟨rfl, rfl, _⟩ := Family.RecData.k_fields message
  obtain ⟨info, motives, minors, exposes, header, _⟩ := b.source_declares layout setup checks source
  exact ⟨info, _, motives, minors, exposes, flag.isK ▸ header⟩

/-! ### Requests of two batches -/

/-- RecData requests for one address agree, in any two batches of the log. -/
theorem recData_agrees (b' : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (checks : RecFields.Checks key) {id' pre' ni' rank' : F}
    (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ b.events)
    (sent' : ((81, [id', pre', ni', rank']), (1 : F)) ∈ b'.events)
    (same : Address.read b.w.traces id = Address.read b'.w.traces id') : pre = pre' ∧ ni = ni' := by
  obtain ⟨_, _, _, _, _, exposes, header, sum⟩ := b.recData_exposes layout setup checks sent
  obtain ⟨_, _, _, _, _, exposes', header', sum'⟩ := b'.recData_exposes layout setup checks sent'
  obtain ⟨h, _, h', _⟩ := Family.RecFields.Declares.unique setup.good
    ⟨_, _, _, same ▸ exposes, header, sum⟩ ⟨_, _, _, exposes', header', sum'⟩
  exact ⟨h, h'⟩

/-- RecK requests for one address agree, in any two batches of the log. -/
theorem recK_agrees (b' : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (checks : RecFields.Checks key) {id' np' rank' : F}
    (sent : ((83, [id, np, rank]), (1 : F)) ∈ b.events)
    (sent' : ((83, [id', np', rank']), (1 : F)) ∈ b'.events)
    (same : Address.read b.w.traces id = Address.read b'.w.traces id') : np = np' := by
  obtain ⟨_, _, _, _, exposes, header⟩ := b.recK_exposes layout setup checks sent
  obtain ⟨_, _, _, _, exposes', header'⟩ := b'.recK_exposes layout setup checks sent'
  obtain rfl := (same ▸ exposes).eq setup.good exposes'
  exact (header.unique setup.good header').1

end VLean.K.History.Batch
