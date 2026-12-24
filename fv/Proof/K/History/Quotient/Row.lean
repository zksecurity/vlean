import Proof.K.History.Judgments
import Proof.K.History.Before
import Proof.K.Point.Quotient
import Proof.K.History.Quotient.Members

/-! The fields of an AIR 211 row in one history. The judgments below its
rank are read with the temporary observations of later slots, and the
resulting admission is replayed in the actual history. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core Core.Admission TermAdmission
open Core.Families (Context)
open Core.Admission.QuotientPackage (template)
open EndToEnd.Pins (Named)
open Expressions (readExpr)
open ExportCore (ActiveRow paramDigest)
open Judgment (references)
open Point.Quotient (admissionRoute parentRank part memberPin formerPin eqPin)
open Judgment.Quotient (mkPin)
open FamilySoundness.NestedPublicContextFold (admits_slotType)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} (b : Batch key params log)
  {ids : Assignment} {ds : List Declaration} {Γ : Context}
  {i : Fin 4} {a : Air} {r : Frame} {out : List Event}

theorem quotient_premises (layout : Layout key) (member : a ∈ key.circuit.airs)
    (active : ActiveRow (admissionRoute i) a params r out b.events) :
    Point.Quotient.Premises key params b.w.publicValues b.w.traces b.events i r :=
  Point.Quotient.premises_of_provider layout.quotientRows
    (Bool.and_eq_true_iff.mp layout.judgments.constants).2 b.evaluated
    (Judgment.Routing.of_batch b.evaluated layout.points.judgments layout.points.ranks) member active

/-- The slot record on the row repeats the fields fixed by the selector. -/
theorem quotient_record (layout : Layout key) (member : a ∈ key.circuit.airs)
    (active : ActiveRow (admissionRoute i) a params r out b.events) {fields : List F}
    (read : ((7, cell r.cur 19 :: fields), (1 : F)) ∈ b.events) : fields = L.cols r.cur 20 23 := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  exact Stores.lookup_agree b.evaluated.decoded b.evaluated.stores b.evaluated.evaluation balance
    ext (by decide) read (b.quotient_premises layout member active).own

theorem quotient_type_read (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs)
    (active : ActiveRow (admissionRoute i) a params r out b.events) :
    readExpr (b.localReader ids) b.w.traces (cell r.cur 22) =
      template (ids.slot (paramDigest params eqPin)) (ids.slot (paramDigest params formerPin))
        (ids.slot (paramDigest params mkPin)) (part i) := by
  obtain ⟨_, replay⟩ := setup.replay
  exact ((b.store ids layout setup).external.closed
    (b.quotient_premises layout member active).typeHash).unique
      (Point.Quotient.pinned_types replay setup.good (references log ids.slot) rfl rfl i).2

theorem quotient_address (setup : Setup params log) :
    ((admissionRoute i).entry params r).address = paramDigest params (memberPin i) := by
  obtain ⟨_, replay⟩ := setup.replay
  rw [Point.Quotient.entry_address, Point.Quotient.member_address replay]

/-- The declaration index is assigned to the committed member address. -/
theorem quotient_index (layout : Layout key) (member : a ∈ key.circuit.airs)
    (active : ActiveRow (admissionRoute i) a params r out b.events) :
    (Point.Quotient.entry params (b.localReader ids) ids.slot i r).index =
      ids.slot (paramDigest params (memberPin i)) := by
  have premises := b.quotient_premises layout member active
  have rowAddress : (L.cols r.cur 20 23).drop 15 = (ExportCore.Limbs.row 35).read params r := by
    rw [ExportCore.read_row]
    rfl
  change ids.slot (Address.read b.w.traces (cell r.cur 19)) = _
  rw [Address.read_slot b.evaluated premises.own, rowAddress, premises.address]

/-- Assemble the admission from the row, the declarations and ordinary
points before its rank, and the tables needed to interpret its judgments. -/
theorem quotient_admission (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (member : a ∈ key.circuit.airs)
    (active : ActiveRow (admissionRoute i) a params r out b.events)
    (points : b.Earlier ids ds (parentRank i r).val)
    (packages : b.Blocks ids Γ (parentRank i r).val)
    (pending : ∃ arity, b.Pending ids Γ arity)
    (fresh : Fresh Γ (ids.slot (paramDigest params (memberPin i)))) :
    let q := Point.Quotient.entry params (b.localReader ids) ids.slot i r
    QuotientStep (canonical ds) Γ q (publishQuotient Γ q) := by
  obtain ⟨arity, tables⟩ := pending
  have named : Named params ids := tables.names
  obtain ⟨_, replay⟩ := setup.replay
  let Δ := temporary Γ ids params log arity
  have reads : b.Reads ids Γ Δ := b.reads_before ids layout setup ok tables
  have store := b.store ids layout setup
  have rows := b.below ids layout setup ok imports points packages reads
  have declarations : Judgment.Constants.ReadsConstType key params b.w.publicValues b.w.traces
      b.events (b.localReader ids) Δ (parentRank i r).val :=
    Judgment.readsConstType_of_local layout.judgments.declarations b.evaluated replay b.logged
      setup.good (imports (List.suffix_refl _) ok reads.agreement) store.external store.slots
      (Point.InPrefix.localTypes points ok.reaches layout.points layout.stages b.evaluated
        reads.types (packages reads.types))
  have ctor : Point.Quotient.ReadsLiftCtor params Δ (b.localReader ids) b.w.traces b.events := by
    intro id u ty tail rank _ record typed
    refine ⟨reads.kind record, ?_⟩
    rw [reads.types] at typed
    exact (reads.agreement.slotType _ ⟨_, _, _, typed⟩).trans
      (admits_slotType ok.reaches _ _ _ _ typed)
  -- The common names satisfy the pins without a claim about publication.
  have pins : Point.Quotient.PinnedNames params ids.slot (fun j => some (ids.name j)) i :=
    ⟨congrArg some (Quotient.eq_name named), fun _ => congrArg some (Quotient.member_name named 0),
      fun _ => congrArg some (Quotient.member_name named 1)⟩
  have unused : Fresh Δ (ids.slot ((admissionRoute i).entry params r).address) := by
    rw [quotient_address setup]
    exact fun u t q typed => fresh u t q (reads.types ▸ typed)
  have step := ActiveRow.quotient_step layout.quotientRows layout.points.judgments
    layout.points.ranks (Bool.and_eq_true_iff.mp layout.judgments.constants).2 b.evaluated member
    active rfl replay setup.good store (by rwa [Point.Quotient.selector_route])
    (by rwa [Point.Quotient.selector_route]) (fun read _ => reads.inductiveSlot read)
    (fun _ => ctor) (by rwa [Point.Quotient.selector_route]) unused
  rw [Point.Quotient.selector_route] at step
  refine Locality.quotientStep (temporary.closed (closed_of_admits ok.reaches)) temporary.backward
    (fun _ known => known) (by rwa [b.quotient_index layout member active]) ?_ step
  intro j n typed lock eq
  obtain rfl := Option.some.inj eq
  exact Quotient.canonical_of_typed ok typed lock

end VLean.K.History.Batch
