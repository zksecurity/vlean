import Proof.K.History.Before
import Proof.K.History.Start
import Proof.K.History.Available
import Proof.K.Family.DirectBatch.Annotations
import Proof.K.Nested.Formation.Declared
import Proof.K.Nested.Formation.Sources

/-! The declaration view before a nested block. All four source selections
use the same list, chosen once from the admitted history. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Core.Admission Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Nested Nested.Formation
open TermAdmission (HasType)
open private throughRank from Proof.K.History.Ordered

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {block first : F} {n : Nat}
  {src : Sources Γ (sourceGroups ds)} {p : PublicBlock} {w : RelaxedWitness}
  (b : Batch key params log)

/-- Restrict the accumulated packages to the start of this block. -/
theorem Covered.before {b : Batch key params log} (covered : b.Covered ids ds n)
    (lt : first.val < 2 ^ 28) (le : first.val ≤ n) : b.Members ids ds first.val := by
  apply Covered.members
  unfold throughRank
  rw [ite_eq_right lt.ne]
  exact fun x _ h need => covered x (h.trans_le le) need

/-- Only the completed slots the annotation providers read can type a pin. -/
theorem annotationPins (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (named : EndToEnd.Pins.Named params ids) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (points : b.Earlier ids ds first.val)
    (members : b.Members ids ds first.val) :
    View.AnnotationPins params b.w.traces b.events (b.localReader ids) (canonical ds) first.val := by
  obtain ⟨_, replay⟩ := setup.replay
  have name {id : F} (early : View.EarlierSlot b.events id first.val)
      (i : EndToEnd.Pins.Index)
      (eq : Address.read b.w.traces id = Slot.Reserved.addressPin params i) :
      canonical ds ((b.localReader ids).slot id) = some (EndToEnd.Pins.label i) := by
    obtain ⟨_, _, _, _, _, _, _, _, read, lt⟩ := early
    obtain ⟨_, ty⟩ := b.slot_published layout setup arities ok imports points members read (.inr lt)
    obtain ⟨s, listed⟩ := (TermAdmission.typeInHistory ok.reaches _).mp ⟨_, _, _, ty⟩
    have same : ids.name ((b.localReader ids).slot id) = EndToEnd.Pins.label i := by
      change ids.name (ids.slot (Address.read b.w.traces id)) = _
      rw [eq]
      exact named i
    obtain rfl : EndToEnd.Pins.label i = s := same.symm.trans (ok.recorded.named listed)
    exact TermAdmission.canonicalProtected ok.reaches
      (Family.DirectBatch.nestedUnprotected ok.reaches) listed
      (EndToEnd.Pins.protected_iff.mpr ⟨i, rfl⟩)
  exact ⟨View.annotationNegatives_of_replay replay,
    fun _ h => name h Family.DirectBatch.optParam,
    fun _ h => name h Family.DirectBatch.autoParam,
    fun _ h => name h Family.DirectBatch.outParam,
    fun _ h => name h Family.DirectBatch.semiOutParam⟩

theorem sourceData (checks : CertificateChecks key) (ok : Admitted ids log ds Γ)
    {arity : Nat → Nat} (records : b.Metadata ids Γ (temporary Γ ids params log arity)) :
    View.SourceData b.events (b.localReader ids) Γ where
  ind := by
    intro i np ni nc flag rank sent typed
    exact ⟨View.data_rank (pre := [i, np, ni, nc, flag]) (rank := rank)
      b.evaluated checks.ranks (.inl rfl) sent, records.indData sent typed⟩
  ctor := by
    intro i np nf rank sent typed
    exact ⟨View.data_rank (pre := [i, np, nf]) (rank := rank)
      b.evaluated checks.ranks (.inr rfl) sent, records.ctorData sent typed⟩
  owner sent typed :=
    have link := records.ctorOf sent (.inl typed)
    ⟨link, ((closed_of_admits ok.reaches).family _ _ _ link).mp typed⟩

/-- Reading declarations at a cut requires no judgment induction hypothesis. -/
theorem source_facts (layout : Layout key) (setup : Setup params log)
    (named : EndToEnd.Pins.Named params ids) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (points : b.Earlier ids ds first.val)
    (packages : b.Blocks ids Γ first.val)
    (requests : Typing.SourceRequests b.events (b.localReader ids) b.w.traces block first src)
    (tables : View.BlockTables b.events (b.localReader ids) b.w.traces block first p w) :
    Typing.BatchFacts key params b.w.publicValues b.w.traces b.events (b.localReader ids)
      (Judgment.references log ids.slot) log block first src p w := by
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  exact {
    imports := imports (List.suffix_refl _) ok (agrees_self Γ)
    types := Point.InPrefix.localTypes points ok.reaches layout.points layout.stages
      b.evaluated rfl (packages rfl)
    values := Point.InPrefix.localValues points ok.reaches rfl
    pins := ok.pins_of_names (params := params) (named 0) (named 1) (named 2) (named 5)
      (named 6) (named 7) (named 8) (named 9) (named 10)
    slotTypes := Judgment.LiteralTyping.ReadsSlotType.of_published
      (FamilySoundness.NestedPublicContextFold.admits_slotType ok.reaches)
    primitivePins := setup.pins
    primitives := ⟨ok.primitive_of_names named.primitive, b.eliminator_kind layout setup ok⟩
    definition := fun read typed => (b.published_kind layout setup ok read ⟨_, _, _, typed⟩).1
    tables
    requests }

theorem sources_at_start (layout : Layout key) (setup : Setup params log)
    (checks : CertificateChecks key) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) (points : b.Earlier ids ds first.val)
    (packages : b.Blocks ids Γ first.val) :
    ∃ src : Sources Γ (sourceGroups ds), Sources.Covers src ∧
      SourcesSelected b.events (b.localReader ids) b.w.traces block first src := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨src, cover, selected⟩ := sources_of_batch ok.reaches
  exact ⟨src, cover, selected layout.judgments checks.formation.members.typing.view
    b.evaluated replay b.logged setup.good (b.store ids layout setup)
    (imports (List.suffix_refl _) ok (agrees_self Γ))
    (Point.InPrefix.localTypes points ok.reaches layout.points layout.stages
      b.evaluated rfl (packages rfl))⟩

end VLean.K.History.Batch
