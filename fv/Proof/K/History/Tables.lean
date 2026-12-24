import Proof.K.History.Arity
import Proof.K.History.PublishedKinds
import Proof.K.History.Public
import Proof.K.History.PublishedPins
import Proof.EndToEnd.Readback.Assignment
import Proof.K.RecItem
import Proof.TermAdmission.Ownership

/-! Recover the observations used by the Stuck and recursor rules from
the declaration tables. A slot lookup alone does not imply publication.
For example a theorem admission reads its own slot before its proof is checked. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open Judgment (references)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log) (ids : Assignment)

theorem store (layout : Layout key) (setup : Setup params log) :
    Judgment.StoreFacts (b.localReader ids) (references log ids.slot) log b.w.traces b.events := by
  obtain ⟨_, replay⟩ := setup.replay
  exact Judgment.storeFacts_of_batch layout.judgments b.evaluated replay b.logged setup.good ids.slot

/-- Only consider entries actually used by this batch. The physical
producer and the semantic interpretation describe the same CORE. -/
def ImportedHere (Γ : Context) (e : Entry) : Prop :=
  Produced key params log e ∧ Judgment.EntryMeaning Γ (references log ids.slot) log e ∧
  ∃ msg, (((41, msg), (1 : F)) ∈ b.events ∨ ((119, msg), (-1 : F)) ∈ b.events) ∧
    Entry.Opens log (msg.drop 1) e

theorem importedHere (setup : Setup params log) (ok : Admitted ids log ds Γ)
    (imports : Supplies ids log ds b.events) : ImportsBacked log (b.ImportedHere ids Γ) b.events := by
  have semantics := imports (List.suffix_refl _) ok (agrees_self _)
  constructor
  · intro msg sent
    obtain ⟨e, opening, produced⟩ := b.producers.1 msg sent
    exact ⟨e, opening, produced, (semantics.1 msg sent).read setup.good opening,
      msg, .inl sent, opening⟩
  · intro msg sent
    obtain ⟨e, opening, produced⟩ := b.producers.2 msg sent
    exact ⟨e, opening, produced, (semantics.2 msg sent).read setup.good opening,
      msg, .inr sent, opening⟩

local notation "d" => (b.localReader ids)

/-- Sources of the arity of a slot used as a recursor or an inductive.
A local member can be read from its installed declaration. An imported
member can be read directly from the authenticated interface. -/
def MemberArity (ds : List Declaration) (Γ : Context) (i u : F) : Prop :=
  (∃ type, GroupedExport.Declared ds ((b.localReader ids).slot i) u.val type) ∨
    ∃ e hash, b.ImportedHere ids Γ e ∧ Address.read b.w.traces i = e.address ∧
      Slot.TypeOpening log e.info u hash

theorem member_universes (ok : Admitted ids log ds Γ) {i u : F}
    (source : b.MemberArity ids ds Γ i u) :
    Γ.2.universeCount ((b.localReader ids).slot i) = u.val := by
  rcases source with ⟨type, installed⟩ | ⟨e, hash, imported, addr, opened⟩
  · have t : Γ.1.constType ((b.localReader ids).slot i) u.val type 0 :=
      (FamilySoundness.NestedPublicContextFold.admits_inv ok.reaches).1 _ installed.fact
    exact arity_of_admits ok.reaches t
  · change Γ.2.universeCount (ids.slot (Address.read b.w.traces i)) = u.val
    rw [addr]
    exact arity_of_admits ok.reaches (imported.2.1.type opened)

/-- The outstanding declaration data. Rule items here are indexed by
authenticated local rows or actual earlier entries. -/
structure Metadata (Γ : Context) (target : Context := Γ) : Prop where
  names : EndToEnd.Pins.Named params ids
  recData : Judgment.Normal.ReadsRecData target.1 d b.events
  indData : ∀ {i np ni nc flag rank : F}, ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ b.events →
    target.2.indData ((b.localReader ids).slot i) np.val ni.val nc.val flag.val
  ctorOf : ∀ {i family ordinal : F}, ((86, [i, family, ordinal]), (1 : F)) ∈ b.events →
    target.2.ctorOf ((b.localReader ids).slot i) ((b.localReader ids).slot family) ordinal.val
  ctorData : ∀ {i np nf rank : F}, ((85, [i, np, nf, rank]), (1 : F)) ∈ b.events →
    target.2.ctorData ((b.localReader ids).slot i) np.val nf.val rank.val
  recK : ∀ {i np rank : F}, ((83, [i, np, rank]), (1 : F)) ∈ b.events →
    target.2.recK ((b.localReader ids).slot i) np.val rank.val
  items : RecItem.TableAgreement key params b.w.traces b.events log (references log ids.slot)
    (b.ImportedHere ids Γ) target

/-- Observations at a cut. Types and values come from the admitted
prefix. Total tests can also inspect slots used by later declarations. -/
structure Reads (Γ Δ : Context) extends b.Metadata ids Γ Δ where
  agreement : Agrees Γ Δ
  types : Δ.1.constType = Γ.1.constType
  values : Δ.1.constValue = Γ.1.constValue
  eager : Δ.1.eagerReduce = Γ.1.eagerReduce
  mkKind : Judgment.Quotient.ReadsMkKind Δ.1
  publicSlots : Privacy.PublicSlots Δ.1 (b.localReader ids).slot b.w.traces
  exprPrivacy : Privacy.ExprPrivacy Δ
  kind : ∀ {i code tail}, ((7, i :: code :: tail), (1 : F)) ∈ b.events →
    Δ.1.kind ((b.localReader ids).slot i) = slotMeaning code
  inductiveSlot : ∀ {i tail}, ((7, i :: 4 :: tail), (1 : F)) ∈ b.events →
    Δ.2.isInd ((b.localReader ids).slot i) = true
  operator : ∀ {i cls elim}, ((147, [i, cls, elim]), (1 : F)) ∈ b.events →
    Δ.1.natOpClass ((b.localReader ids).slot i) = cls.val ∧
    Δ.1.eliminator ((b.localReader ids).slot i) = (elim != 0)
  member : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events →
    (((81, i :: fields), (1 : F)) ∈ b.events ∨ ((84, i :: fields), (1 : F)) ∈ b.events) →
    Δ.2.universeCount ((b.localReader ids).slot i) = u.val

variable {Δ : Context}

theorem Reads.classes (reads : b.Reads ids Γ Δ) : Shape.ReadsNatOp d Δ.1 b.events := by
  refine ⟨fun sent _ => (reads.operator sent).1.symm, ?_⟩
  intro i cls elim sent active
  rw [(reads.operator sent).2] at active
  exact bne_iff_ne.mp active

theorem Reads.constructor_kind (reads : b.Reads ids Γ Δ) {i code : F} {tail : List F}
    (slot : ((7, i :: code :: tail), (1 : F)) ∈ b.events)
    (ctor : Δ.1.kind ((b.localReader ids).slot i) = .ctorSlot) : code = 5 := by
  rw [reads.kind slot] at ctor
  unfold slotMeaning at ctor
  split at ctor <;> first | contradiction | exact Fin.ext (by assumption)

theorem Reads.slotKinds (reads : b.Reads ids Γ Δ) :
    Judgment.Equality.SlotKinds Δ.1 d b.events := by
  intro i code tail slot visible
  simp only [Core.Environment.isDefOrThm, reads.kind slot] at visible
  unfold slotMeaning at visible
  split at visible <;> try contradiction
  all_goals
    rename_i h
    split at h <;> first | contradiction | exact .inl (Fin.ext (by assumption)) | exact .inr (Fin.ext (by assumption))

private theorem slotTag_eq {code : F} {kind : Core.SlotKind}
    (tag : Judgment.Stuck.slotTag code = some kind) : slotMeaning code = kind := by
  unfold Judgment.Stuck.slotTag at tag
  split at tag <;> simp_all [slotMeaning]

theorem declarations (layout : Layout key) (reads : b.Reads ids Γ Δ) :
    Judgment.Stuck.ReadsDeclarations Δ d b.events := by
  refine ⟨?_, ?_, ?_, fun slot _ => reads.inductiveSlot slot, ?_, reads.recData, reads.indData,
    fun sent => reads.ctorOf sent, reads.ctorData, reads.recK, ?_⟩
  · intro i code tail k slot tag
    exact (reads.kind slot).trans (slotTag_eq tag)
  · intro p r code tail _ slot
    rw [reads.kind slot]
    exact ⟨fun h => h ▸ rfl, fun h => h ▸ rfl⟩
  · intro p r tail _ _ slot
    exact reads.kind slot
  · exact Privacy.readsPublic b.evaluated layout.privacy reads.publicSlots
  · intro i sent
    have facts := reads.operator sent
    exact ⟨facts.1, facts.2⟩

theorem recursors (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (reads : b.Reads ids Γ Δ) : Judgment.Iota.ReadsRules Δ d b.w.traces b.events := by
  have store := b.store ids layout setup
  obtain ⟨_, replay⟩ := setup.replay
  refine ⟨?_, fun slot data => reads.member slot (.inl data),
    ?_, ?_, reads.ctorOf, ?_⟩
  · intro i np nf rank tail slot _
    exact reads.kind slot
  · intro i elim fields sent _
    exact (reads.operator sent).1
  · exact Privacy.publicExpr b.evaluated layout.privacy layout.judgments.expressions
      reads.publicSlots reads.exprPrivacy
  · exact RecItem.readsRecItem b.evaluated layout.items replay b.logged setup.functional setup.good
      (b.importedHere ids setup ok imports) store.external store.slots reads.items

end VLean.K.History.Batch
