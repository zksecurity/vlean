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

/-- Availability at heads used by the Stuck and Normal rules. -/
structure Heads (Γ : Context) : Prop where
  elim : ∀ {i code tail k}, ((7, i :: code :: tail), (1 : F)) ∈ b.events →
    Judgment.Stuck.slotTag code = some k → HasType Γ ((b.localReader ids).slot i)
  point : ∀ {params r code tail}, Judgment.Normal.Active params b.events Judgment.Stuck.const r →
    ((7, cell r.cur 21 :: code :: tail), (1 : F)) ∈ b.events → (code = 0 ∨ code = 3) →
    HasType Γ ((b.localReader ids).slot (cell r.cur 21))
  opaqueHead : ∀ {params r tail},
    Judgment.Normal.Active params b.events Judgment.Stuck.recOpaque r → cell r.cur 165 = 1 →
    ((7, cell r.cur 173 :: 2 :: tail), (1 : F)) ∈ b.events →
    HasType Γ ((b.localReader ids).slot (cell r.cur 173))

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
structure Metadata (Γ : Context) : Prop where
  names : EndToEnd.Pins.Named params ids
  recData : Judgment.Normal.ReadsRecData Γ.1 d b.events
  indData : ∀ {i np ni nc flag rank : F}, ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ b.events →
    Γ.2.indData ((b.localReader ids).slot i) np.val ni.val nc.val flag.val
  ctorOf : ∀ {i family ordinal : F}, ((86, [i, family, ordinal]), (1 : F)) ∈ b.events →
    Γ.2.ctorOf ((b.localReader ids).slot i) ((b.localReader ids).slot family) ordinal.val
  ctorData : ∀ {i np nf rank : F}, ((85, [i, np, nf, rank]), (1 : F)) ∈ b.events →
    Γ.2.ctorData ((b.localReader ids).slot i) np.val nf.val rank.val
  recK : ∀ {i np rank : F}, ((83, [i, np, rank]), (1 : F)) ∈ b.events →
    Γ.2.recK ((b.localReader ids).slot i) np.val rank.val
  items : RecItem.TableAgreement key params b.w.traces b.events log (references log ids.slot)
    (b.ImportedHere ids Γ) Γ

structure Reads (ds : List Declaration) (Γ : Context) extends b.Metadata ids Γ where
  heads : b.Heads ids Γ
  published : Judgment.Grouped.Published d Γ.1 b.events
  member : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events →
    (((81, i :: fields), (1 : F)) ∈ b.events ∨ ((84, i :: fields), (1 : F)) ∈ b.events) →
    b.MemberArity ids ds Γ i u

private theorem slotTag_eq {code : F} {kind : Core.SlotKind}
    (tag : Judgment.Stuck.slotTag code = some kind) : slotMeaning code = kind := by
  unfold Judgment.Stuck.slotTag at tag
  split at tag <;> simp_all [slotMeaning]

theorem declarations (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (reads : b.Reads ids ds Γ)
    (primitive : Judgment.Grouped.ReadsPrimitive d Γ.1 b.events)
    (natOp : Shape.ReadsNatOp d Γ.1 b.events) :
    Judgment.Stuck.ReadsDeclarations Γ d b.events := by
  refine ⟨?_, ?_, ?_, ?_, ?_, reads.recData, reads.indData, ?_, reads.ctorData, reads.recK, ?_⟩
  · intro i code tail k slot tag
    exact (b.published_kind layout setup ok slot (reads.heads.elim slot tag)).1.trans (slotTag_eq tag)
  · intro p r code tail active slot
    constructor
    · intro h
      subst code
      exact (b.published_kind layout setup ok slot (reads.heads.point active slot (.inl rfl))).1
    · intro h
      subst code
      exact (b.published_kind layout setup ok slot (reads.heads.point active slot (.inr rfl))).1
  · intro p r tail active gate slot
    exact (b.published_kind layout setup ok slot (reads.heads.opaqueHead active gate slot)).1
  · intro i tail slot evidence
    have owners := (owned ok.reaches).1
    have typed : HasType Γ ((b.localReader ids).slot i) := by
      rcases evidence with ⟨_, _, _, _, data⟩ | ⟨_, _, ord⟩
      · exact owners.indData _ _ _ _ _ data
      · exact (owners.ctorOf _ _ _ ord).2
    exact (b.published_kind layout setup ok slot typed).2.2 rfl
  · exact Privacy.readsPublic b.evaluated layout.privacy (ok.publicSlots (b.localReader ids).slot _)
  · intro i ind sent
    exact reads.ctorOf sent
  · intro i sent
    refine ⟨primitive sent (by decide), ?_⟩
    exact Bool.eq_false_iff.mpr (fun h => natOp.eliminator sent h rfl)

theorem recursors (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (reads : b.Reads ids ds Γ) (primitive : Judgment.Grouped.ReadsPrimitive d Γ.1 b.events) :
    Judgment.Iota.ReadsRules Γ d b.w.traces b.events := by
  have store := b.store ids layout setup
  obtain ⟨_, replay⟩ := setup.replay
  refine ⟨?_, fun slot data => b.member_universes ids ok (reads.member slot (.inl data)),
    ?_, ?_, reads.ctorOf, ?_⟩
  · intro i np nf rank tail slot data
    have typed := (owned ok.reaches).1.ctorData _ _ _ _ (reads.ctorData data)
    exact (b.published_kind layout setup ok slot typed).1
  · intro i elim fields sent _
    exact primitive sent (by decide)
  · exact Privacy.publicExpr b.evaluated layout.privacy layout.judgments.expressions
      (ok.publicSlots (b.localReader ids).slot _) ok.exprPrivacy
  · exact RecItem.readsRecItem b.evaluated layout.items replay b.logged setup.functional setup.good
      (b.importedHere ids setup ok imports) store.external store.slots reads.items

end VLean.K.History.Batch
