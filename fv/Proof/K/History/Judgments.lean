import Proof.K.History.Observations
import Proof.K.History.Tables
import Proof.K.History.PointKinds

/-! The shared name assignment and the current admitted prefix determine
the literal, arithmetic, quotient and eager reduction observations. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl EndToEnd Core.Admission
open Core.Families (Context)
open Judgment (references decoder)
open ExportCore (Route ProviderRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} {limit : Nat}
  (b : Batch key params log) (ids : Assignment)

variable {Δ : Context}

private theorem pin {start : Nat} {α : Type} {value : α} {observe : Core.Environment → Nat → α}
    (types : Δ.1.constType = Γ.1.constType)
    (ag : ∀ i, TermAdmission.HasType Γ i → observe Δ.1 i = observe Γ.1 i)
    (h : Judgment.LiteralTyping.PublishedPin params (references log ids.slot) Γ.1 start
      fun i => observe Γ.1 i = value) :
    Judgment.LiteralTyping.PublishedPin params (references log ids.slot) Δ.1 start
      fun i => observe Δ.1 i = value := by
  intro u t rank published
  rw [types] at published
  exact (ag _ ⟨_, _, _, published⟩).trans (h published)

theorem below_masked {allow : Nat → Bool} (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds limit) (packages : b.Blocks ids Γ limit)
    (reads : b.Reads ids Γ Δ) (eligible : Judgment.Eligible params b.events (b.localReader ids) allow limit)
    (past : ImportsBacked log (Judgment.EntryMeaning (Judgment.masked Δ allow)
      (references log ids.slot) log) b.events) :
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) (Judgment.masked Δ allow) limit := by
  obtain ⟨_, replay⟩ := setup.replay
  have types : ∀ i u t rank, Δ.1.constType i u t rank → Δ.1.slotType i = t := by
    intro i u t rank ty
    rw [reads.types] at ty
    exact (reads.agreement.slotType _ ⟨u, t, rank, ty⟩).trans
      (FamilySoundness.NestedPublicContextFold.admits_slotType ok.reaches i u t rank ty)
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have name := reads.names
  have primitive := reads.names.primitive
  have literals := ok.pins_of_names (params := params) (name 0) (name 1) (name 2) (name 5)
    (name 6) (name 7) (name 8) (name 9) (name 10)
  have quotient := ok.quotPins_of_names (params := params) (name 28) (name 29) (name 30)
  have arithmetic := ok.arithmetic_of_names (params := params) (name 3) (name 4) primitive
  have store := b.store ids layout setup
  have ag := reads.agreement
  have ops : Judgment.Grouped.ReadsPrimitive (b.localReader ids) Δ.1 b.events :=
    fun sent _ => (reads.operator sent).1
  have lit : Judgment.LiteralTyping.Pins params (references log ids.slot) Δ.1 :=
    ⟨pin ids (observe := Core.Environment.natAddress) reads.types ag.natAddress literals.nat,
     pin ids (observe := Core.Environment.natCtorAddress) reads.types ag.natCtorAddress literals.zero,
     pin ids (observe := Core.Environment.natCtorAddress) reads.types ag.natCtorAddress literals.succ,
     pin ids (observe := Core.Environment.stringAddress) reads.types ag.stringAddress literals.string,
     pin ids (observe := Core.Environment.stringAddress) reads.types ag.stringAddress literals.ofList,
     pin ids (observe := Core.Environment.stringAddress) reads.types ag.stringAddress literals.char,
     pin ids (observe := Core.Environment.stringAddress) reads.types ag.stringAddress literals.charOfNat,
     pin ids (observe := Core.Environment.stringAddress) reads.types ag.stringAddress literals.listNil,
     pin ids (observe := Core.Environment.stringAddress) reads.types ag.stringAddress literals.listCons⟩
  have arith : Judgment.Arithmetic.Pins params (references log ids.slot) Δ.1 :=
    ⟨pin ids (observe := Core.Environment.boolCtorAddress) reads.types ag.boolCtorAddress arithmetic.boolTrue,
     pin ids (observe := Core.Environment.boolCtorAddress) reads.types ag.boolCtorAddress arithmetic.boolFalse,
     fun h => pin ids (observe := Core.Environment.natOpClass) reads.types ag.natOpClass (arithmetic.operator h)⟩
  have quot : Judgment.Quotient.Pins params (references log ids.slot) Δ.1 :=
    ⟨pin ids (observe := Core.Environment.quotAddress) reads.types ag.quotAddress quotient.mkAddr,
     pin ids (observe := Core.Environment.quotAddress) reads.types ag.quotAddress quotient.lift,
     pin ids (observe := Core.Environment.quotAddress) reads.types ag.quotAddress quotient.ind⟩
  exact (Judgment.judgments_masked (Γ := Δ) eligible layout.keys layout.core layout.judgments b.evaluated
    replay b.logged setup.good store past
    (fun addr eager => eager_of_name (b := b) ok (name 12) addr (by rwa [← reads.eager]))
    lit arith quot reads.mkKind
    ⟨b.localReader ids, rfl⟩ (Judgment.LiteralTyping.ReadsSlotType.of_published types)
    (Reads.classes b ids reads)
    ((b.declarations ids layout reads).atCut b.evaluated layout.judgments.projection)
    (fun slot data => reads.member slot (.inr data)) (Reads.constructor_kind b ids reads)
    (Reads.slotKinds b ids reads) (b.recursors ids layout setup ok imports reads).atCut
    (Point.InPrefix.localTypes points ok.reaches layout.points layout.stages b.evaluated reads.types
      (packages reads.types))
    (Point.InPrefix.localValues points ok.reaches reads.values) ops).1

theorem below (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds limit) (packages : b.Blocks ids Γ limit)
    (reads : b.Reads ids Γ Δ) :
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) Δ limit :=
  b.below_masked ids layout setup ok imports points packages reads
    (Judgment.Eligible.all _ _ _ _) (imports (List.suffix_refl _) ok reads.agreement)

theorem fact {route : Route} {a : Air} {r : Frame} {out : List Event}
    {bus : Nat} {index : F} {core : J0.Digest}
    (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (selected : route.air ∈ [37,39,41,43,45])
    (closed : CoreSoundness.Locality.Closed Γ.1 Γ.2 (TermAdmission.HasType Γ)) (ag : Agrees Γ Δ)
    (typed : ∀ {i code tail}, ((7, i :: code :: tail), (1 : F)) ∈ b.events →
      TermAdmission.HasType Γ ((b.localReader ids).slot i))
    (rows : Point.Below key params b.w.publicValues b.w.traces b.events
      (b.reading ids) Γ (2 ^ 28)) :
    Backed log (Judgment.EntryMeaning Δ (references log ids.slot) log) core := by
  obtain ⟨_, replay⟩ := setup.replay
  have inv := layout.judgments
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  have store := b.store ids layout setup
  have operands : Judgment.ReadsOperands (b.reading ids)
      (Expressions.readDigest log (references log ids.slot)) b.events :=
    OpenExpr.readsOperands b.evaluated inv.openRows inv.expressions inv.hashes
      inv.owners (OpenExpr.seeds_of_replay replay) b.logged store.agrees setup.good store.external
  have routing := Judgment.Routing.of_batch b.evaluated inv.judgments inv.ranks
  exact ⟨_, provider.core_hash seed b.logged, Judgment.entryMeaning_of_fact layout.keys
    inv.boundary inv.levelFact member provider selected replay b.logged setup.good
    (fun _ exp => fact_agrees closed ag setup.good exp operands
      (kept_expr b.evaluated inv.expressions layout.exprSlots typed)
      (exp.of_rows setup.good operands routing rows))⟩

end VLean.K.History.Batch
