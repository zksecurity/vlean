import Proof.K.History.Stage.Columns
import Proof.K.History.Stage.Ranked

/-! The judgment induction at an intermediate stage. A type may already
be available in the current block. Declaration data and rules must still
come from blocks that finished before this one. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl Core Core.Families Core.Admission TermAdmission
open Judgment (references)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {arity : Nat → Nat} {B : Core.Families.Block}
  {roles : Roles} {es : List Core.Families.Entry} {limit : Nat} {last : F}
  {b : Batch key params log}

local notation "obs" => (base Γ ids params log arity)
local notation "targetStage" => (withTypes obs B roles es)
local notation "d" => (b.localReader ids)

theorem Columns.declarations (cols : Columns obs targetStage)
    (classes : targetStage.1.natOpClass = obs.1.natOpClass)
    (h : Judgment.Stuck.RankedDeclarations obs d b.events limit) :
    Judgment.Stuck.RankedDeclarations targetStage d b.events limit where
  kind sent tag := by rw [cols.kind]; exact h.kind sent tag
  pointHead active sent := by rw [cols.kind]; exact h.pointHead active sent
  theoremHead active tag sent := by rw [cols.kind]; exact h.theoremHead active tag sent
  inductiveSlot sent available := by rw [cols.former]; exact h.inductiveSlot sent available
  publicSlot sent := by rw [cols.privateSlot]; exact h.publicSlot sent
  recData := h.recData
  indData := h.indData
  ctorOf := h.ctorOf
  ctorData := h.ctorData
  recK := h.recK
  succ sent := by rw [classes, cols.elim]; exact h.succ sent

theorem Columns.rules (cols : Columns obs targetStage)
    (classes : targetStage.1.natOpClass = obs.1.natOpClass)
    (h : Judgment.Iota.RankedRules obs d b.w.traces b.events limit) :
    Judgment.Iota.RankedRules targetStage d b.w.traces b.events limit where
  constructorSlot read sent := by rw [cols.kind]; exact h.constructorSlot read sent
  universeCount read sent := by rw [cols.arities]; exact h.universeCount read sent
  successor read sent := by rw [classes]; exact h.successor read sent
  publicExpr := h.publicExpr
  ctorOf := h.ctorOf
  recItem := h.recItem

structure Pinned (params : Array F) (log : J0.Log) (ids : Assignment)
    (before after : Context) : Prop where
  literals : Judgment.LiteralTyping.Pins params (references log ids.slot) after.1
  arith : Judgment.Arithmetic.Pins params (references log ids.slot) after.1
  quotient : Judgment.Quotient.Pins params (references log ids.slot) after.1
  classes : after.1.natOpClass = before.1.natOpClass

/-- Only the type read in the current stage changes with the cutoff.
Imports and completed declaration tables are supplied by the prefix. The
rows may observe the implicit addresses that `allow` retains. -/
theorem below_masked {allow : Nat → Bool} (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (recursors : Family.RecData.checkInventory key = true)
    (members : Family.DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds last.val) (past : b.Members ids ds last.val)
    (pending : b.Pending ids Γ arity)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (indices : (B.entries.map (·.constant.index)).Nodup)
    (inside : ∀ e ∈ es, e ∈ B.entries)
    (cols : Columns obs targetStage) (pins : Pinned params log ids obs targetStage) (le : limit ≤ last.val)
    (packages : Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events d
      targetStage log limit (fun i => i ∈ [211,212,213,214,242]))
    (eligible : Judgment.Eligible params b.events d allow limit)
    (prior : ImportsBacked log (Judgment.EntryMeaning (Judgment.masked targetStage allow)
      (references log ids.slot) log) b.events) :
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids)
      (Judgment.masked targetStage allow) limit := by
  obtain ⟨_, replay⟩ := setup.replay
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have reads := b.reads_before ids layout setup ok pending
  have earlier : b.Earlier ids ds limit :=
    fun mem live route lt => points mem live route (lt.trans_le le)
  obtain ⟨decls, rules⟩ := b.ranked_at_finish layout setup arities recursors members
    ok imports points past pending
  have classes : Shape.ReadsNatOp d targetStage.1 b.events := by
    refine ⟨?_, ?_⟩
    · intro i cls elim sent active
      rw [pins.classes]
      exact (reads.operator sent).1.symm
    · intro i cls elim sent active
      rw [cols.elim] at active
      exact (Batch.Reads.classes b ids reads).eliminator sent active
  have mk : Judgment.Quotient.ReadsMkKind targetStage.1 := by
    intro i pin
    rw [cols.quotient] at pin
    rw [cols.kind]
    exact reads.mkKind i pin
  have kinds : Judgment.Equality.SlotKinds targetStage.1 d b.events := by
    intro i code tail sent visible
    simp only [Environment.isDefOrThm, cols.kind] at visible
    exact Batch.Reads.slotKinds b ids reads sent visible
  exact (Judgment.judgments_masked (Γ := targetStage) eligible layout.keys layout.core layout.judgments b.evaluated
    replay b.logged setup.good (b.store ids layout setup) prior
    (fun addr on_ => Batch.eager_of_name (b := b) ok (reads.names 12) addr (eager on_))
    pins.literals pins.arith pins.quotient mk ⟨d, rfl⟩
    (Judgment.LiteralTyping.ReadsSlotType.of_published (slot_type ok.reaches fresh indices inside))
    classes (cols.declarations pins.classes (decls.mono le))
    (fun slot data => by rw [cols.arities]; exact reads.member slot (.inr data))
    (fun slot ctor => by rw [cols.kind] at ctor; exact Batch.Reads.constructor_kind b ids reads slot ctor)
    kinds (cols.rules pins.classes (rules.mono le))
    (Point.InPrefix.localTypes_of_extension (Δ := targetStage) earlier ok.reaches layout.points layout.stages
      b.evaluated (fun _ _ _ _ h => .inl h) packages)
    (Point.InPrefix.localValues (Δ := targetStage) earlier ok.reaches rfl)
    (fun sent _ => by rw [pins.classes]; exact (reads.operator sent).1)).1

/-- The judgments that observe every implicit address. -/
theorem below (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (recursors : Family.RecData.checkInventory key = true)
    (members : Family.DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds last.val) (past : b.Members ids ds last.val)
    (pending : b.Pending ids Γ arity)
    (fresh : ∀ e ∈ B.entries, Fresh Γ e.constant.index)
    (indices : (B.entries.map (·.constant.index)).Nodup)
    (inside : ∀ e ∈ es, e ∈ B.entries)
    (cols : Columns obs targetStage) (pins : Pinned params log ids obs targetStage) (le : limit ≤ last.val)
    (packages : Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events d
      targetStage log limit (fun i => i ∈ [211,212,213,214,242])) :
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) targetStage limit :=
  below_masked layout setup arities recursors members ok imports points past pending fresh indices
    inside cols pins le packages (.all _ _ _ _) (imports (List.suffix_refl _) ok (agrees fresh))

end VLean.K.History.Stage
