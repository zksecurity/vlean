import Proof.K.Judgment.Stuck.Premises
import Proof.K.Judgment.Normal.Ranked

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Core Core.Families Expressions
open Normal (Active)

structure RankedDeclarations (Γ : Context) (d : Decoders) (events : List Event) (limit : Nat) : Prop where
  kind : ∀ {i code tail kind}, ((7, i :: code :: tail), (1 : F)) ∈ events →
    slotTag code = some kind → Γ.1.kind (d.slot i) = kind
  /-- An admission row reads its own slot before publication. Only
  request these point kinds at a Stuck row that uses the head. -/
  pointHead : ∀ {params r code tail}, Active params events const r →
    ((7, cell r.cur 21 :: code :: tail), (1 : F)) ∈ events →
    (code = 0 → Γ.1.kind (d.slot (cell r.cur 21)) = .axiomSlot) ∧
    (code = 3 → Γ.1.kind (d.slot (cell r.cur 21)) = .opaqueSlot)
  theoremHead : ∀ {params r tail}, Active params events recOpaque r → cell r.cur 165 = 1 →
    ((7, cell r.cur 173 :: 2 :: tail), (1 : F)) ∈ events →
    Γ.1.kind (d.slot (cell r.cur 173)) = .theoremSlot
  /-- A slot of a future family can already be in the store. A published
  inductive or constructor fact identifies the family used by these rows. -/
  inductiveSlot : ∀ {i tail}, ((7, i :: 4 :: tail), (1 : F)) ∈ events →
    ((∃ np ni nc flag, Γ.2.indData (d.slot i) np ni nc flag) ∨
      ∃ ctor ordinal, Γ.2.ctorOf ctor (d.slot i) ordinal) →
    Γ.2.isInd (d.slot i) = true
  publicSlot : Normal.ReadsPublic Γ.1 d events
  recData : Normal.RankedRecData Γ.1 d events limit
  indData : ∀ {i np ni nc flag rank : F}, ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧ (rank.val < limit → Γ.2.indData (d.slot i) np.val ni.val nc.val flag.val)
  ctorOf : ∀ {i ind : F}, ((86, [i, ind, 0]), (1 : F)) ∈ events →
    EarlierCtor events limit i → Γ.2.ctorOf (d.slot i) (d.slot ind) 0
  ctorData : ∀ {i np nf rank : F}, ((85, [i, np, nf, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧ (rank.val < limit → Γ.2.ctorData (d.slot i) np.val nf.val rank.val)
  recK : ∀ {i np rank : F}, ((83, [i, np, rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧ (rank.val < limit → Γ.2.recK (d.slot i) np.val rank.val)
  succ : ∀ {i : F}, ((147, [i, 15, 0]), (1 : F)) ∈ events →
    Γ.1.natOpClass (d.slot i) = 15 ∧ Γ.1.eliminator (d.slot i) = false

theorem RankedDeclarations.mono {Γ : Context} {d : Decoders} {events : List Event} {m n : Nat}
    (h : RankedDeclarations Γ d events n) (le : m ≤ n) : RankedDeclarations Γ d events m where
  kind := h.kind
  pointHead := h.pointHead
  theoremHead := h.theoremHead
  inductiveSlot := h.inductiveSlot
  publicSlot := h.publicSlot
  recData := Normal.RankedRecData.mono h.recData le
  indData sent := ⟨(h.indData sent).1, fun lt => (h.indData sent).2 (lt.trans_le le)⟩
  ctorOf sent earlier := h.ctorOf sent (earlier.mono le)
  ctorData sent := ⟨(h.ctorData sent).1, fun lt => (h.ctorData sent).2 (lt.trans_le le)⟩
  recK sent := ⟨(h.recK sent).1, fun lt => (h.recK sent).2 (lt.trans_le le)⟩
  succ := h.succ

end VLean.K.Judgment.Stuck
