import Spec.AdmissionSoundness.Declarations

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

-- judgment.rs opening(true, ..) provides its five judgments at rank zero.
def NoJudgmentImports (s : Store) (j : Inputs s) : Prop :=
  (∀ e t, ¬j.available (.check e t 0)) ∧ (∀ e t, ¬j.available (.infer e t 0)) ∧
  (∀ e t, ¬j.available (.red e t 0)) ∧ (∀ e t mode, ¬j.available (.defEq e t mode 0)) ∧
  (∀ a k b l, ¬j.available (.leq a k b l 0))

def PublishedTypesInhabited (V : Type _) [ConLeche.SetTheory V] (s : Store) (j : Inputs s)
    (M : ConLeche.Name → List Nat → V) : Prop :=
  ∀ i u t r, j.available (.constType i u t r) → ∀ vals : List Nat, vals.length = u.val →
    ConLeche.SetTheory.Mem (M (slotNames.constant i.val) vals)
      (ConLeche.Sem.eval M (ConLeche.Level.assign (formals s i) vals)
        ConLeche.σ₀ ConLeche.ρ₀ (template s i t))

def slotSet (s : Store) (i : Cell) : List Value := (s.axiomSet (s.slot i).axioms).members

def dependencySlice (s : Store) (slots : List Cell) (root : Cell) : List Cell :=
  slots.filter fun i => (slotSet s i).all fun addr => (slotSet s root).contains addr

-- Replaying one enabled core read at the consuming declaration's set. The
-- prefix may contain other slots; it must contain every earlier slot whose
-- exported set is included in the consumer's set.
def LocalRead (s : Store) (slots : List Cell)
    (consumerSet : List Value) (f : Fact) : Prop :=
  ∀ prior : List Cell, prior.Sublist slots →
    let keep := fun r : Cell => ∀ k ∈ slots, (s.slot k).rank.val < r.val →
      slotSet s k ⊆ consumerSet → k ∈ prior
    match f with
    | .check e t r => keep r → Ranged r ∧ pointJudgments (source s prior) (.check (s.term e) (s.term t))
    | .infer e t r => keep r → Ranged r ∧ pointJudgments (source s prior) (.infer (s.term e) (s.term t))
    | .red e t r => keep r → Ranged r ∧ pointJudgments (source s prior) (.red (s.term e) (s.term t))
    | .defEq e t mode r => keep r → Ranged r ∧
        pointJudgments (source s prior) (.defeq (s.term e) (s.term t) (mode == 1))
    | _ => True

-- The witness records which enabled reads of the point row, including optional
-- conversions, replay on a slice. PointLocality.messages proves this property
-- for every valid point trace from the global CoreMessages bridge.
def LocalCoreMessages (s : Store) (j : Inputs s) (slots : List Cell) : Prop :=
  ∀ i ∈ slots, ∃ core, Admission s
    { j with available := fun f => j.available f ∧ LocalRead s slots (slotSet s i) f }
    (publications s i core)

-- The caller supplies a value only under membership in the root's set.
-- No condition is imposed on the realizability of any outside axiom.
def LocalRealizers (V : Type _) [ConLeche.SetTheory V] (s : Store) (ks : List Cell)
    (root : Cell) (a : Value → List Nat → V) : Prop :=
  ∀ before i prior, ks = before ++ i :: prior → (s.slot i).kind = 0 →
    (s.slot i).address ∈ slotSet s root → ∀ m : ConLeche.Model.EnvModel V (target s prior),
    Interprets V s prior a m.M → ∀ vals : List Nat, vals.length = (formals s i).length →
    ConLeche.SetTheory.Mem (a (s.slot i).address vals)
      (ConLeche.Sem.eval m.M (ConLeche.Level.assign (formals s i) vals)
        ConLeche.σ₀ ConLeche.ρ₀ (template s i (s.slot i).ty))

-- d.{u} := Sort u, axiom P : d.{0}, alias := P, axiom q : alias,
-- then a theorem and an opaque with declared type P and body q.
def ConversionExample (s : Store) (j : Inputs s) (slots : List Cell) : Prop :=
  ∃ d p alias q th op d0 prop aType pTerm,
    [d,p,alias,q,th,op].Nodup ∧ (∀ i ∈ [d,p,alias,q,th,op], i ∈ slots) ∧
    (s.slot d).kind = 1 ∧ (s.slot d).u = 1 ∧ s.term (s.slot d).value = .sort (.param 0) ∧
    (s.slot p).kind = 0 ∧ (s.slot p).ty = d0 ∧ s.term d0 = .const d.val [.zero] ∧
    (s.slot alias).kind = 1 ∧ (s.slot alias).ty = d0 ∧ (s.slot alias).value = pTerm ∧
    s.term pTerm = .const p.val [] ∧ (s.slot q).kind = 0 ∧ (s.slot q).ty = aType ∧
    s.term aType = .const alias.val [] ∧ (s.slot th).kind = 2 ∧ (s.slot op).kind = 3 ∧
    (s.slot th).rank = (s.slot op).rank ∧
    (∀ i ∈ [th,op], (s.slot i).ty = pTerm ∧ s.term (s.slot i).value = .const q.val [] ∧
      ∀ t r, j.available (.check (s.slot i).value t r) → t = aType) ∧
    (∀ t r, j.available (.check pTerm t r) → t = d0) ∧
    s.term prop = .sort .zero ∧ (∃ r, j.available (.red d0 prop r)) ∧
    (∃ r, j.available (.red aType pTerm r)) ∧ (∃ r, j.available (.defEq aType pTerm 0 r))

end VLean.AdmissionSoundness
