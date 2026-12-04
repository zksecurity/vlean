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

-- Membership is keyed by the exported digest. An open set exposes its members
-- on AxiomPrefix, a closed set still commits to the same membership predicate.
structure AxiomSets (s : Store) (j : Inputs s) (b : StoreBuses)
    (member : Digest → Digest → Prop) : Prop where
  zeroStored : s.stored .axiomSet 0
  empty : ∀ addr, ¬member s.emptyAxioms addr
  opened : ∀ id, s.stored .axiomSet id → (s.axiomSet id).openFlag = 1 → ∀ addr,
    member (s.axiomSet id).digest addr ↔ ∃ k chain, b.axiomPrefix id k addr chain
  singleton : ∀ id addr, j.available (.axiomSingleton id addr) → ∀ x,
    member (s.axiomSet id).digest x ↔ x = addr
  union : ∀ out a c d, j.available (.axiomUnion out a c d) → ∀ x,
    member (s.axiomSet out).digest x ↔ member (s.axiomSet a).digest x ∨
      member (s.axiomSet c).digest x ∨ member (s.axiomSet d).digest x

def slotSet (s : Store) (i : Cell) : Digest := (s.axiomSet (s.slot i).axioms).digest

def Included (member : Digest → Digest → Prop) (a b : Digest) : Prop :=
  ∀ addr, member a addr → member b addr

noncomputable def dependencySlice (s : Store) (member : Digest → Digest → Prop)
    (slots : List Cell) (root : Cell) : List Cell :=
  slots.filter fun i => @decide (Included member (slotSet s i) (slotSet s root)) (Classical.propDecidable _)

-- added: each Check, Infer, Red and DefEq provider carries the ID of its
-- proof's axiom set. Distinct providers of a fact may have different sets.
-- At a point admission read AxiomUnion(slot.axioms, slot.axioms, proofSet, 0)
-- alongside the existing judgment lookup.
def supportedInputs (s : Store) (j : Inputs s) (support : Fact → Cell → Prop) (i : Cell) : Inputs s :=
  { j with available := fun f => j.available f ∧ match f with
      | .check .. | .infer .. | .red .. | .defEq .. =>
        ∃ set, support f set ∧ j.available (.axiomUnion (s.slot i).axioms (s.slot i).axioms set 0)
      | _ => True }

-- The same proof can be replayed whenever the earlier providers whose axiom
-- sets it needs are present. This is a syntactic bridge, quantified over
-- arbitrary subsets of the real slots. Its derivations have no model premise.
def SupportedCoreMessages (s : Store) (j : Inputs s) (slots : List Cell)
    (member : Digest → Digest → Prop) (support : Fact → Cell → Prop) : Prop :=
  ∀ prior : List Cell, prior.Sublist slots → ∀ f set, j.available f → support f set →
    (let reads := fun r : Cell => ∀ i ∈ slots, (s.slot i).rank.val < r.val →
      Included member (slotSet s i) (s.axiomSet set).digest → i ∈ prior
     match f with
     | .check e t r => reads r → Ranged r ∧ CoreSoundness.Check (source s prior) (s.term e) (s.term t)
     | .infer e t r => reads r → Ranged r ∧ CoreSoundness.Infer (source s prior) (s.term e) (s.term t)
     | .red e t r => reads r → Ranged r ∧ Core.Red (source s prior) (s.term e) (s.term t)
     | .defEq e t mode r => reads r → Ranged r ∧
         CoreSoundness.DefEq (source s prior) (s.term e) (s.term t) (mode == 1)
     | _ => True)

def SupportedRows (s : Store) (j : Inputs s) (slots : List Cell) (support : Fact → Cell → Prop) : Prop :=
  ∀ i ∈ slots, ∃ core, Admission s (supportedInputs s j support i) (publications s i core)

-- Replaying one enabled core read at the consuming declaration's set. The
-- prefix may contain other slots; it must contain every earlier slot whose
-- exported set is included in the consumer's set.
def LocalRead (s : Store) (slots : List Cell) (member : Digest → Digest → Prop)
    (consumerSet : Digest) (f : Fact) : Prop :=
  ∀ prior : List Cell, prior.Sublist slots →
    let keep := fun r : Cell => ∀ k ∈ slots, (s.slot k).rank.val < r.val →
      Included member (slotSet s k) consumerSet → k ∈ prior
    match f with
    | .check e t r => keep r → Ranged r ∧ CoreSoundness.Check (source s prior) (s.term e) (s.term t)
    | .infer e t r => keep r → Ranged r ∧ CoreSoundness.Infer (source s prior) (s.term e) (s.term t)
    | .red e t r => keep r → Ranged r ∧ Core.Red (source s prior) (s.term e) (s.term t)
    | .defEq e t mode r => keep r → Ranged r ∧
        CoreSoundness.DefEq (source s prior) (s.term e) (s.term t) (mode == 1)
    | _ => True

-- Reuse the admission row to select its enabled reads, including its optional
-- conversions. The lookup payloads and available facts are those of j.
def LocalCoreMessages (s : Store) (j : Inputs s) (slots : List Cell)
    (member : Digest → Digest → Prop) : Prop :=
  ∀ i ∈ slots, ∃ core, Admission s
    { j with available := fun f => j.available f ∧ LocalRead s slots member (slotSet s i) f }
    (publications s i core)

-- The caller supplies a value only under membership in the root's digest.
-- No condition is imposed on the realizability of any outside axiom.
def LocalRealizers (V : Type _) [ConLeche.SetTheory V] (s : Store) (ks : List Cell)
    (member : Digest → Digest → Prop) (root : Cell) (a : Digest → List Nat → V) : Prop :=
  ∀ before i prior, ks = before ++ i :: prior → (s.slot i).kind = 0 →
    member (slotSet s root) (s.slot i).address → ∀ m : ConLeche.Model.EnvModel V (target s prior),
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
