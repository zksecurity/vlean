import Spec.BatchBoundary.PointPrefix
import Spec.Rules.BatchBoundary
import Spec.AdmissionSoundness.Dependencies

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.AdmissionRules.Boundary VLean.Core VLean.CoreSoundness

/-- Only the bindings supplied by enabled import openings are visible to the
core. A type and a definition body can be enabled independently. -/
def importSource (s : Store) (j : Inputs s) : Environment :=
  { source s [] with
    constType := fun c u t r => ∃ i : Cell, i.val = c ∧ (s.slot i).rank = 0 ∧
      (s.slot i).u.val = u ∧ s.term (s.slot i).ty = t ∧ r = 0 ∧
      j.available (.constType i (s.slot i).u (s.slot i).ty 0)
    constValue := fun c v r => ∃ i : Cell, i.val = c ∧ (s.slot i).rank = 0 ∧
      s.term (s.slot i).value = v ∧ r = 0 ∧ j.available (.constValue i (s.slot i).value 0) }

/-- Declaration exports of earlier batches keep the producer's store, admission
row and complete public core. The occurrence check belongs to its own batch. -/
def CertifiedPoint (V : Type _) [ConLeche.SetTheory V] (name : Value → ConLeche.Name)
    (a : Value → List Nat → V) (p : ModelledPrefix V) (v : Value) : Prop :=
  ∃ d : PointEntry, d.core = v ∧ d.Installed V name a p.env p.model.M

/-- A point batch has one admission for each positive-rank slot. Rank zero is
reserved for the slots imported at the boundary. All slots are ordinary and
outside the reserved signatures. The local list is in decreasing rank order. -/
structure PointBatchRows (s : Store) (j : Inputs s) (locals : List Cell) : Prop where
  ordinary : ∀ i, s.stored .slot i → (s.slot i).kind.val ≤ 3 ∧ unpinned s i
  exactSlots : ∀ i, i ∈ locals ↔ s.stored .slot i ∧ (s.slot i).rank ≠ 0
  distinct : locals.Nodup
  ranked : locals.Pairwise (fun i k => (s.slot k).rank.val ≤ (s.slot i).rank.val)
  admission : ∀ i ∈ locals, ∃ v, Admission s j (publications s i v)

/-- The global core bridge on a batch prefix with all imported bindings.
A witness supplies the actual four kinds of derivation on any sublist that
contains the local providers below the read's rank. -/
def BatchCoreMessages (s : Store) (j : Inputs s) (locals : List Cell) : Prop :=
  ∀ (prior : List Cell) (r : Cell), prior.Sublist locals → (∀ i ∈ locals, (s.slot i).rank.val < r.val → i ∈ prior) →
    let src := publishPoints (importSource s j) s prior
    (∀ e t, j.available (.check e t r) → Ranged r ∧ pointJudgments src (.check (s.term e) (s.term t))) ∧
    (∀ e t, j.available (.infer e t r) → Ranged r ∧ pointJudgments src (.infer (s.term e) (s.term t))) ∧
    (∀ e t, j.available (.red e t r) → Ranged r ∧ pointJudgments src (.red (s.term e) (s.term t))) ∧
    (∀ e t k, j.available (.defEq e t k r) → Ranged r ∧ pointJudgments src (.defeq (s.term e) (s.term t) (k == 1)))

/-- An axiom value is required at its type in prefixes interpreting the actual
import cores and preceding locals with this same realizer. -/
def BatchRealizers (V : Type _) [ConLeche.SetTheory V] (base : ModelledPrefix V) (s : Store) (j : Inputs s)
    (locals : List Cell) (ins : List Occurrence) (name : Value → ConLeche.Name)
    (a : Value → List Nat → V) : Prop :=
  ∀ before i prior, locals = before ++ i :: prior → (s.slot i).kind = 0 →
    ∀ p : ModelledPrefix V, ConLeche.Sem.AgreeOn base.env base.model.M p.model.M →
      (∀ n, (base.env.find? n).isSome = true → p.env.find? n = base.env.find? n) →
      (∀ id v, Occurrence.declaration id v ∈ ins → CertifiedPoint V name a p v) →
      (∀ k ∈ prior, ∀ v, Admission s j (publications s k v) → CertifiedPoint V name a p v) →
      ∀ vs, vs.length = (formals s i).length → ConLeche.SetTheory.Mem (a (s.slot i).address vs)
        (ConLeche.Sem.eval p.model.M (ConLeche.Level.assign (formals s i) vs)
          ConLeche.σ₀ ConLeche.ρ₀ (batchTemplate s name i (s.slot i).ty))

end VLean.AdmissionSoundness
