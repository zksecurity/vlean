import Spec.BatchBoundary.PointIdentity
import Spec.AdmissionSoundness.ModelledPrefix

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness

/-- A point admission and its actual exported core. Export occurrence is checked
separately by the boundary rows. -/
structure PointEntry where
  store : Store
  inputs : Inputs store
  slot : Cell
  core : Value
  ordinary : (store.slot slot).kind.val ≤ 3
  admission : Admission store inputs (publications store slot core)

def PointEntry.address (d : PointEntry) : Value := (d.store.slot d.slot).address

/-- A model contains the recorded declaration and its interpretation at every
universe assignment. Resolved body references allow subsequent insertions to
retain the interpretation of a definition or an opaque. -/
def PointEntry.Installed (V : Type _) [ConLeche.SetTheory V] (d : PointEntry)
    (name : Value → ConLeche.Name) (a : Value → List Nat → V)
    (E : ConLeche.Env) (M : ConLeche.Name → List Nat → V) : Prop :=
  let c := d.store.slot d.slot
  let body := batchTemplate d.store name d.slot c.value
  E.find? (name d.address) = some (batchRecord d.store name d.slot) ∧
  ((c.kind = 1 ∨ c.kind = 3) → body.constsResolve E = true) ∧
  ∀ vs, M (name d.address) vs =
    if c.kind = 0 then a d.address vs else if c.kind = 2 then ConLeche.SetTheory.pt else
      ConLeche.Sem.eval M (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀ body

/-- A name already used for a point address belongs to an earlier installation
at that address, under the same realizer. The earlier admission can have a
different local slot, proof and axiom list. -/
def PointHistory (V : Type _) [ConLeche.SetTheory V] (domain : Value → Prop)
    (name : Value → ConLeche.Name) (a : Value → List Nat → V)
    (E : ConLeche.Env) (M : ConLeche.Name → List Nat → V) : Prop :=
  ∀ d : PointEntry, domain d.address → (E.find? (name d.address)).isSome = true →
    ∃ prior : PointEntry, prior.address = d.address ∧ prior.Installed V name a E M

/-- Enable the new local type and definition-body providers at their actual
admission rank. Total store observations and all family providers come from
the prefix. -/
def publishPoints (src : Environment) (s : Store) (slots : List Cell) : Environment :=
  { src with
    constType := fun c u t r => src.constType c u t r ∨ (source s slots).constType c u t r
    constValue := fun c v r => src.constValue c v r ∨ (source s slots).constValue c v r }

/-- The new point's local coordinate has no earlier provider. The total
observations are for an ordinary slot outside the implicit basis. A previously
installed occurrence at its global address may still be present. -/
def OrdinaryCoordinate (src : Environment) (s : Store) (i : Cell) : Prop :=
  (∀ u t r, ¬src.constType i.val u t r) ∧ (∀ v r, ¬src.constValue i.val v r) ∧
  src.kind i.val = (source s []).kind i.val ∧ src.natOpClass i.val = 0 ∧
  src.natAddress i.val = false ∧ src.natCtorAddress i.val = none ∧
  src.boolCtorAddress i.val = none ∧ src.stringAddress i.val = none ∧ src.quotAddress i.val = none

/-- The local part of the ranked core bridge at a point admission. Only lower
provider ranks read by the admission matter. -/
def PointReadsAt (s : Store) (j : Inputs s) (i : Cell) (src : Environment)
    (ds : RecursorRows.Declarations) : Prop :=
  ∀ q, Lt28 q (s.slot i).rank →
    (∀ e t, j.available (.check e t q) → Checked.Check src ds (s.term e) (s.term t)) ∧
    (∀ e t, j.available (.red e t q) → Checked.Red src ds (s.term e) (s.term t)) ∧
    (∀ e t, j.available (.defEq e t 0 q) → Checked.DefEq src ds (s.term e) (s.term t) false)

end VLean.AdmissionSoundness
