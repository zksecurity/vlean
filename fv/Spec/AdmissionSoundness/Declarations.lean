import Spec.AdmissionSoundness.Trace

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

def slotNames : Names := ⟨ConLeche.Name.num .anonymous, ConLeche.Name.num .anonymous⟩

def formals (s : Store) (i : Cell) :=
  (List.range (s.slot i).u.val).map (ConLeche.Name.num .anonymous)

def template (s : Store) (i e : Cell) :=
  term (declarationNames slotNames (formals s i)) id (s.term e)

def record (s : Store) (i : Cell) : ConLeche.ConstantInfo :=
  let c := s.slot i
  let cv := ⟨slotNames.constant i.val, formals s i, template s i c.ty⟩
  if c.kind = 1 then .defnInfo cv (template s i c.value) .abbrev
  else if c.kind = 2 then .thmInfo cv else .axiomInfo cv

def target (s : Store) (slots : List Cell) : ConLeche.Env :=
  ⟨slots.map (record s), []⟩

-- Syntactic checks on the actual stored templates. 'prior' is the tail at
-- this occurrence, including exactly the earlier slots in the rank ordering.
def PrefixSyntax (s : Store) (slots : List Cell) : Prop :=
  ∀ before i prior, slots = before ++ i :: prior →
    ∀ e, (e = (s.slot i).ty ∨ ((s.slot i).hasValue = 1 ∧ e = (s.slot i).value)) →
      -- added: walk each declared template and read a strictly earlier
      -- ConstType for each constant (and required literal-package head).
      (template s i e).constsResolve (target s prior) = true

-- A prefix interprets every non-axiom, including an opaque, by its checked body.
def Interprets (V : Type _) [ConLeche.SetTheory V] (s : Store) (slots : List Cell)
    (a : Digest → List Nat → V) (M : ConLeche.Name → List Nat → V) : Prop :=
  ∀ k ∈ slots, ∀ vals, M (slotNames.constant k.val) vals =
    if (s.slot k).kind = 0 then a (s.slot k).address vals else
      ConLeche.Sem.eval M (ConLeche.Level.assign (formals s k) vals) ConLeche.σ₀ ConLeche.ρ₀
        (template s k (s.slot k).value)

-- A common interpretation, keyed by axiom address and actual universe values.
-- Only axiom introductions require a member. Later steps retain its value.
def RealizesAxioms (V : Type _) [ConLeche.SetTheory V] (s : Store) (slots : List Cell)
    (a : Digest → List Nat → V) : Prop :=
  ∀ before i prior, slots = before ++ i :: prior → (s.slot i).kind = 0 →
    ∀ m : ConLeche.Model.EnvModel V (target s prior),
    Interprets V s prior a m.M →
    ∀ vals : List Nat, vals.length = (formals s i).length →
    ConLeche.SetTheory.Mem (a (s.slot i).address vals)
      (ConLeche.Sem.eval m.M (ConLeche.Level.assign (formals s i) vals)
        ConLeche.σ₀ ConLeche.ρ₀ (template s i (s.slot i).ty))

end VLean.AdmissionSoundness
