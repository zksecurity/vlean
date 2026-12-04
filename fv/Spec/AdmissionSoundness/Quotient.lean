/-
A ranked, import-free quotient package over a modeled equality prefix.
Rule reads are from rule/quotient.rs at c192d6dd. QuotientValues.lean supplies
the full declaration and type expected at each read.
-/
import Spec.AdmissionSoundness.Trace

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules VLean.CoreSoundness

def qkind : Part → ConLeche.QuotKind | .former => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
def pin (k : Part) := ConLeche.quotPin (qkind k)

def publication (s : Store) (i : Cell) (core : Value) : List Publication :=
  let c := s.slot i
  [⟨1,.free,.address i c.address⟩,⟨1,.free,.exportCore i core⟩,
   ⟨1,.free,.constType i c.u c.ty c.rank⟩,⟨1,.free,.admitted i c.rank⟩]

def prefixEnv (base : ConLeche.Env) (parts : List Part) : ConLeche.Env :=
  parts.foldl (fun env k => ⟨pin k :: env.consts, env.tables⟩) base

def decoded (s : Store) (names : Names) (i : Cell) (k : Part) : ConLeche.Expr :=
  term (declarationNames names (pin k).toConstantVal.levelParams) id (s.term (s.slot i).ty)

-- Strengthen the quotient admission row with the extra predecessor read for its
-- generated lift equation. Address and ConstType are existing lookup buses.
def RankedRow (s : Store) (j : Inputs s) (k : Part) (i : Cell) : Prop :=
  (∃ core, Admission s j (publication s i core)) ∧
  -- added: adm_quot_lift reads slot mk of kind 8 at the Quot.mk address, and
  -- ConstType(mk,1,slot(mk).ty,q) with q strictly below its own row rank.
  -- Honest exports admit Quot.mk before the eliminator whose computation uses it.
  (k = .lift → ∃ mk q, s.stored .slot mk ∧ (s.slot mk).kind = 8 ∧ j.read (.address mk (memberAddress .ctor)) ∧
    j.read (.constType mk 1 (s.slot mk).ty q) ∧ Lt28 q (s.slot i).rank)

-- Only the published ConstType projection is used in the provider conclusion.
def observed (s : Store) (j : Inputs s) : Core.Environment :=
  { source s [] with
    constType := fun c u t q => ∃ (i ar e r : Cell), i.val = c ∧ ar.val = u ∧
      s.term e = t ∧ r.val = q ∧ j.available (.constType i ar e r) }

-- Every stored slot of lower rank is visible to the core decoder, including
-- ordinary declarations unrelated to the package. Rank filtering reads
-- slot.rank, so this interface covers prefixes with final type providers.
def PackageChecks (s : Store) (j : Inputs s) (slots : List Cell) (slot : Part → Cell) : Prop :=
  ∀ k t q, j.available (.check (s.slot (slot k)).ty t q) → Lt28 q (s.slot (slot k)).rank →
    Ranged q ∧ pointJudgments (source s (slots.filter (fun i => (s.slot i).rank.val < q.val)))
      (.check (s.term (s.slot (slot k)).ty) (s.term t))

structure CheckedPackage (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell) (names : Names)
    (base : ConLeche.Env) (order : List Part)
    (reserved : ConLeche.Name → Option Value) (buses : StoreBuses) : Prop where
  slots : ∃ all : List Cell, (∀ i, i ∈ all ↔ s.stored .slot i) ∧ PackageChecks s j all slot
  complete : order.Perm [.former,.ctor,.lift,.ind]
  ranked : order.Pairwise (fun a b => (s.slot (slot a)).rank.val ≤ (s.slot (slot b)).rank.val)
  kinds : ∀ k, (s.slot (slot k)).kind = kind k
  rows : ∀ k, RankedRow s j k (slot k)
  maps : ∀ k, names.constant (slot k).val = (pin k).name
  fresh : ∀ k, base.find? (pin k).name = none
  equality : s.stored .slot eq ∧ s.declaration eq = eqDeclaration ∧
    names.constant eq.val = ConLeche.eqName ∧ (base.find? ConLeche.eqName).isSome
  admissions : ∀ i, s.stored .slot i → ∀ k, (s.slot i).kind = kind k →
    ∃ core, Admission s j (publication s i core)
  -- Import-free quotient type messages come from the corresponding declaration row.
  producers : ∀ k i u t q, (s.slot i).kind = kind k → j.available (.constType i u t q) →
    ∃ core, Admission s j (publication s i core) ∧
      (⟨1,.free,.constType i u t q⟩ : Publication) ∈ publication s i core
  valid : s.Valid j reserved buses

end VLean.AdmissionSoundness.QuotientPackage
