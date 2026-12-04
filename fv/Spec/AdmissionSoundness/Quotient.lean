/-
The quotient package installs over a modeled equality prefix. The four kinds,
universe counts, digests and raw reads are those of rule/quotient.rs and
crates/vlean-hash/src/quotient.rs at c192d6dd, by inspection. The binding
from an authenticated type digest to a decoded template is an assumption.
-/
import Spec.AdmissionSoundness.Trace

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules VLean.CoreSoundness

-- Four circuit roles. Quot.sound is an axiom and has no quotient admission row.
inductive Part where | former | ctor | lift | ind deriving DecidableEq

def kind : Part → Cell | .former => 7 | .ctor => 8 | .lift => 9 | .ind => 10
def qkind : Part → ConLeche.QuotKind | .former => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
def pin (k : Part) := ConLeche.quotPin (qkind k)

def typeHash (s : Store) : Part → Digest
  | .former => s.quot0Type | .ctor => s.quot1Type | .lift => s.quot2Type | .ind => s.quot3Type
def address (s : Store) : Part → Digest
  | .former => s.quot0Address | .ctor => s.quot1Address | .lift => s.quot2Address | .ind => s.quot3Address

-- The type digests computed by vlean_hash::quotient::package() at c192d6dd.
def rustType : Part → Digest
  | .former => #v[0x4afc9ac2, 0x239e6091, 0x6265f39d, 0x4cebaece,
      0x23319169, 0x3e69ce1d, 0x330a1cf8, 0x6bfb7b27]
  | .ctor => #v[0x392fba3d, 0x5e365a18, 0x23e7a0de, 0x3ca09c8e,
      0x1810fd7a, 0x47b2e589, 0x1bf32cf9, 0x311dba55]
  | .lift => #v[0x73e27d27, 0x72956054, 0x13d414c5, 0x31f48861,
      0x6c5eea4b, 0x02fcd525, 0x31de82cd, 0x45f1d55a]
  | .ind => #v[0x02444cce, 0x0639bb85, 0x286f97c2, 0x5dfccad6,
      0x3fd1b088, 0x07b60a90, 0x502d85a1, 0x2f500abe]

def publication (s : Store) (i : Cell) (core : Digest) : List Publication :=
  let c := s.slot i
  [⟨1,.free,.address i c.address⟩,⟨1,.free,.exportCore i core⟩,
   ⟨1,.free,.constType i c.u c.ty c.rank⟩,⟨1,.free,.admitted i c.rank⟩]

def prefixEnv (base : ConLeche.Env) (parts : List Part) : ConLeche.Env :=
  parts.foldl (fun env k => ⟨pin k :: env.consts, env.tables⟩) base

def decoded (s : Store) (names : Names) (i : Cell) (k : Part) : ConLeche.Expr :=
  term (declarationNames names (pin k).toConstantVal.levelParams) id (s.term (s.slot i).ty)

-- Copy the quotient admission row with the extra predecessor read for its
-- generated lift equation. Address and ConstType are existing lookup buses.
def RankedRow (s : Store) (j : Inputs s) (k : Part) (i : Cell) : Prop :=
  (∃ core, Admission s j (publication s i core)) ∧
  -- added: adm_quot_lift reads slot mk of kind 8 at the Quot.mk address, and
  -- ConstType(mk,1,slot(mk).ty,q) with q strictly below its own row rank.
  (k = .lift → ∃ mk q, s.stored .slot mk ∧ (s.slot mk).kind = 8 ∧ j.read (.address mk s.quot1Address) ∧
    j.read (.constType mk 1 (s.slot mk).ty q) ∧ Lt28 q (s.slot i).rank)

structure RankedPackage (s : Store) (j : Inputs s) (slot : Part → Cell) (names : Names)
    (base : ConLeche.Env) (order : List Part) : Prop where
  complete : order.Perm [.former,.ctor,.lift,.ind]
  ranked : order.Pairwise (fun a b => (s.slot (slot a)).rank.val ≤ (s.slot (slot b)).rank.val)
  kinds : ∀ k, (s.slot (slot k)).kind = kind k
  rows : ∀ k, RankedRow s j k (slot k)
  maps : ∀ k, names.constant (slot k).val = (pin k).name
  fresh : ∀ k, base.find? (pin k).name = none
  typePins : ∀ k, typeHash s k = rustType k
  binds : ∀ k, j.available (.exprHash (s.slot (slot k)).ty (rustType k)) →
    (s.slot (slot k)).address = address s k → decoded s names (slot k) k = (pin k).toConstantVal.type
  eqPrefix : ∀ e q, (s.slot e).kind = 4 → j.available (.address e s.eqAddress) →
    j.available (.exprHash (s.slot e).ty s.eqType) → j.available (.constType e 1 (s.slot e).ty q) →
    names.constant e.val = ConLeche.eqName ∧ (base.find? (names.constant e.val)).isSome
  mkProvider : ∀ mk q, (s.slot mk).kind = 8 → j.available (.address mk s.quot1Address) →
    j.available (.constType mk 1 (s.slot mk).ty q) → mk = slot .ctor ∧ q = (s.slot mk).rank
  resolves : ∀ pre k post, order = pre ++ k :: post →
    (decoded s names (slot k) k).constsResolve (prefixEnv base pre)

end VLean.AdmissionSoundness.QuotientPackage
