/-
The quotient package installs over a modeled equality prefix. The four kinds,
universe counts, digests and raw reads are those of rule/quotient.rs and
crates/vlean-hash/src/quotient.rs at c192d6dd, by inspection. The interpreted ExprHash bus, address origins
and the four Rust fixtures are
explicit hypotheses. The equality of the decoded types is a conclusion.
-/
import Spec.AdmissionSoundness.Trace
import Spec.AdmissionSoundness.ExpressionHash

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

-- Mirror of the de Bruijn expressions and positional universes in
-- crates/vlean-hash/src/quotient.rs::build at c192d6dd.
private def b := Expr.bvar
private def app := Expr.app
private def pi := Expr.pi
private def su := Expr.sort (.param 0)
private def sv := Expr.sort (.param 1)
private def prop := Expr.sort .zero
private def relation := pi (b 0) (pi (b 1) prop)
private def bind (body : Expr) := pi su (pi relation body)
private def q (quot α r : Nat) := app (app (.const quot [.param 0]) (b α)) (b r)
private def respects (eq : Nat) := pi (b 3) (pi (b 4) (pi (app (app (b 4) (b 1)) (b 0))
  (app (app (app (.const eq [.param 1]) (b 4)) (app (b 3) (b 2))) (app (b 3) (b 1)))))
def template (eq quot mk : Nat) : Part → Expr
  | .former => bind su
  | .ctor => bind (pi (b 1) (q quot 2 1))
  | .lift => bind (pi sv (pi (pi (b 2) (b 1)) (pi (respects eq) (pi (q quot 4 3) (b 3)))))
  | .ind => bind (pi (pi (q quot 1 0) prop)
      (pi (pi (b 2) (app (b 1) (app (app (app (.const mk [.param 0]) (b 3)) (b 2)) (b 0))))
        (pi (q quot 3 2) (app (b 2) (b 0)))))

def rustEqAddress : Digest := #v[0x1fce7e6a, 0x003340a7, 0x377895d4, 0x1d8aef50,
      0x456b219b, 0x7235ee92, 0x08db2519, 0x42584c2e]
def rustAddress : Part → Digest
  | .former => #v[0x03622d01, 0x51113bbf, 0x3758a692, 0x0c5f9530,
      0x754ef98c, 0x7384ee41, 0x714a8cf5, 0x4b22aca8]
  | .ctor => #v[0x3f5a07b9, 0x632e09d5, 0x5ff56ac7, 0x431eb793,
      0x52cc4cff, 0x0554e551, 0x216164a1, 0x1e6deb89]
  | .lift => #v[0x756fdd83, 0x3267567b, 0x6a6f3ef4, 0x043dfbf5,
      0x0e19c261, 0x22a84114, 0x37955bd0, 0x0ba36d5f]
  | .ind => #v[0x27f293e5, 0x1f8b01d3, 0x60547bce, 0x120922da,
      0x37c9962d, 0x54677adc, 0x5fa5dfcf, 0x5031fc29]

def publication (s : Store) (i : Cell) (core : Digest) : List Publication :=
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
  (k = .lift → ∃ mk q, s.stored .slot mk ∧ (s.slot mk).kind = 8 ∧ j.read (.address mk s.quot1Address) ∧
    j.read (.constType mk 1 (s.slot mk).ty q) ∧ Lt28 q (s.slot i).rank)

def fixtures : List (Expr × Digest) := [.former,.ctor,.lift,.ind].map (fun k =>
  (template (addressNumber rustEqAddress) (addressNumber (rustAddress .former))
    (addressNumber (rustAddress .ctor)) k, rustType k))

def publicName (s : Store) : Part → Digest
  | .former => s.quot0Name | .ctor => s.quot1Name | .lift => s.quot2Name | .ind => s.quot3Name

-- The raw slot kind and address classification used by the quotient consumers.
def observed (s : Store) (j : Inputs s) : Core.Environment :=
  { source s [] with
    kind := fun c => match (s.slot (Fin.ofNat _ c)).kind.val with
      | 5 => .ctorSlot | 6 => .recursorSlot
      | 8 => .quotMkSlot | 9 => .quotLiftSlot | 10 => .quotIndSlot
      | _ => (source s []).kind c
    quotAddress := fun c =>
      let a := (s.slot (Fin.ofNat _ c)).address
      if a = rustAddress .ctor then some .mk else if a = rustAddress .lift then some .lift
      else if a = rustAddress .ind then some .ind else none
    constType := fun c u t q => ∃ (i ar e r : Cell), i.val = c ∧ ar.val = u ∧
      s.term e = t ∧ r.val = q ∧ j.available (.constType i ar e r) }

-- Every stored slot of lower rank is visible to the core decoder, including
-- ordinary declarations unrelated to the package. Rank filtering reads
-- slot.rank, so this interface covers prefixes with final type providers.
def PackageChecks (s : Store) (j : Inputs s) (slots : List Cell) (slot : Part → Cell) : Prop :=
  ∀ k t q, j.available (.check (s.slot (slot k)).ty t q) → Lt28 q (s.slot (slot k)).rank →
    Ranged q ∧ CoreSoundness.Check (source s (slots.filter (fun i => (s.slot i).rank.val < q.val)))
      (s.term (s.slot (slot k)).ty) (s.term t)

structure CheckedPackage (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell) (names : Names)
    (base : ConLeche.Env) (order : List Part) (hash : Expr → Digest) : Prop where
  slots : ∃ all : List Cell, (∀ i, i ∈ all ↔ s.stored .slot i) ∧ PackageChecks s j all slot
  complete : order.Perm [.former,.ctor,.lift,.ind]
  ranked : order.Pairwise (fun a b => (s.slot (slot a)).rank.val ≤ (s.slot (slot b)).rank.val)
  kinds : ∀ k, (s.slot (slot k)).kind = kind k
  rows : ∀ k, RankedRow s j k (slot k)
  maps : ∀ k, names.constant (slot k).val = (pin k).name
  fresh : ∀ k, base.find? (pin k).name = none
  pins : ∀ k, typeHash s k = rustType k ∧ address s k = rustAddress k
  eqPin : s.eqAddress = rustEqAddress
  addresses : ∀ i d, j.available (.address i d) → s.stored .slot i ∧ d = (s.slot i).address
  equality : s.stored .slot eq ∧ s.privateSlot eq = false ∧ (s.slot eq).kind = 4 ∧ (s.slot eq).address = rustEqAddress ∧
    names.constant eq.val = ConLeche.eqName ∧ (base.find? ConLeche.eqName).isSome
  hashes : ExprHashInterpretation s j fixtures hash
  -- Finite address-hash assumptions on declaration preimages (ADDR_*):
  -- the quotient tags determine their role; the pinned Eq preimage is public
  -- and commits to the same name as the supplied Eq declaration.
  addressOrigins : ∀ i, s.stored .slot i →
    ((s.slot i).address = rustEqAddress → (s.slot i).name = (s.slot eq).name ∧ s.privateSlot i = false) ∧
    ∀ k, (s.slot i).address = rustAddress k → (s.slot i).kind = kind k
  admissions : ∀ i, s.stored .slot i → ∀ k, (s.slot i).kind = kind k →
    ∃ core, Admission s j (publication s i core)
  -- Import-free quotient type messages come from the corresponding declaration row.
  producers : ∀ k i u t q, (s.slot i).kind = kind k → j.available (.constType i u t q) →
    ∃ core, Admission s j (publication s i core) ∧
      (⟨1,.free,.constType i u t q⟩ : Publication) ∈ publication s i core
  -- These two slot AIR observations are projections of Store.Valid.
  privateKinds : ∀ i, s.stored .slot i → s.privateSlot i = true →
    Ranged (s.slot i).kind ∧ Le28 (s.slot i).kind 6
  publicNames : ∀ a b, s.stored .slot a → s.stored .slot b →
    s.privateSlot a = false → s.privateSlot b = false → (s.slot a).name = (s.slot b).name → a = b

end VLean.AdmissionSoundness.QuotientPackage
