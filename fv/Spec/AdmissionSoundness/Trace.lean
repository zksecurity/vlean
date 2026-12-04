import Spec.Rules.Admission
import Spec.Rules.AdmissionStore
import Spec.CoreSoundness.RecursiveRecursor

set_option autoImplicit false

namespace VLean.AdmissionSoundness

open VLean.Core VLean.AdmissionRules VLean.CoreSoundness

-- Non-arithmetic reserved addresses in vlean-hash/src/reserved_pins.rs.
-- Excluding the entire table also excludes eagerReduce and the quotient heads.
def unpinnedAddress (d : Digest) : Prop := d ∉ natPrimitiveAddresses ∧ d ∉ [
  -- Nat
  #v[0x6f27acdb, 0x3c422c6f, 0x70f5b206, 0x3f135a7f, 0x4da7ddc8, 0x3e1dbd47, 0x03005878, 0x2cddbd1a],
  -- Nat.zero
  #v[0x067e6509, 0x08db2166, 0x46b8bc92, 0x4b7ceb5a, 0x44c15b06, 0x48b673e6, 0x3da9baca, 0x45bf84a1],
  -- Bool.true
  #v[0x443a8d30, 0x676465b8, 0x4b567077, 0x380e8a18, 0x2bbc15ca, 0x705d46f7, 0x18be376d, 0x28225a46],
  -- Bool.false
  #v[0x461b5908, 0x5896417f, 0x0418f252, 0x3a3d07bc, 0x56c31c2e, 0x606c5342, 0x10b64047, 0x6e43c708],
  -- String
  #v[0x41a5c923, 0x2cb47539, 0x692f326d, 0x68784b8c, 0x05d16014, 0x2effddf0, 0x584aa1bb, 0x273d5518],
  -- String.ofList
  #v[0x58ec9073, 0x41720b70, 0x2a769c01, 0x771f6ccf, 0x692c0605, 0x2a84f63f, 0x28fee82a, 0x1f518cf9],
  -- Char
  #v[0x7182936a, 0x090895a6, 0x6dc92e27, 0x2d528e3c, 0x4990d9c1, 0x3ca14f64, 0x4052a6d1, 0x6cf88d7a],
  -- Char.ofNat
  #v[0x113b294c, 0x08c147e5, 0x317f9ac3, 0x15e0c959, 0x75c1a9eb, 0x66c01ca1, 0x20b45da3, 0x22cb2990],
  -- List.nil
  #v[0x52ba2173, 0x64fed005, 0x5b60eff7, 0x3ae070ff, 0x5e064a91, 0x511f1587, 0x5a804fbc, 0x4f807c67],
  -- List.cons
  #v[0x5c85deeb, 0x42482d67, 0x66ef167c, 0x2d448f09, 0x46449224, 0x03682f5e, 0x435a68a5, 0x5dd4e83a],
  -- Eq
  #v[0x1fce7e6a, 0x003340a7, 0x377895d4, 0x1d8aef50, 0x456b219b, 0x7235ee92, 0x08db2519, 0x42584c2e],
  -- eagerReduce
  #v[0x0e8f470a, 0x2f2e059d, 0x3c5cfabb, 0x30d1e287, 0x3f1cdc23, 0x4069a875, 0x3bc73d24, 0x48a615da],
  -- Quot
  #v[0x03622d01, 0x51113bbf, 0x3758a692, 0x0c5f9530, 0x754ef98c, 0x7384ee41, 0x714a8cf5, 0x4b22aca8],
  -- Quot.mk
  #v[0x3f5a07b9, 0x632e09d5, 0x5ff56ac7, 0x431eb793, 0x52cc4cff, 0x0554e551, 0x216164a1, 0x1e6deb89],
  -- Quot.lift
  #v[0x756fdd83, 0x3267567b, 0x6a6f3ef4, 0x043dfbf5, 0x0e19c261, 0x22a84114, 0x37955bd0, 0x0ba36d5f],
  -- Quot.ind
  #v[0x27f293e5, 0x1f8b01d3, 0x60547bce, 0x120922da, 0x37c9962d, 0x54677adc, 0x5fa5dfcf, 0x5031fc29],
  -- optParam
  #v[0x11f90570, 0x550310ab, 0x35ad0574, 0x55463be3, 0x565b668f, 0x718c745b, 0x23013038, 0x5820da62],
  -- autoParam
  #v[0x14144818, 0x47c8b2e3, 0x12d35dec, 0x5c33ff73, 0x6b3cf551, 0x54b0a32b, 0x3d67c3f4, 0x4b55144d],
  -- outParam
  #v[0x3ccec9b3, 0x5afb3509, 0x42a306ba, 0x5249d5bf, 0x0737354f, 0x0db3e634, 0x62b8fcdc, 0x35010d8c],
  -- semiOutParam
  #v[0x05d0a43e, 0x3b05b55b, 0x0c8a73d7, 0x40bce733, 0x72122ec1, 0x1751da93, 0x2127f4d6, 0x60560b04]]

-- A reverse list of local point admissions. A prefix of the construction
-- is a suffix of this list. The slot determines all published payloads.
def source (s : Store) (slots : List Cell) : Environment where
  kind n := match (s.slot (Fin.ofNat _ n)).kind.val with
    | 0 => .axiomSlot | 1 => .definition | 2 => .theoremSlot | 3 => .opaqueSlot | _ => .other
  constType c u t r := ∃ i ∈ slots, i.val = c ∧ (s.slot i).u.val = u ∧
    s.term (s.slot i).ty = t ∧ (s.slot i).rank.val = r
  constValue c v r := ∃ i ∈ slots, i.val = c ∧ (s.slot i).kind = 1 ∧
    s.term (s.slot i).value = v ∧ (s.slot i).rank.val = r
  slotType n := s.term (s.slot (Fin.ofNat _ n)).ty
  slotPrivate n := s.privateSlot (Fin.ofNat _ n)
  natOpClass _ := 0
  eliminator _ := false
  eagerReduce _ := false
  natAddress _ := false
  stringAddress _ := none
  quotAddress _ := none
  recData _ _ _ _ := False

-- Point prefixes publish no constructor, recursor or projection rows.
abbrev pointJudgments (env : Environment) :=
  CoreSoundness.Recursive.Full env RecursorRows.emptyDeclarations

-- The raw inputs retain message rank and expression IDs, including the
-- optional reduction and conversion. The term-level derivation is available
-- in any sublist containing all earlier providers. In particular one may
-- choose exactly the strictly earlier providers. The predicate also supplies
-- the provider's 28-bit range, which a consumer's modular Lt28 alone lacks.
def CoreMessages (s : Store) (j : Inputs s) (slots : List Cell) : Prop :=
  ∀ (prior : List Cell) (r : Cell), prior.Sublist slots →
    (∀ i ∈ slots, (s.slot i).rank.val < r.val → i ∈ prior) →
    (∀ e t, j.available (.check e t r) → Ranged r ∧ pointJudgments (source s prior) (.check (s.term e) (s.term t))) ∧
    (∀ e t, j.available (.infer e t r) → Ranged r ∧ pointJudgments (source s prior) (.infer (s.term e) (s.term t))) ∧
    (∀ e t, j.available (.red e t r) → Ranged r ∧ pointJudgments (source s prior) (.red (s.term e) (s.term t))) ∧
    (∀ e t mode, j.available (.defEq e t mode r) → Ranged r ∧
      pointJudgments (source s prior) (.defeq (s.term e) (s.term t) (mode == 1)))

def publications (s : Store) (i : Cell) (core : Digest) : List Publication :=
  let c := s.slot i
  [⟨1,.free,.address i c.address⟩, ⟨1,.free,.exportCore i core⟩,
   ⟨1,.free,.admitted i c.rank⟩, ⟨1,.free,.constType i c.u c.ty c.rank⟩] ++
    (if c.kind = 1 then [⟨1,.free,.constValue i c.value c.rank⟩] else [])

structure PointTrace (s : Store) (j : Inputs s) (slots : List Cell) : Prop where
  slotsExact : ∀ i, s.stored .slot i ↔ i ∈ slots
  ordinary : ∀ i ∈ slots, (s.slot i).kind.val ≤ 3
  distinct : slots.Nodup
  ranked : slots.Pairwise (fun i k => (s.slot k).rank.val ≤ (s.slot i).rank.val)
  rows : ∀ i ∈ slots, ∃ core, Admission s j (publications s i core)
  types : ∀ i u t r, j.available (.constType i u t r) ↔
    i ∈ slots ∧ u = (s.slot i).u ∧ t = (s.slot i).ty ∧ r = (s.slot i).rank
  values : ∀ i v r, j.available (.constValue i v r) ↔
    i ∈ slots ∧ (s.slot i).kind = 1 ∧ v = (s.slot i).value ∧ r = (s.slot i).rank

end VLean.AdmissionSoundness
