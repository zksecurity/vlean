import Spec.Rules.Admission
import Spec.Rules.AdmissionStore
import Spec.CoreSoundness.RecursiveRecursor

set_option autoImplicit false

namespace VLean.AdmissionSoundness

open VLean.Core VLean.AdmissionRules VLean.CoreSoundness

-- The point fragment excludes all 35 reserved declaration signatures.
def unpinned (s : Store) (i : Cell) : Prop := s.signature i ∉ Reserved.declarations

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

def publications (s : Store) (i : Cell) (core : Value) : List Publication :=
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
