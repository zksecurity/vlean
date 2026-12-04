/-
Store and trace observations used by admission, family and nested rules.
Rust store.rs expression_air, composite, level_air, array_air, slot_air and
declaration_expr, axiom.rs set_air and prefix_air, air.rs sequence and rule providers cited below. Inspected at
389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Store.Valid collects the consequences used on this side of the decoding boundary.
It is an explicit hypothesis available to a later soundness theorem. No catalog
constructor requires it. The reserved-name table parameter gives the full name
digest to optional pinned address map from vlean-hash/src/reserved.rs reserved_names.
Trace availability refers to actual provided messages. Literal payloads are
decoded by the external literal AIRs. Exact multiplicities, hashes and the
construction of these observations from a completed circuit trace remain open.
The occurrence-bit clause is a provider invariant. Deriving it from a trace
requires induction over child and prefix identifiers. The Admitted clause also
depends on rule providers. Leaf axiom attributes preserve set digests. The
composite attributes use AxiomUnion membership, whose set-theoretic meaning
depends on the subset and union AIRs and their matching trace lookups.
StoreBuses records the AxiomPrefix, Imported, NamePrefix and
DeclarationExportOccurrence messages and the admitted slot name-depth and
macro-scoped columns. natPrimitiveAddresses must be interpreted by the fifteen
digests returned by vlean-hash/src/reserved.rs nat_primitive_addresses.
Public-name uniqueness follows from strict ordering in public-slot-names and
exact balance with slot-store. The name-component and boundary derivations,
primitive pin generation and global balance are external to this predicate.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

open VLean.Core

-- store.rs expression_air and composite. Only expression-to-expression edges
-- decrease expression IDs. Slots, levels and arrays have separate ID spaces.
def Store.child (s : Store) (parent child : Cell) : Prop :=
  s.stored .expr child ∧ Lt28 child parent

def Store.exprView (s : Store) (id : Cell) : Prop :=
  let e := s.expr id
  match e.kind.val with
  | 0 => s.term id = .bvar e.x.val
  | 1 => s.child id e.y ∧ s.term id = .fvar e.x.val (s.term e.y) ∧
      (s.expr e.y).lbr = 0 ∧ Le28 (s.expr e.y).fvb e.x
  | 2 => s.stored .level e.x ∧ s.term id = .sort (s.decodeLevel e.x)
  | 3 => s.stored .slot e.x ∧ s.stored .levelArray e.y ∧
      s.term id = .const e.x.val (s.universes e.y)
  | 4 => s.child id e.x ∧ s.child id e.y ∧ s.term id = .app (s.term e.x) (s.term e.y)
  | 5 => s.child id e.x ∧ s.child id e.y ∧ s.term id = .lam (s.term e.x) (s.term e.y)
  | 6 => s.child id e.x ∧ s.child id e.y ∧ s.term id = .pi (s.term e.x) (s.term e.y)
  | 7 => s.child id e.x ∧ s.child id e.y ∧ s.child id e.z ∧
      s.term id = .letE (s.term e.x) (s.term e.y) (s.term e.z)
  | 8 => s.stored .slot e.x ∧ (s.slot e.x).kind = 4 ∧ Ranged e.y ∧ s.child id e.z ∧
      s.term id = .proj e.x.val e.y.val (s.term e.z)
  | 9 => ∃ n, s.term id = .natLit n
  | 10 => ∃ text, s.term id = .strLit text
  | _ => False

-- store.rs expression_air, ExprPrivate output. Decoded slots are ranged below
-- 2^28, so Fin.ofNat recovers the original field element without wraparound.
def Store.privateTerm (s : Store) : Expr → Bool
  | .const slot _ => s.privateSlot (Fin.ofNat _ slot)
  | .proj owner _ target => s.privateSlot (Fin.ofNat _ owner) || s.privateTerm target
  | .fvar _ ty => s.privateTerm ty
  | .app a b | .lam a b | .pi a b => s.privateTerm a || s.privateTerm b
  | .letE t v b => s.privateTerm t || s.privateTerm v || s.privateTerm b
  | _ => false

-- store.rs level_air. Zero and positive are computed structurally by
-- Level.isZero and positive. They detect vanishing under every assignment and
-- positivity under every assignment respectively. Both flags are zero on PARAM.
def Store.levelView (s : Store) (id : Cell) : Prop :=
  let l := s.level id
  let child := fun c => s.stored .level c ∧ Lt28 c id
  match l.kind.val with
  | 0 => s.decodeLevel id = .zero
  | 1 => s.decodeLevel id = .param l.x.val
  | 2 => child l.x ∧ s.decodeLevel id = .succ (s.decodeLevel l.x)
  | 3 => child l.x ∧ child l.y ∧ s.decodeLevel id = .max (s.decodeLevel l.x) (s.decodeLevel l.y)
  | 4 => child l.x ∧ child l.y ∧ s.decodeLevel id = .imax (s.decodeLevel l.x) (s.decodeLevel l.y)
  | _ => False

-- store.rs declaration_expr, called on the type and, when present, value.
def Store.closedDeclaration (s : Store) (id universes : Cell) : Prop :=
  s.stored .expr id ∧ (s.expr id).lbr = 0 ∧ (s.expr id).fvb = 0 ∧ Le28 (s.expr id).lpb universes

-- rule/family.rs annotation and vlean-hash/src/{reserved,reserved_pins}.rs.
-- The four digests are optParam, autoParam, outParam and semiOutParam.
def annotationPins : List (Digest × Nat) := [
  (#v[0x11f90570, 0x550310ab, 0x35ad0574, 0x55463be3,
       0x565b668f, 0x718c745b, 0x23013038, 0x5820da62], 2),
  (#v[0x14144818, 0x47c8b2e3, 0x12d35dec, 0x5c33ff73,
       0x6b3cf551, 0x54b0a32b, 0x3d67c3f4, 0x4b55144d], 2),
  (#v[0x3ccec9b3, 0x5afb3509, 0x42a306ba, 0x5249d5bf,
       0x0737354f, 0x0db3e634, 0x62b8fcdc, 0x35010d8c], 1),
  (#v[0x05d0a43e, 0x3b05b55b, 0x0c8a73d7, 0x40bce733,
       0x72122ec1, 0x1751da93, 0x2127f4d6, 0x60560b04], 1)]

def Store.binderAnnotationCount (s : Store) (slot : Cell) (arity : Nat) : Nat :=
  annotationPins.countP fun pin => (s.slot slot).address == pin.1 && arity == pin.2

-- rule/family.rs annotation ("step"). Distinct use sites can witness the
-- decoded comparison with different pairs of expression IDs.
def Store.earlierDecoded (s : Store) (inner outer : Expr) : Prop :=
  ∃ i e, s.stored .expr i ∧ s.stored .expr e ∧ s.term i = inner ∧ s.term e = outer ∧ Lt28 i e

-- axiom.rs set_air and prefix_air. This observation is membership in the
-- AxiomPrefix bus, in wire order (set ID, prefix length, last address, chain).
structure StoreBuses where
  axiomPrefix : Cell → Cell → Digest → Digest → Prop
  imported : Cell → Prop
  exportOccurrence : Cell → Prop
  nameDepth : Cell → Cell
  macroScoped : Cell → Bool
  namePrefix : Cell → Cell → Digest → Prop
  natPrimitiveAddresses : List Digest

-- vlean-hash/src/lib.rs axiom_set, air.rs hash_start. AXSET is tag 80.
def Store.axiomSeed (s : Store) (len : Cell) : Digest :=
  s.compress (Vector.replicate 8 0) #v[80, len, 0, 0, 0, 0, 0, 0]

-- store.rs attributes reads both set records and compares their digests.
def Store.sameAxioms (s : Store) (out source : Cell) : Prop :=
  s.stored .axiomSet out ∧ s.stored .axiomSet source ∧
  (s.axiomSet out).digest = (s.axiomSet source).digest

-- store.rs expression_air, attributes and composite. AxiomUnion is the raw
-- [out, first, second, third] observation produced by axiom.rs union_air.
def Store.exprAxioms (s : Store) (j : Inputs s) (id : Cell) : Prop :=
  let e := s.expr id
  match e.kind.val with
  | 0 | 2 | 9 | 10 => s.sameAxioms e.axioms 0
  | 1 => s.sameAxioms e.axioms (s.expr e.y).axioms
  | 3 => s.sameAxioms e.axioms (s.slot e.x).axioms
  | 8 => s.sameAxioms e.axioms (s.expr e.z).axioms
  | 4 | 5 | 6 => j.read (.axiomUnion e.axioms (s.expr e.x).axioms (s.expr e.y).axioms 0)
  | 7 => j.read (.axiomUnion e.axioms (s.expr e.x).axioms (s.expr e.y).axioms (s.expr e.z).axioms)
  | _ => False

structure Store.Valid (s : Store) (j : Inputs s) (reserved : Digest → Option Digest)
    (buses : StoreBuses) : Prop where
  -- axiom.rs empty and vlean-hash/src/lib.rs axiom_set on the empty list.
  emptyAxiomsHash : s.emptyAxioms = s.axiomSeed 0
  -- axiom.rs set_air, enforce_empty.
  emptyAxiomSet : s.stored .axiomSet 0 → (s.axiomSet 0).digest = s.emptyAxioms
  -- axiom.rs set_air, ranged length, open bit, closed and open-empty gates.
  axiomSets : ∀ id, s.stored .axiomSet id →
    let a := s.axiomSet id
    Ranged a.len ∧ IsBit a.openFlag ∧ (a.openFlag = 0 → a.len = 0) ∧
    (a.openFlag = 1 → a.len = 0 → a.digest = s.emptyAxioms)
  -- axiom.rs set_air, nonempty gate: chain equals digest at the final prefix.
  nonemptyAxiomSet : ∀ id, s.stored .axiomSet id →
    let a := s.axiomSet id
    a.openFlag = 1 → a.len ≠ 0 → ∃ last, buses.axiomPrefix id a.len last a.digest
  -- axiom.rs prefix_air, pair_sequence, first and more. Each address is
  -- compressed after either the AXSET header or a strictly smaller address.
  axiomPrefixes : ∀ id i address chain, buses.axiomPrefix id i address chain →
    s.stored .axiomSet id ∧ (s.axiomSet id).openFlag = 1 ∧ Ranged i ∧
    Lt28 0 i ∧ Le28 i (s.axiomSet id).len ∧
    (i = 1 → chain = s.compress (s.axiomSeed (s.axiomSet id).len) address) ∧
    (i ≠ 1 → ∃ prev prior, buses.axiomPrefix id (i - 1) prev prior ∧
      prev.toList < address.toList ∧ chain = s.compress prior address)
  -- store.rs expression_air, attributes and composite.
  expressionAxioms : ∀ id, s.stored .expr id → s.exprAxioms j id
  -- store.rs expression_air, level_air, array_air, slot_air and axiom.rs set_air use ranged IDs.
  ids : ∀ t id, s.stored t id → Ranged id
  -- store.rs expression_air, composite, attributes.
  expressions : ∀ id, s.stored .expr id → s.exprView id ∧
    (s.expr id).lbr.val = (s.term id).lbr ∧ (s.expr id).fvb.val = (s.term id).fvb ∧
    (s.expr id).lpb.val = exprLpb (s.term id) ∧
    Ranged (s.expr id).lbr ∧ Ranged (s.expr id).fvb ∧ Ranged (s.expr id).lpb
  -- store.rs expression_air, propagation of private references through all children.
  expressionPrivacy : ∀ id p, j.available (.exprPrivate id p) ↔
    s.stored .expr id ∧ p = (if s.privateTerm (s.term id) then 1 else 0)
  -- store.rs level_air, following the five recognized tags.
  levels : ∀ id, s.stored .level id → s.levelView id ∧ Ranged (s.level id).lpb ∧
    (s.level id).lpb.val = lpb (s.decodeLevel id) ∧
    (s.level id).zero = (if (s.decodeLevel id).isZero then 1 else 0) ∧
    (s.level id).positive = (if positive (s.decodeLevel id) then 1 else 0)
  -- store.rs array_air(false). Only the prefix lies in the same store as the parent.
  exprArrays : ∀ id, s.stored .exprArray id →
    let a := s.exprArray id
    Ranged a.len ∧ a.len.val = (s.terms id).length ∧
    a.lbr.val = arrayLbr (s.terms id) ∧ a.fvb.val = arrayFvb (s.terms id) ∧
    ((a.snoc = 0 ∧ a.prev = 0 ∧ a.entry = 0 ∧ s.terms id = []) ∨
     (a.snoc = 1 ∧ s.stored .exprArray a.prev ∧ Lt28 a.prev id ∧ s.stored .expr a.entry ∧
       s.terms id = s.terms a.prev ++ [s.term a.entry]))
  -- store.rs array_air(true).
  levelArrays : ∀ id, s.stored .levelArray id →
    let a := s.levelArray id
    Ranged a.len ∧ a.len.val = (s.universes id).length ∧
    a.lpb.val = (s.universes id).foldr (fun u b => max (lpb u) b) 0 ∧
    ((a.snoc = 0 ∧ a.prev = 0 ∧ a.entry = 0 ∧ s.universes id = []) ∨
     (a.snoc = 1 ∧ s.stored .levelArray a.prev ∧ Lt28 a.prev id ∧ s.stored .level a.entry ∧
       s.universes id = s.universes a.prev ++ [s.decodeLevel a.entry]))
  -- store.rs slot_air provides exactly the row's boolean flag on SlotPrivate.
  slotPrivacy : ∀ id p, j.available (.slotPrivate id p) ↔
    s.stored .slot id ∧ p = (if s.privateSlot id then 1 else 0)
  -- store.rs slot_air, including declaration_expr, reserved_names and the Admitted lookup.
  slots : ∀ id, s.stored .slot id →
    let c := s.slot id
    Ranged c.kind ∧ Le28 c.kind 10 ∧ Ranged c.u ∧ Ranged c.rank ∧ IsBit c.hasValue ∧
    s.closedDeclaration c.ty c.u ∧
    (s.privateSlot id = false → j.read (.exprPrivate c.ty 0)) ∧
    (c.hasValue = 1 → s.closedDeclaration c.value c.u ∧ j.read (.exprPrivate c.value 0) ∧
      Lt28 0 c.kind ∧ Le28 c.kind 3) ∧
    (c.hasValue = 0 → c.value = 0) ∧
    (s.privateSlot id = true → Lt28 0 c.rank ∧ Le28 4 c.kind ∧ Le28 c.kind 6) ∧
    (∀ address, reserved c.name = some address → c.address = address ∧ s.privateSlot id = false) ∧
    (c.rank ≠ 0 → j.read (.admitted id c.rank))
  -- store.rs slot_air, Imported lookup at rank zero.
  importedSlots : ∀ id, s.stored .slot id → (s.slot id).rank = 0 → buses.imported id
  -- store.rs slot_air, BatchMode lookup for an admitted IND, CTOR or REC.
  inductiveBatchMode : ∀ id, s.stored .slot id → (s.slot id).rank ≠ 0 →
    (s.slot id).kind ∈ [4, 5, 6] → j.read (.batchMode 0)
  -- store.rs slot_air, name-depth, anon, scoped_inductive and NamePrefix.
  -- vlean-hash/src/lib.rs name_anon hashes the empty NAME_ANON header (tag 32).
  admittedNames : ∀ id, s.stored .slot id → (s.slot id).rank ≠ 0 →
    let c := s.slot id
    let depth := buses.nameDepth id
    Ranged depth ∧ (c.kind = 4 → buses.macroScoped id = true → (s.expr c.ty).kind = 2) ∧
    (depth = 0 → c.kind ≠ 4 ∧ c.name = s.compress (Vector.replicate 8 0) #v[32, 0, 0, 0, 0, 0, 0, 0]) ∧
    (depth ≠ 0 → buses.namePrefix depth (if buses.macroScoped id then 1 else 0) c.name)
  -- store.rs nat_primitive_class, full address match gates private = 0.
  natPrimitivePublic : ∀ id, s.stored .slot id → (s.slot id).address ∈ buses.natPrimitiveAddresses →
    s.privateSlot id = false
  -- store.rs slot_air, selected = admitted × exported, DeclarationExportOccurrence.
  exportedPublic : ∀ id, buses.exportOccurrence id →
    s.stored .slot id ∧ (s.slot id).rank ≠ 0 ∧ s.privateSlot id = false
  -- store.rs slot_air and public_slot_names, strict digest order and fixed counts.
  publicNamesUnique : ∀ a b, s.stored .slot a → s.stored .slot b →
    s.privateSlot a = false → s.privateSlot b = false → (s.slot a).name = (s.slot b).name → a = b
  -- rule.rs admission, rule/quotient.rs quotient_admission and rule/inductive.rs
  -- publish_inductive_member bind every Admitted producer to the stored rank.
  admittedRank : ∀ id rank, j.available (.admitted id rank) → s.stored .slot id ∧ (s.slot id).rank = rank
  -- rule.rs inductive_member and occurs, rule/family.rs contains_expr and
  -- array_occurrences. Induction on validated child/prefix IDs starts at a bit
  -- and closes under is_zero and bit_or. Each recursive lookup reads one of these outputs.
  occurrenceBits : ∀ e a b,
    (j.available (.indMember e a b) ∨ j.available (.occurs e a b) ∨
     j.available (.arrayOccurs e a b) ∨ j.available (.contains a e b)) → IsBit b
  -- rule/family.rs annotation, keyed by the unique slot ID and the raw expression order.
  annotationMatches : ∀ id arity, s.stored .slot id →
    s.annotationCount id.val arity = s.binderAnnotationCount id arity
  annotationEarlier : ∀ inner outer, s.earlierInner inner outer ↔ s.earlierDecoded inner outer

end VLean.AdmissionRules
