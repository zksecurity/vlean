/-
A decoded declaration import binds its local slot at rank zero to its public
core and to each enabled type or definition body. Every declaration export
occupies a leaf at which the batch reads the same core from ExportCore.
The statement records the ordered import values and the complete export tree.
Read these claims with Spec/Rules/BatchBoundary.lean. That file mirrors the
live boundary rows in crates/vlean-circuit/src/boundary.rs at 389aed5b by
inspection. Store validity, bus balance and the correspondence to Rust remain
external. In particular, a consuming Inputs.available fact at rank zero needs
a producing Published fact from the actual enabled opening. Batch mode is a bit shared with slot_air and judgment.rs. This
challenge covers declaration openings; judgment occurrences retain their
position and public value.

Certificate, MixedBoundary and Import in crates/vlean-cert/src/lib.rs carry
local slot IDs, occurrence order, optional bindings and interface openings.
The linker authenticates the two public endpoints and opens each import as a
leaf of the before tree (crates/vlean-link/src/air.rs:196–255,299–393).
verify_transition checks the before and after roots. A nonempty initial root
requires an accepted basis (crates/vlean-join/src/root.rs). For runs starting
empty, access to an import therefore comes from an earlier authenticated leaf.
Acceptance of a leaf is distinct from compatibility of interpretations of
axioms across models. The opening itself checks neither set containment nor
global uniqueness of declaration addresses.
-/
import Spec.Rules.BatchBoundary
import Spec.AdmissionSoundness.Dependencies
import Spec.AdmissionSoundness.ModelledPrefix
import Spec.BatchBoundary.PointIdentity

set_option autoImplicit false
namespace VLean.AdmissionRules.Boundary

theorem importPublications (cols : Columns) (b : Buses) (ins outs : List Occurrence)
    (st : Statement) (rows : Rows cols b ins outs st) (id : Cell) (v : Value)
    (used : Occurrence.declaration id v ∈ ins) :
    v ∈ st.imports ∧ b.verifiedImport id v ∧
    ∃ (s : Slot) (o : Opening), cols.slot id = some s ∧ s.rank = 0 ∧ s.kind = o.fields.kind ∧
      cols.members s.setId = some o.axioms ∧ o.fields.check s o.type o.axioms ∧
      v = o.core s ∧ Binding cols s o ∧
      (∀ u ty r, Published id s o (.constType id u ty r) →
        r = 0 ∧ u = s.u ∧ cols.expression ty = some o.type) ∧
      (∀ body r, Published id s o (.constValue id body r) →
        r = 0 ∧ ∃ val, o.fields = .definition val ∧ cols.expression body = some val) := by sorry

theorem exportPublications (cols : Columns) (b : Buses) (ins outs : List Occurrence)
    (st : Statement) (rows : Rows cols b ins outs st) :
    st.exports.leaves = outs.map Occurrence.core ∧
    ∀ x ∈ outs, ∀ id v, x = .declaration id v → b.declarationExport id ∧ b.exportCore id v := by sorry

-- Two batches open the same theorem address and interface with different
-- dependency lists. In the second one a definition opens its type containing
-- a reference to that theorem, although its own list is empty.
theorem importedSetWitness :
    ∃ (first second : Columns) (t d : Slot) (small large defn : Opening) (axiomAddr : Value),
      t.kind = 2 ∧ d.kind = 1 ∧ small.fields = .theoremSlot ∧ large.fields = .theoremSlot ∧
      small.type = large.type ∧ small.axioms = [] ∧ large.axioms = [axiomAddr] ∧
      small.bindType = true ∧ large.bindType = true ∧ defn.bindType = true ∧ defn.bindValue = true ∧
      first.slot 0 = some t ∧ second.slot 0 = some t ∧ second.slot 1 = some d ∧
      ImportOpening first 0 small (small.core t) ∧ ImportOpening second 0 large (large.core t) ∧
      small.core t ≠ large.core t ∧ defn.axioms = [] ∧
      (∃ head, defn.type = .app head (.constant t.address [])) ∧
      ImportOpening second 1 defn (defn.core d) := by sorry

-- Even an honestly modelled point prefix can have two interpretations of
-- the same axiom. An independently modelled larger environment can exclude
-- one of them. Both models here use one trace and identical names for shared
-- declarations. The larger environment has a model under a different choice.
open VLean.AdmissionSoundness VLean.CoreSoundness in
theorem incompatibleBaseWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (reserved : ConLeche.Name → Option Value) (b : StoreBuses)
      (slots : List Cell) (root ax : Cell) (a₀ a₁ : Value → List Nat → V),
      s.Valid j reserved b ∧ PointTrace s j slots ∧ CoreMessages s j slots ∧
      (∀ i ∈ slots, unpinned s i) ∧ NoJudgmentImports s j ∧ root ∈ slots ∧
      let ks := dependencySlice s slots root
      ax ∈ ks ∧ (s.slot ax).kind = 0 ∧ LocalRealizers V s ks root a₀ ∧
      RealizesAxioms V s slots a₁ ∧ a₀ (s.slot ax).address [] ≠ a₁ (s.slot ax).address [] ∧
      ∃ (base : ModelledPrefix V) (whole : ConLeche.Model.EnvModel V (target s slots)),
        base.env = target s ks ∧ base.source = source s ks ∧
        base.declarations = Core.RecursorRows.emptyDeclarations ∧ base.names = slotNames ∧
        Interprets V s ks a₀ base.model.M ∧ Interprets V s slots a₁ whole.M ∧
        (∀ m : ConLeche.Model.EnvModel V (target s slots),
          ¬ConLeche.Sem.AgreeOn base.env base.model.M m.M) := by sorry


-- public_slot_names in store.rs orders names within one batch. The linker
-- authenticates earlier leaves without testing whether an address has already
-- been admitted. A run uses one axiom interpretation indexed by declaration
-- address and universe values. Repeated point addresses use one environment
-- entry, including when two proofs of the same theorem use different axioms.
open VLean.AdmissionSoundness in
theorem pointRecordReuse (addresses : List Value)
    (s t : Store) (j : Inputs s) (k : Inputs t) (i h : Cell) (v w : Value)
    (one : Admission s j (publications s i v)) (two : Admission t k (publications t h w))
    (point : (s.slot i).kind.val ≤ 3) (otherPoint : (t.slot h).kind.val ≤ 3)
    (same : (s.slot i).address = (t.slot h).address) :
    (∀ a ∈ addresses, ∀ b ∈ addresses, addressName addresses a = addressName addresses b → a = b) ∧
    (s.slot i).kind = (t.slot h).kind ∧
    batchRecord s (addressName addresses) i = batchRecord t (addressName addresses) h ∧
    ((s.slot i).kind = 1 ∨ (s.slot i).kind = 3 →
      batchTemplate s (addressName addresses) i (s.slot i).value =
      batchTemplate t (addressName addresses) h (t.slot h).value) := by sorry

end VLean.AdmissionRules.Boundary
