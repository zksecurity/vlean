/-
An export leaf identifies an admitted public slot in the admission store and
carries that slot's declaration address, interface and axiom list. The import
sanity check exposes each enabled type or definition body at rank zero and the
Imported publication consumed by slot_air. StoreRows constructs the boundary's
column lookups from the same Store used by Inputs and Store.Valid. It uses
StoreBuses.exportOccurrence and Inputs.available on ExportCore. Its opening, openingRow,
importOrigin, factOrigin and exportOrigin fields record the directions of
provider provenance supplied by external bus balance.
The full producing admission row appears in ExportProvider. The core shape
exposes the address and dependency list; its interface is the middle field
emitted by that row.
Ports retains the VerifiedImport and judgment occurrence buses. Individual raw
openings use Columns so an imported opaque or family slot can expose its
address without decoding it. The raw opening witness tests those checks alone.
The correspondence to boundary.rs at 389aed5b is by inspection with no CI
comparison. The comparator checks these Lean statements.

The count constraints are outside these claims. The Rust supplies one import
occurrence per imported slot (store.rs:541), opens an ImportCore occurrence
(boundary.rs:177), selects each flagged export once (store.rs:542–545), and
supplies each RecChain step once (boundary.rs:239). StoreRows relates consumed
occurrences to their enabled openings and leaves; it does not count producers.
Batch mode is shared with slot_air and judgment.rs. Judgment occurrences here
retain their positions and public values.

A single ordinary point row extends a modelled prefix. Its core reads must
have checked derivations at their provider ranks. Earlier installations use
one naming function and one realizer. The step preserves their interpretations,
agreements and fixed-point records, also when the address is already present.

Certificate, MixedBoundary and Import in crates/vlean-cert/src/lib.rs carry
local slot IDs, occurrence order, optional bindings and interface openings.
The linker authenticates the two public endpoints and opens each import as a
leaf of the before tree (crates/vlean-link/src/air.rs:196–255,299–393).
verify_transition checks the before and after roots. A nonempty initial root
requires an accepted basis (crates/vlean-join/src/root.rs). For runs starting
empty, access to an import therefore comes from an earlier authenticated leaf.
Acceptance of a leaf is distinct from compatibility of interpretations of
axioms across models. The opening itself checks neither set containment nor
global uniqueness of declaration addresses. The incompatible-base witness uses
a dependency slice of one point trace. It installs axioms and a definition;
its family tables and fixed-point block list are empty. The scope field for a
type owner also follows from typeLookup, and the family half of ctorOf follows
from familyLookup. Both remain explicit so an installer can transport all
publication owners together.
-/
import Spec.Rules.BatchBoundary
import Spec.AdmissionSoundness.Dependencies
import Spec.AdmissionSoundness.ModelledPrefix
import Spec.BatchBoundary.PointPrefix

set_option autoImplicit false
namespace VLean.AdmissionRules.Boundary

-- A sanity check on the opening's selected bindings and rank-zero outputs.
theorem importPublications (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports)
    (ins outs : List Occurrence) (st : Statement) (rows : StoreRows s j b ports ins outs st)
    (id : Cell) (v : Value) (used : Occurrence.declaration id v ∈ ins) :
    v ∈ st.imports ∧ s.stored .slot id ∧ (s.slot id).rank = 0 ∧ b.imported id ∧ ports.verified id v ∧
    ∃ o, ports.opened id v o ∧ ImportOpening (storeColumns s) id o v ∧
      o.axioms = (s.axiomSet (s.slot id).axioms).members ∧
      (o.bindType = true → s.stored .expr (s.slot id).ty ∧ s.termValue (s.slot id).ty = o.type ∧
        j.available (.constType id (s.slot id).u (s.slot id).ty 0)) ∧
      (o.bindValue = true → ∃ val, o.fields = .definition val ∧ s.stored .expr (s.slot id).value ∧
        s.termValue (s.slot id).value = val ∧ j.available (.constValue id (s.slot id).value 0)) ∧
      (∀ msg, PublishedMessage id (slotView s id) o msg → OnBus s j b ports msg) := by sorry

-- Rank-zero reads in Inputs have an enabled provider for this same local slot
-- and a core in the public import sequence.
theorem importedRead (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports)
    (ins outs : List Occurrence) (st : Statement) (rows : StoreRows s j b ports ins outs st)
    (id : Cell) (f : Fact) (owner : importOwner f = some id) (rank : (s.slot id).rank = 0)
    (read : j.available f) :
    ∃ v o, v ∈ st.imports ∧ Occurrence.declaration id v ∈ ins ∧ ports.opened id v o ∧
      ImportOpening (storeColumns s) id o v ∧ PublishedMessage id (slotView s id) o (.fact f) := by sorry

theorem exportPublications (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports)
    (reserved : ConLeche.Name → Option Value) (valid : s.Valid j reserved b)
    (ins outs : List Occurrence) (st : Statement) (rows : StoreRows s j b ports ins outs st) :
    st.exports.leaves = outs.map Occurrence.core ∧
    ∀ id v, Occurrence.declaration id v ∈ outs → b.exportOccurrence id ∧ s.stored .slot id ∧
      (s.slot id).rank ≠ 0 ∧ s.privateSlot id = false ∧ j.available (.admitted id (s.slot id).rank) ∧
      j.available (.exportCore id v) ∧ ExportProvider s j id v ∧
      ∃ info, v = Value.record .core [] [(s.slot id).address,info,Value.axioms (s.axiomSet (s.slot id).axioms).members] := by sorry

-- One validated consumer store opens a definition and an axiom and exports a
-- theorem. Both imported type providers and the definition body are enabled.
open VLean.AdmissionSoundness in
theorem storeBoundaryWitness :
    ∃ (s : Store) (j : Inputs s) (b : StoreBuses) (ports : Ports) (ins outs : List Occurrence)
      (st : Statement) (ax defn thm : Cell) (av dv tv : Value) (ao do_ : Opening),
      s.Valid j (fun _ => none) b ∧ StoreRows s j b ports ins outs st ∧
      (s.slot ax).kind = 0 ∧ (s.slot defn).kind = 1 ∧ (s.slot thm).kind = 2 ∧
      Occurrence.declaration ax av ∈ ins ∧ Occurrence.declaration defn dv ∈ ins ∧
      ports.opened ax av ao ∧ ao.bindType = true ∧ ports.opened defn dv do_ ∧
      do_.bindType = true ∧ do_.bindValue = true ∧ Occurrence.declaration thm tv ∈ outs ∧
      Admission s j (publications s thm tv) := by sorry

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

-- One ordinary admission on a modelled prefix. A fresh address adds a record,
-- and a repeated address retains the existing environment. In both cases its
-- type and any definition body become available at the local provider rank.
open VLean.AdmissionSoundness in
theorem installOrReusePoint (V : Type _) [ConLeche.SetTheory V] (base : ModelledPrefix V)
    (d : PointEntry) (reserved : ConLeche.Name → Option Value) (b : StoreBuses)
    (valid : d.store.Valid d.inputs reserved b) (stored : d.store.stored .slot d.slot)
    (domain : Value → Prop) (name : Value → ConLeche.Name) (a : Value → List Nat → V)
    (included : domain d.address) (distinct : ∀ x, domain x → ∀ y, domain y → name x = name y → x = y)
    (names : base.names = batchNames d.store name) (numeric : ∃ k, name d.address = .num .anonymous k)
    (prior : PointHistory V domain name a base.env base.model.M)
    (coordinate : OrdinaryCoordinate base.source d.store d.slot)
    (bridge : PointReadsAt d.store d.inputs d.slot base.source base.declarations)
    (real : (d.store.slot d.slot).kind = 0 → ∀ vs, vs.length = (formals d.store d.slot).length →
      ConLeche.SetTheory.Mem (a d.address vs) (ConLeche.Sem.eval base.model.M
        (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
        (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) :
    ∃ p : ModelledPrefix V,
      p.source = publishPoints base.source d.store [d.slot] ∧ p.declarations = base.declarations ∧
      p.names = base.names ∧ p.env = (if (base.env.find? (name d.address)).isSome then base.env
        else ⟨batchRecord d.store name d.slot :: base.env.consts, base.env.tables⟩) ∧
      ConLeche.Sem.AgreeOn base.env base.model.M p.model.M ∧ p.model.lfpBlocks = base.model.lfpBlocks ∧
      PointHistory V domain name a p.env p.model.M ∧ d.Installed V name a p.env p.model.M ∧
      (∀ vs, vs.length = (formals d.store d.slot).length →
        ConLeche.SetTheory.Mem (p.model.M (name d.address) vs) (ConLeche.Sem.eval p.model.M
          (ConLeche.Level.assign (formals d.store d.slot) vs) ConLeche.σ₀ ConLeche.ρ₀
          (batchTemplate d.store name d.slot (d.store.slot d.slot).ty))) := by sorry

end VLean.AdmissionRules.Boundary
