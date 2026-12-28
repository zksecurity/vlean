import Proof.K.AxiomSets.FamilySupport
import Proof.K.AxiomSets.Nested.Rows
import Proof.K.History.Installation

/-! The axiom sets of a nested block that a batch checks.

If the set of one declaration of the block opens inside a bound, so do the sets
of all its declarations, original and auxiliary, and every constant in a type
or in the right side of a rule has its set inside the bound
(`nested_family_support`). The owner of a projection is not covered, as
`CoreSoundness.Locality.Kept` states.

The premises are the checked header row, its recovered tables, the logged setup
and static checks of the key. The block is not assumed to be in the history. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.NestedSupport
open Swirl J0 Expressions Core.Families Core.Families.Nested
open CoreSoundness.Locality
open K.History (Assignment)
open AxiomSets.Union (OpensBelow)
open Nested
open Nested.Header (RecData ofNat_val val_ofNat)

/-- The static checks behind the sets of a nested block. The last two are new. -/
structure SupportChecks (key : OracleCircuit) : Prop where
  packages : K.History.Batch.PackageChecks key
  sets : AxiomSets.Checks key
  expressions : Expression.checkInventory key = true
  relative : checkBlockAxioms key = true
  publications : checkPublicationSets key = true

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : K.History.Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat} {bound : List Digest}

theorem batch_sets (setup : K.History.Setup params log) (checks : Checks key) (logged : SetupLogged params log)
    (signed : Union.EmptySigned params) :
    Sets key params b.w.publicValues b.w.heights b.w.traces b.events log :=
  ⟨b.evaluated, checks, logged, signed, b.logged, setup.good⟩

section
variable (layout : K.History.Layout key) (setup : K.History.Setup params log) (checks : SupportChecks key)
  (logged : SetupLogged params log) (signed : Union.EmptySigned params)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
include layout setup checks logged signed

/-- An expression inside a bounded set of the block keeps its constants. -/
private theorem kept_of_inside {id set : F} (inside : Inside log b.events r H id set)
    (below : OpensBelow b.events log set bound) :
    Kept (Within b ids bound) (readExpr (b.localReader ids) b.w.traces id) := by
  have s := batch_sets b setup checks.sets logged signed
  obtain ⟨own, expr, union, _⟩ := inside
  exact ExprBelow.kept ⟨own, expr, (s.down union below).2.1⟩ b.evaluated checks.sets
    layout.judgments.expressions checks.expressions logged signed b.logged setup.good (fun _ h => h)

include row base

/-- Every constant of the block is an entry of the tables, original or auxiliary. -/
theorem constant_inside : ∀ x ∈ (b.nestedBlock ids H r).constants, ∃ slot type,
    x.index = (b.localReader ids).slot slot ∧ x.type = readExpr (b.localReader ids) b.w.traces type ∧
      SlotInside log b.events r H slot type := by
  obtain ⟨_, replay⟩ := setup.replay
  have s := batch_sets b setup checks.sets logged signed
  have publication := checks.packages.parents.publication
  intro x mem
  rcases List.mem_append.mp mem with own | aux
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp own
    rcases List.mem_append.mp he with others | recursor
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
        obtain ⟨x, y, memAt, _, _, rfl⟩ := b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        exact ⟨_, _, rfl, rfl, former_inside s publication checks.publications row base memAt
          layout.judgments.arrays layout.judgments.get replay⟩
      · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨z, n⟩, nth, rfl⟩ := List.mem_map.mp inside
        obtain ⟨x, y, memAt, _, _, rfl⟩ := b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
        have at_ := List.mem_zipIdx_iff_getElem?.mp nth
        simp only [Header.memberOf, List.getElem?_zipWith_eq_some] at at_
        obtain ⟨z, _, ctorAt, _, rfl⟩ := at_
        exact ⟨_, _, rfl, rfl, ctor_inside s publication checks.publications row base memAt ctorAt⟩
    · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp recursor
      obtain ⟨x, y, _, recAt, _, rfl⟩ := b.nested_member ids base (List.mem_zipIdx_iff_getElem?.mp listed)
      exact ⟨_, _, rfl, rfl, recursor_inside s publication checks.publications row base recAt⟩
  · simp only [K.History.Batch.nestedBlock, Header.Tables.publicBlock, List.mem_map] at aux
    obtain ⟨_, ⟨x, inside, rfl⟩, rfl⟩ := aux
    obtain ⟨i, recAt⟩ := List.getElem?_of_mem (List.mem_of_mem_drop inside)
    exact ⟨_, _, rfl, rfl, recursor_inside s publication checks.publications row base recAt⟩

/-- A bound on the set of one declaration bounds every set of the block root. -/
theorem root_of_constant {x : Constant} (mem : x ∈ (b.nestedBlock ids H r).constants)
    (within : Within b ids bound x.index) {root : Digest} {set : F}
    (opens : Publication.RootOpens log b.events r H root set) : OpensBelow b.events log set bound := by
  have s := batch_sets b setup checks.sets logged signed
  obtain ⟨slot, type, index, _, _, _, _, _, ax, _, _, own, record, ⟨_, _, _, _, opens'⟩, there, _⟩ :=
    constant_inside b ids layout setup checks logged signed row base x mem
  obtain ⟨id, kind, ax', ⟨_, _, _, _, _, _, sent⟩, same, below⟩ := within
  obtain rfl := b.local_injective ids layout setup checks.packages.nested.identity
    (b.familyIds layout setup checks.packages.nested.identity.names checks.packages.interfaces)
    (same.trans index)
  have eq := Publication.record_agree b.evaluated (by decide) record sent
  simp only [List.cons.injEq] at eq
  obtain ⟨_, _, _, _, _, rfl, _⟩ := eq
  exact root_below s ⟨checks.relative, checks.packages.parents.relative, layout.judgments.arrays,
    layout.judgments.expressions⟩ opens' opens (there below)

/-- **The axiom sets of a checked nested block.** -/
theorem nested_family_support : FamilySupport b ids (b.nestedBlock ids H r) := by
  have s := batch_sets b setup checks.sets logged signed
  have publication := checks.packages.parents.publication
  have all := constant_inside b ids layout setup checks logged signed row base
  intro bound x mem within
  have roots {root : Digest} {set : F} (opens : Publication.RootOpens log b.events r H root set) :
      OpensBelow b.events log set bound :=
    root_of_constant b ids layout setup checks logged signed row base mem within opens
  have kept {id set : F} (inside : Inside log b.events r H id set) :
      Kept (Within b ids bound) (readExpr (b.localReader ids) b.w.traces id) := by
    have ⟨_, _, _, _, opens⟩ := inside
    exact kept_of_inside b ids layout setup checks logged signed inside (roots opens)
  refine ⟨fun y listed => ?_, fun y listed => ?_, fun y listed z ruled => ?_⟩
  · obtain ⟨slot, _, index, _, kind, _, _, _, ax, _, _, _, record, ⟨_, _, _, _, opens⟩, _, back⟩ := all y listed
    exact ⟨slot, kind, ax, ⟨_, _, _, _, _, _, record⟩, index.symm, back (roots opens)⟩
  · obtain ⟨_, _, _, type, _, _, _, _, _, _, _, _, _, inside, _⟩ := all y listed
    exact type ▸ kept inside
  · have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
        (b.localReader ids) :=
      ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
    rw [Header.publicBlock_recursors ids.name (fun _ => false) store (Publication.header_checked publication)
      layout.judgments.get (b.store ids layout setup).levels row base] at listed
    obtain ⟨y, among, rfl⟩ := List.mem_map.mp listed
    obtain ⟨u, member, rfl⟩ := List.mem_map.mp ruled
    obtain ⟨_, recAt⟩ := List.getElem?_of_mem among
    obtain ⟨_, ruleAt⟩ := List.getElem?_of_mem member
    obtain ⟨_, inside⟩ := rule_inside s publication checks.publications row base recAt ruleAt
    exact kept inside

end
end VLean.K.AxiomSets.NestedSupport

#print axioms VLean.K.AxiomSets.NestedSupport.block_below
#print axioms VLean.K.AxiomSets.NestedSupport.root_below
#print axioms VLean.K.AxiomSets.NestedSupport.nested_family_support
