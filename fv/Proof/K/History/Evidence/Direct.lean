import Proof.K.History.Evidence.Direct.Pair

/-! The address facts of the blocks of AIR 213 and AIR 214.

A decoded block of the empty rule or of a direct rule has the evidence that
the history retains with its declarations (`BlockEvidence`):

* its former is the only member of a block root with the dimensions of the block;
* the address of each constructor is paired with the address of the former, at
  the position of the constructor in the block;
* the address of each entry determines its universe count.

Everything comes from the rows of the batch that decode the block. The block
need not be in the history, and no request for the owner of a constructor
(bus 86) is assumed: the pairs come from the rows of the constructor loop. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Core Core.Families Expressions
open Core.Families.Nested (SourceGroup)
open Nested.Formation.SourceGroup (Rooted MemberAddress blockHeader)
open Family.Parent (PairAt)
open Family.DirectBatch (DirectBlock)

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment}

/-- The checks of the exported key that the evidence uses beside `Layout`. -/
structure EvidenceChecks (key : OracleCircuit) : Prop where
  rules : Checks key
  headers : EndToEnd.Recursors.Direct.checkInventory key = true
  parents : Family.Parent.ParentChecks key
  members : Slot.FamilyIds.Checks key
  imports : Slot.checkImportArities key = true

/-- A block of one former, without parameters, is rooted by one opening. -/
theorem rooted_of_opening {B : Block} {m : Member} (single : B.members = [m]) (params : B.numParams = 0)
    {root interfaces spec address : Digest} {u : F} (universes : u.val = B.numUniverses)
    (opened : Absorb log zero (blockHeader u 0 1 :: [spec]) root)
    (member : MemberAddress log root interfaces 0 address) (index : m.former.index = ids.slot address) :
    Rooted log ids.slot (SourceGroup.ofBlock B) root interfaces where
  header := ⟨u, 0, 1, [spec], universes, params.symm, by simp [SourceGroup.ofBlock, single], opened⟩
  members := by
    intro j x at_
    simp only [SourceGroup.ofBlock, single, List.map_cons, List.map_nil] at at_
    cases j with
    | zero => cases at_; exact ⟨0, address, rfl, member, index⟩
    | succ j => cases at_

/-- The evidence of a block does not depend on its names. -/
theorem evidence_named {B : Block} {f : Nat → ConLeche.Name} (h : BlockEvidence ids log B) :
    BlockEvidence ids log (nameBlock f B) where
  rooted := by
    obtain ⟨root, interfaces, own⟩ := h.rooted
    refine ⟨root, interfaces, ?_, ?_⟩
    · obtain ⟨u, np, count, specs, hu, hn, len, chain⟩ := own.header
      exact ⟨u, np, count, specs, hu, hn, by simpa [SourceGroup.ofBlock, nameBlock] using len, chain⟩
    · intro j x at_
      simp only [SourceGroup.ofBlock, nameBlock, List.map_map, List.getElem?_map,
        Option.map_eq_some_iff] at at_
      obtain ⟨m, found, rfl⟩ := at_
      exact own.members (j := j) (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
        (by simp [SourceGroup.ofBlock, found])
  pairs := by
    intro x mem j y at_
    obtain ⟨m, inside, rfl⟩ := List.mem_map.mp mem
    simp only [nameMember, List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨z, found, rfl⟩ := at_
    have pair := h.pairs m inside found
    exact pair
  counts := by
    rw [entries_named]
    intro e mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    exact h.counts x inside

section
variable (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
include layout setup checks

/-- The record of a member slot gives the universe count at its index. -/
theorem count_of_record {id kind u : F} {tail : List F}
    (sent : ((7, id :: kind :: u :: tail), (1 : F)) ∈ b.events) (member : kind ∈ ([4, 5, 6] : List F)) :
    CountAt ids log ((b.localReader ids).slot id) u.val := by
  refine ⟨u, ?_, rfl⟩
  change Slot.FamilyIds.Arity log (ids.address (ids.slot _)) u
  rw [ids.address_slot]
  exact Slot.FamilyIds.arity_of_slot b layout setup checks.members checks.imports sent member

/-- The block of an active row of the empty rule. It has no constructor. -/
theorem empty_evidence {name : Digest → ConLeche.Name} {r : Frame}
    (active : Judgment.Normal.Active params b.events Family.Empty.rule r) :
    BlockEvidence ids log (b.emptyBlock ids name r) := by
  obtain ⟨_, replay⟩ := setup.replay
  have hashes := Family.Empty.commitment_of_active replay setup.functional b.logged b.evaluated
    checks.rules.empty.privacy active
  have slots := Family.Empty.slots_of_active active
  refine ⟨⟨_, _, rooted_of_opening rfl rfl rfl hashes.root ⟨_, hashes.interface, hashes.former⟩ ?_⟩, ?_, ?_⟩
  · exact congrArg ids.slot (Family.Empty.former_read b.evaluated active)
  · intro m mem j k at_
    cases List.mem_singleton.mp mem
    cases at_
  · intro e mem
    rw [Batch.emptyBlock, Family.Empty.entries_eq] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · refine count_of_record layout setup checks (kind := cell r.cur 9) slots.former ?_
      rw [slots.formerKind]
      decide
    · have store : Judgment.Application.Store key params b.w.publicValues _ b.w.traces b.events
          (b.localReader ids) :=
        ⟨b.evaluated, checks.rules.empty.expressions, checks.rules.empty.arrays,
          Arrays.agrees b.evaluated checks.rules.empty.levels checks.rules.empty.arrays (b.localReader ids)⟩
      have small := (Family.Empty.major_read (name := name) b.evaluated store rfl
        checks.rules.empty.levels checks.rules.empty.levelParams active).2
      have count := count_of_record (ids := ids) layout setup checks (kind := cell r.cur 36) slots.recursor
        (by rw [slots.recursorKind]; decide)
      change CountAt ids log _ (cell r.cur 37).val at count
      rw [slots.arity, Family.Constructors.succ_val small] at count
      exact count

/-- The block of a direct rule, in a positive sort or in `Prop`. -/
theorem direct_evidence {K : Family.Constructors.Key} {last first : F} (x : DirectBlock b ids K last first)
    {nameOf : List F → ConLeche.Name} : BlockEvidence ids log (x.block nameOf) := by
  have set := checks.rules.direct.setting layout setup b ids
  have count {id kind nu ty hasValue rank : F} {name : List F}
      (slot : Family.Constructors.SlotAt b.events id kind nu ty hasValue rank name)
      (member : kind ∈ ([4, 5, 6] : List F)) : CountAt ids log ((b.localReader ids).slot id) nu.val := by
    obtain ⟨_, _, _, _, sent⟩ := slot
    exact count_of_record layout setup checks sent member
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, r, live, former, _⟩ :=
      EndToEnd.Recursors.Direct.header_row layout setup checks.rules checks.headers x
    obtain ⟨root, interfaces, spec, u, tail, opened, member, sent⟩ :=
      root_of_row setup b.logged b.evaluated layout.privacy live
    rw [former] at member sent
    obtain ⟨_, _, _, _, record⟩ := x.decoded.header.former
    have same := Slot.PointNames.slot_agrees b.evaluated sent record
    simp only [List.cons.injEq] at same
    exact ⟨root, interfaces, rooted_of_opening rfl rfl (congrArg Fin.val same.2.1) opened member rfl⟩
  · intro m mem j y at_
    cases List.mem_singleton.mp mem
    simp only [Family.Constructors.member, List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨item, found, rfl⟩ := at_
    obtain ⟨_, close⟩ := x.decoded.closing
    obtain ⟨_, sent⟩ := close.loop
    have entry : (Arrays.readArray (b.localReader ids) b.w.traces K.ctors)[j]? =
        some (readExpr (b.localReader ids) b.w.traces item.entry) := by
      rw [x.decoded.whole.entries, List.getElem?_map, found]
      rfl
    obtain ⟨c, listed, r, live, former, ordinal, us, named⟩ :=
      rows_of_request set checks.parents.rows x.decoded.header (by simpa using sent) j _ entry
    obtain ⟨_, replay⟩ := setup.replay
    have pair := pair_of_row b.evaluated checks.parents.rows
      (Nested.Publication.header_checked checks.parents.publication) layout.privacy replay b.logged
      setup.functional listed live
    rw [former, ordinal] at pair
    rw [(x.decoded.whole.good j item found).entry] at named
    change PairAt log (ids.address (ids.slot _)) (ids.address ((b.localReader ids).slot item.slot)) j
    rw [(VLean.Expr.const.inj named).1]
    change PairAt log _ (ids.address (ids.slot _)) j
    rw [ids.address_slot, ids.address_slot]
    exact pair
  · intro e mem
    rw [DirectBlock.block, Family.Constructors.entries_eq] at mem
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | ⟨⟨c, j⟩, inside, rfl⟩ | rfl
    · exact count x.decoded.header.former (by decide)
    · obtain ⟨y, listed, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx inside)
      obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp listed
      exact count (x.decoded.whole.good i y found).slot (by decide)
    · obtain ⟨nuR, slot, value⟩ := x.decoded.header.recursor
      have own := count slot (by decide)
      rw [value] at own
      exact own

/-- **The evidence of a decoded block of AIR 213 or 214.** It holds for every
decoded block of the batch, before or after the block is admitted. -/
theorem Decoded.evidence (s : Decoded b ids) : BlockEvidence ids log s.block := by
  cases s with
  | empty y own =>
    exact evidence_named (empty_evidence layout setup checks (Decoded.active checks.rules y own))
  | direct x => exact evidence_named (direct_evidence layout setup checks x)

end
end VLean.K.History.Direct

#print axioms VLean.K.History.Direct.rows_of_request
#print axioms VLean.K.History.Direct.pair_of_row
#print axioms VLean.K.History.Direct.root_of_row
#print axioms VLean.K.History.Direct.empty_evidence
#print axioms VLean.K.History.Direct.direct_evidence
#print axioms VLean.K.History.Direct.Decoded.evidence
