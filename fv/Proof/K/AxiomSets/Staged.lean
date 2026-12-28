import Proof.K.AxiomSets.FamilySupport
import Proof.K.AxiomSets.Staged.Rows
import Proof.K.History.Evidence.Staged

/-! The axiom sets of an ordinary staged block, from its seal.

The seal passes one set to all rows of its block, on bus 73 to the members
and from each member on bus 71 to its constructors. Every publication row
compares the set in the slot of its member with this set. The slot of one
member therefore fixes the opening of the shared set, and the shared set
bounds the type of every member and every computation rule.

The proof reads the member and constructor rows of the seal and their unions.
It does not use the relative sets that the seal folds, and it does not assume
that the block is admitted. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Staged
attribute [local irreducible] VLean.K.setupParams
open Swirl Expressions
open CoreSoundness.Locality (Kept)
open Core.Families (Constant)
open Judgment.Normal (Active)
open Family (Seal.Row Seal.Entry)
open Family.Seal (valuesAt memberContext sealContext familyContext ctorContext)
open VLean.K.AxiomSets.Union (OpensBelow)
open K.History (Assignment EvidenceChecks)

section Rows
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}

/-- The set of a member row is the set of the seal. -/
theorem member_set (rows : Family.Seal.Rows key params pvs traces events r es) (mem : e ∈ es) :
    cell e.row.2.cur 11 = cell r.cur 8 := by
  obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp mem
  exact Option.some.inj (congrArg (fun l : List F => l[9]?) (rows.entry at_).2.2)

/-- The row of a constructor, with the set of the seal. -/
theorem ctor_row (rows : Family.Seal.Rows key params pvs traces events r es) (mem : e ∈ es)
    {x : Nat × Frame} (inside : x ∈ e.ctors) :
    Seal.Row key params pvs traces events Family.Seal.ctor x.1 x.2 ∧
      cell x.2.cur 20 = cell r.cur 8 := by
  obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨row, _, same⟩ := (rows.constructors e mem).row at_
  exact ⟨row, (Option.some.inj (congrArg (fun l : List F => l[19]?) same)).trans (member_set rows mem)⟩

/-- The constant is published by a row that has the set of the seal. -/
def Published (params : Array F) (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (r : Frame) (x : Constant) : Prop :=
  ∃ (p : Place) (f : Frame), Active params events p.rule f ∧ cell f.cur p.set = cell r.cur 8 ∧
    x.index = d.slot (cell f.cur p.slot) ∧ x.type = readExpr d traces (cell f.cur (p.slot + 3))

/-- Every constant of the decoded block is published by a row of the seal. -/
theorem published (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {labels : Nat → ConLeche.Name}
    (rows : Family.Seal.Rows key params pvs traces events r es) {x : Constant}
    (mem : x ∈ (Core.Families.Nested.PublicBlock.mk
      (Family.Decoded.block d traces labels r es) []).constants) :
    Published params traces events d r x := by
  have own {e : Seal.Entry} (inside : e ∈ es) {p : Place} (listed : p.rule ∈ Staged.rows)
      (gate : (0 : Nat) = p.gate) : Active params events p.rule e.row.2 := by
    obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp inside
    exact active_of_row (n := Family.Seal.member) batch checked listed rfl gate (rows.entry at_).1
  simp only [Core.Families.Nested.PublicBlock.constants, Core.Families.Block.entries,
    Core.Families.Block.formers, Core.Families.Block.constructors, Core.Families.Block.recursors,
    List.map_nil, List.append_nil, List.map_append, List.mem_append, List.mem_map, List.mem_flatMap] at mem
  have entry {m : Core.Families.Member} {i : Nat}
      (at_ : (m, i) ∈ (Family.Decoded.block d traces labels r es).members.zipIdx) :
      ∃ e ∈ es, Family.Decoded.member d traces labels e = m :=
    List.mem_map.mp (List.fst_mem_of_mem_zipIdx at_)
  rcases mem with (⟨_, ⟨⟨m, i⟩, at_, rfl⟩, rfl⟩ | ⟨_, ⟨⟨m, i⟩, at_, ⟨k, n⟩, at', rfl⟩, rfl⟩) |
    ⟨_, ⟨⟨m, i⟩, at_, rfl⟩, rfl⟩
  · obtain ⟨e, inside, rfl⟩ := entry at_
    exact ⟨former, _, own inside (by simp [Staged.rows, places]) rfl, member_set rows inside, rfl, rfl⟩
  · obtain ⟨e, inside, rfl⟩ := entry at_
    obtain ⟨k, listed, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx at')
    obtain ⟨row, same⟩ := ctor_row rows inside listed
    exact ⟨ctor, _, active_of_row (n := Family.Seal.ctor) batch checked (by simp [Staged.rows, places])
      rfl rfl row, same, rfl, rfl⟩
  · obtain ⟨e, inside, rfl⟩ := entry at_
    exact ⟨recursor, _, own inside (by simp [Staged.rows, places]) rfl, member_set rows inside, rfl, rfl⟩

/-- Every computation rule of the decoded block is in a constructor row. -/
theorem rule_row (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {labels : Nat → ConLeche.Name}
    (rows : Family.Seal.Rows key params pvs traces events r es) {x : Core.Families.Nested.RecursorRecord}
    (mem : x ∈ (Core.Families.Nested.PublicBlock.mk (Family.Decoded.block d traces labels r es) []).recursors)
    {k : Core.Families.Nested.RuleRecord} (listed : k ∈ x.rules) :
    ∃ f : Frame, Active params events equation f ∧ cell f.cur 20 = cell r.cur 8 ∧
      k.rhs = readExpr d traces (cell f.cur 368) := by
  simp only [Core.Families.Nested.PublicBlock.recursors, List.append_nil, List.mem_map] at mem
  obtain ⟨m, member, rfl⟩ := mem
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, constructor, rfl⟩ := List.mem_map.mp listed
  obtain ⟨y, own, rfl⟩ := List.mem_map.mp constructor
  obtain ⟨row, same⟩ := ctor_row rows inside own
  exact ⟨y.2, active_of_row (n := Family.Seal.ctor) batch checked (by simp [Staged.rows]) rfl rfl row,
    same, rfl⟩

end Rows

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

/-- The record of a slot determines its set. -/
theorem slot_set {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} (batch : Batch key params pvs heights traces events) {id kind kind' ax ax' : F}
    (left : Expression.SlotRecord events id kind ax) (right : Expression.SlotRecord events id kind' ax') :
    ax = ax' := by
  obtain ⟨_, _, _, _, _, _, left⟩ := left
  obtain ⟨_, _, _, _, _, _, right⟩ := right
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide : 7 ∈ Stores.storeBuses) left right
  simp only [List.cons.injEq] at same
  exact same.2.2.2.2.2.1

/-- **The axiom sets of a staged block.** Given the set of one member, all
members of the block, the constants in their types and the constants in the
computation rules are available within the same bound. This holds for every
assignment and with no admission history. -/
theorem family_support (b : K.History.Batch key params log) (ids : Assignment)
    (layout : K.History.Layout key) (setup : K.History.Setup params log) (checks : EvidenceChecks key)
    (sets : AxiomSets.Checks key) (publications : checkInventory key = true)
    (logged : SetupLogged params log) (signed : Union.EmptySigned params)
    {r : Frame} {es : List Seal.Entry}
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    FamilySupport b ids ⟨b.familyBlock ids r es, []⟩ := by
  have batch := b.evaluated
  have injective := b.local_injective ids layout setup checks.ids
    (b.familyIds layout setup checks.ids.names checks.members)
  intro bound c mem within
  have shared : OpensBelow b.events log (cell r.cur 8) bound := by
    obtain ⟨p, f, active, set, index, _⟩ := published batch publications sealed.rows mem
    obtain ⟨id, _, ax, slot, eq, below⟩ := within
    obtain rfl := injective (eq.trans index)
    have own := slot_record active (start := p.slot)
      (by simp [Place.rule, Slot.FamilyIds.rule, Place.reads])
    rw [slot_set batch slot own] at below
    exact set ▸ (own_iff batch sets.inventory sets.order active).mp below
  have kept {id : F} (below : ExprBelow b.events log id bound) :
      Kept (Within b ids bound) (readExpr (b.localReader ids) b.w.traces id) :=
    below.kept batch sets layout.judgments.expressions layout.exprSlots logged signed b.logged setup.good
      fun _ h => h
  refine ⟨fun x inside => ?_, fun x inside => ?_, fun x inside k listed => ?_⟩
  · obtain ⟨p, f, active, set, index, _⟩ := published batch publications sealed.rows inside
    exact ⟨_, _, _, slot_record active (by simp [Place.rule, Slot.FamilyIds.rule, Place.reads]), index.symm,
      (own_iff batch sets.inventory sets.order active).mpr (set ▸ shared)⟩
  · obtain ⟨p, f, active, set, _, type⟩ := published batch publications sealed.rows inside
    rw [type]
    exact kept (type_below batch sets logged signed b.logged setup.good active (set ▸ shared))
  · obtain ⟨f, active, set, rhs⟩ := rule_row batch publications sealed.rows inside listed
    rw [rhs]
    exact kept (rhs_below batch sets logged signed b.logged setup.good active (set ▸ shared))

end VLean.K.AxiomSets.Staged

#print axioms VLean.K.AxiomSets.Staged.family_support
