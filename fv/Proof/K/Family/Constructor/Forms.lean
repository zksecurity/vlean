import Proof.K.Family.Constructor.Rows

/-! The constructor relations of the family rules use a block layout only
through its parameters, prefix, motives and level. `Built` states the relation
on these four, as one row names them. It gives `MutualConstructor` for every
layout that has them, `RecursiveConstructor` for a block of one member, and
`IndexedConstructor` if no field of that member is recursive. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Core Core.Families
open Family.Recursive (SameHeads)

variable {annotations : Nat → Option Nat} {ΓF ΓR : Context} {b : Block} {m : Member}
  {ps pre motives : List Expr} {l : Level} {motive : Expr} {ctor : Constructor}
  {cl : MutualConstructorLayout}

/-- The premises of `MutualConstructor` over given parameters, prefix, motives
and level. -/
structure Built (annotations : Nat → Option Nat) (ΓF ΓR : Context) (b : Block)
    (ps pre motives : List Expr) (l : Level) (m : Member) (motive : Expr) (ctor : Constructor)
    (cl : MutualConstructorLayout) : Prop where
  formed : ∃ u, HasSort ΓF ctor.type u
  opening : MutualConstructorOpening annotations ΓF b m ctor ps pre cl
  sorts : IndexedFieldSorts ΓF cl.fields cl.domains cl.resultIndices l cl.sorts cl.erasable
  fold : MutualFields annotations ΓF b ps pre motives (max (arrayFvb cl.fields) (arrayFvb pre))
    cl.fields cl.domains cl.hyps cl.calls cl.walked cl.recursiveFields cl.recursive
  separation : RecursiveSeparation cl.fields cl.walked cl.recursiveFields cl.resultIndices
  minor : RecursiveMinor cl.fields pre cl.resultIndices cl.hyps cl.calls motive cl.minor
    (apps (.const ctor.index (universes b.numUniverses b.large.toNat)) (ps ++ cl.fields))
    cl.minorDepth cl.minorType ctor.rhs
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) pre cl.fields cl.resultIndices
    (recursorHead b m)
    (apps (.const ctor.index (universes b.numUniverses b.large.toNat)) (ps ++ cl.fields)) ctor.rhs

/-- The relation of a block of any number of members. -/
theorem Built.mutual {L : MutualLayout}
    (h : Built annotations ΓF ΓR b L.params L.prefixVars L.motives L.blockLevel m motive ctor cl) :
    MutualConstructor annotations ΓF ΓR b L m motive ctor cl :=
  ⟨h.formed, h.opening, h.sorts, h.fold, h.separation, h.minor, h.equation⟩

theorem heads_of_single (single : b.members = [m]) : blockHeads b = [recursiveFamily b m] := by
  rw [blockHeads, single]
  rfl

/-- The relation of a block of one member. -/
theorem Built.recursive (h : Built annotations ΓF ΓR b ps pre [motive] l m motive ctor cl)
    (single : b.members = [m]) :
    RecursiveConstructor annotations ΓF ΓR b m ctor ps pre motive cl.minor l cl.erasable
      cl.recursive := by
  have heads := heads_of_single single
  have opening := h.opening
  exact ⟨h.formed, cl.shifted, cl.fields, cl.paramDomains, cl.domains, cl.resultIndices, cl.hyps,
    cl.calls, cl.walked, cl.recursiveFields, cl.minorDepth, cl.minorType, cl.sorts,
    ⟨opening.shift, opening.telescope, opening.paramCount, opening.fieldCount, opening.indexCount,
      opening.order, opening.fieldOrder, heads ▸ opening.independentParams,
      heads ▸ opening.independentIndices⟩,
    h.sorts, Recursive.single_fold single h.fold, h.separation, h.minor, h.equation⟩

/-- A fold without a recursive field keeps no hypothesis and no call, and no
field mentions the block. -/
theorem plain_of_fold {least : Nat}
    {fields domains hyps calls walked recursive : List Expr} {v : Bool}
    (fold : MutualFields annotations ΓF b ps pre motives least fields domains hyps calls walked
      recursive v) (off : v = false) :
    hyps = [] ∧ calls = [] ∧ ∀ a ∈ domains, Occurs a (blockHeads b) false := by
  induction fold with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | plain _ _ _ _ _ _ _ _ _ _ absent ih =>
    obtain ⟨hyps, calls, clear⟩ := ih off
    refine ⟨hyps, calls, fun a mem => ?_⟩
    rcases List.mem_append.mp mem with old | new
    · exact clear a old
    · exact List.mem_singleton.mp new ▸ absent
  | erased => cases off
  | recursive => cases off

/-- The relation of a block of one member without recursive fields. -/
theorem Built.indexed (h : Built annotations ΓF ΓR b ps pre [motive] l m motive ctor cl)
    (single : b.members = [m]) (off : cl.recursive = false) :
    IndexedConstructor annotations ΓF ΓR b m ctor ps pre motive cl.minor l cl.erasable := by
  have same : SameHeads (blockHeads b) [.const m.former.index []] := by
    rw [heads_of_single single]
    exact .cons ⟨_, _, _, rfl, rfl⟩ .nil
  obtain ⟨hyps, calls, clear⟩ := plain_of_fold h.fold off
  have opening := h.opening
  have minor := h.minor
  rw [hyps, calls] at minor
  refine ⟨h.formed, cl.shifted, cl.fields, cl.paramDomains, cl.domains, cl.resultIndices,
    cl.minorDepth, cl.minorType, cl.sorts,
    ⟨opening.shift, opening.telescope, opening.paramCount, opening.fieldCount, opening.indexCount,
      opening.fieldOrder, fun a mem => ?_,
      fun a mem => same.occurs (opening.independentIndices a mem)⟩,
    h.sorts, ⟨minor.localExpr, ?_, minor.equationBody⟩, h.equation⟩
  · rcases List.mem_append.mp mem with param | field
    · exact same.occurs (opening.independentParams a param)
    · exact same.occurs (clear a field)
  · simpa using minor.typeShape

end VLean.K.Family.Constructor
