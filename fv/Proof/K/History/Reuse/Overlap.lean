import Proof.K.History.Reuse.Overlap.Auxiliary

/-! Blocks that share one address have the same addresses.

`Shape` states its facts at `ids.address i`. This is the address of slot `i`
only when `i` is the slot of some address. Otherwise it is an arbitrary
digest, and `Shape` permits any such index for a child whose address is this
digest. `Addressed` excludes those indices. The slots of a batch provide it.
With it, equal addresses give equal indices. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock)

variable {ids : Assignment} {log : Log} {p p' : PublicBlock}

/-- Every constant of the block has the slot of some address. -/
def Addressed (ids : Assignment) (p : PublicBlock) : Prop :=
  ∀ x ∈ p.constants, ids.slot (ids.address x.index) = x.index

theorem Stored.addressed {key : OracleCircuit} {params : Array F} {b : Batch key params log}
    {i u : Nat} {type : VLean.Expr} (h : Stored b ids i u type) :
    ids.slot (ids.address i) = i := by
  obtain ⟨id, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := h
  change ids.slot (Address.read b.w.traces id) = i at slot
  rw [← slot, ids.address_slot]

theorem Slots.addressed {key : OracleCircuit} {params : Array F} {b : Batch key params log}
    (h : Slots b ids p) : Addressed ids p := by
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    exact (h.entries e he).addressed
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact (h.auxiliary r hr).addressed

/-- If two blocks share the address of a constant, every constant of the first
has the address of a constant of the second. -/
theorem Shape.overlap_address (left : Shape ids log p) (right : Shape ids log p')
    (good : ¬J0.Bad log) (funLog : J0.Functional log)
    (shared : ∃ c ∈ p.constants, ∃ d ∈ p'.constants, ids.address c.index = ids.address d.index) :
    ∀ x ∈ p.constants, ∃ y ∈ p'.constants, ids.address x.index = ids.address y.index := by
  obtain ⟨c, hc, d, hd, eq⟩ := shared
  obtain ⟨m, mem, m', mem', former⟩ := left.common_former good funLog right hc hd eq
  have same := left.same_members good funLog right mem mem' former
  intro x hx
  cases mem_constants.mp hx with
  | former at_ =>
    obtain ⟨_, at', eq⟩ := same.get at_
    exact ⟨_, mem_constants.mpr (.former at'), congrArg ids.address eq.former⟩
  | @ctor _ i _ _ at_ sub =>
    obtain ⟨o, at', eq⟩ := same.get at_
    have inside : i < o.ctors.length := eq.size ▸ (List.getElem?_eq_some_iff.mp sub).1
    have sub' := List.getElem?_eq_getElem inside
    have pair := right.block.pairs _ (List.mem_of_getElem? at') sub'
    rw [← eq.former] at pair
    exact ⟨_, mem_constants.mpr (.ctor at' sub'),
      pair_child_unique good funLog (left.block.pairs _ (List.mem_of_getElem? at_) sub) pair⟩
  | recursor at_ =>
    obtain ⟨_, at', eq⟩ := same.get at_
    exact ⟨_, mem_constants.mpr (.recursor at'), left.recursor_address good funLog right
      (List.mem_of_getElem? at_) (List.mem_of_getElem? at') eq⟩
  | @auxiliary i _ at_ =>
    have inside : i < p'.auxiliary.length :=
      left.auxiliary_length good funLog right same mem ▸ (List.getElem?_eq_some_iff.mp at_).1
    have at' := List.getElem?_eq_getElem inside
    exact ⟨_, mem_constants.mpr (.auxiliary at'),
      left.auxiliary_address good funLog right same at_ at'⟩

/-- If two blocks share a slot, every slot of the first is a slot of the second. -/
theorem Shape.overlap_of_addressed (left : Shape ids log p) (right : Shape ids log p')
    (good : ¬J0.Bad log) (funLog : J0.Functional log)
    (here : Addressed ids p) (there : Addressed ids p')
    (shared : ∃ c ∈ p.constants, ∃ d ∈ p'.constants, c.index = d.index) :
    ∀ x ∈ p.constants, ∃ y ∈ p'.constants, x.index = y.index := by
  obtain ⟨c, hc, d, hd, eq⟩ := shared
  intro x hx
  obtain ⟨y, hy, same⟩ := left.overlap_address right good funLog
    ⟨c, hc, d, hd, congrArg ids.address eq⟩ x hx
  exact ⟨y, hy, by rw [← here x hx, same, there y hy]⟩

end VLean.K.History.Reuse
