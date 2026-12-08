import Proof.Families.NestedPublicSourceCertificate
import Proof.Families.NestedRelaxedGate

/-!
# Freshness of the block's slots and the literal entries, as finite readings

The relaxed certificate's freshness premise (`slotPrivate` false and no stored type at each of the block's
constants) is negative, so a positive `Holds` cannot give it. Two finite readings close it:

* `freshB F p` at the constructed context `Fact.context F`: the facts hold no type at a block constant's
  index (the context's `slotPrivate` is `false` everywhere and its `constType` is membership in `F`);
* `freshBoundB bound p` at a real context with the callback `FreshFrom before bound`: every slot from
  `bound` on is unused and not private (the context's size, read from the history); the block's slots are
  all at or above the bound.

`slotsValidB`/`entries_of_slotsValidB` wrap the literal entries: the slots `G` actually uses are validated
from the facts (`natEntryB`, `stringEntryB`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicSourceFresh
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicSourceCertificate VLean.FamilySoundness.NestedRelaxedGate

/-- No fact of `F` types a slot of the block. -/
def freshB (F : List Fact) (p : PublicBlock) : Bool :=
  F.all fun
    | .type i _ _ _ => !(p.constants.any fun c => c.index == i)
    | _ => true

theorem fresh_of_freshB {F : List Fact} {p : PublicBlock} (h : freshB F p = true) :
    ∀ c ∈ p.constants, (Fact.context F).1.slotPrivate c.index = false ∧
      ∀ u t q, ¬(Fact.context F).1.constType c.index u t q := by
  intro c hc
  refine ⟨rfl, fun u t q hq => ?_⟩
  have := List.all_eq_true.mp h _ hq
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  exact this c hc (by simp)

/-- Every slot from `bound` on is unused and not private. -/
def FreshFrom (before : Context) (bound : Nat) : Prop :=
  ∀ i, bound ≤ i → before.1.slotPrivate i = false ∧ ∀ u t q, ¬before.1.constType i u t q

def freshBoundB (bound : Nat) (p : PublicBlock) : Bool := p.constants.all fun c => decide (bound ≤ c.index)

theorem fresh_of_freshBoundB {before : Context} {bound : Nat} (hb : FreshFrom before bound)
    {p : PublicBlock} (h : freshBoundB bound p = true) :
    ∀ c ∈ p.constants, before.1.slotPrivate c.index = false ∧
      ∀ u t q, ¬before.1.constType c.index u t q := by
  intro c hc
  exact hb c.index (by simpa using List.all_eq_true.mp h c hc)

/-- The validated literal slots of a gate configuration. -/
def slotsValidB (F : List Fact) (G : GateCfg) : Bool :=
  (match G.natSlot with | some s => natEntryB F s | none => true) &&
    (match G.strSlot with | some s => stringEntryB F s | none => true)

theorem entries_of_slotsValidB {before : Context} {F : List Fact} (hold : Holds before F) {G : GateCfg}
    (h : slotsValidB F G = true) : Entries before.1 G := by
  unfold slotsValidB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have := h.1
    simp only [hs] at this
    exact natEntry_of_B hold this
  · have := h.2
    simp only [hs] at this
    exact stringEntry_of_B hold this

end VLean.FamilySoundness.NestedPublicSourceFresh
