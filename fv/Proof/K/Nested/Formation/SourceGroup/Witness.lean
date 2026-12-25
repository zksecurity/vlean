import Proof.K.Nested.Formation.SourceGroup.Reads
import Mathlib.Logic.Encodable.Basic

/-! The hypotheses on the log, the families and the slots hold together, and
`Families.single` cannot be dropped.

One log without collisions holds a block root over one digest, two bound roots
of it over two interface roots, and the address of the former at position zero
under each. With the first address as the only family, every hypothesis of
`groupAt_member` holds at a slot that meets the premises of `Homed`, and the
table returns this family. With both addresses, each of the two families has
its evidence, but no table of groups by structural root answers both slots. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup.Witness
open Swirl J0 Expressions Core Core.Families Core.Families.Nested

/-- The digest with all limbs `n`. -/
def w (n : F) : Digest := List.replicate 8 n

/-- A block root `w 2` over the digest `w 9`, its bound roots `w 5` and `w 12`
over the interface roots `w 10` and `w 11`, and the addresses `w 7` and `w 13`
of the former at position zero. -/
def model : Log :=
  [⟨zero, blockHeader 0 0 1, w 1⟩, ⟨w 1, w 9, w 2⟩,
    ⟨zero, header 58, w 3⟩, ⟨w 3, w 2, w 4⟩, ⟨w 4, w 10, w 5⟩,
    ⟨zero, [54, 0, 0, 0, 0, 0, 0, 0], w 6⟩, ⟨w 6, w 5, w 7⟩,
    ⟨w 4, w 11, w 12⟩, ⟨w 6, w 12, w 13⟩]

theorem model_good : ¬Bad model := by
  unfold Bad
  decide

theorem model_functional : Functional model := by
  unfold Functional
  decide

/-- Slot numbers: any injective numbering of the digests. -/
def slot : Digest → Nat := Encodable.encode

theorem slot_injective : Function.Injective slot := Encodable.encode_injective

/-- A family with one member whose former has the address `address`. -/
def family (address : Digest) : SourceGroup :=
  ⟨0, 0, [⟨⟨slot address, .anonymous, .bvar 0⟩, 0, []⟩], false⟩

theorem opens : Opens model 0 0 1 [w 9] (w 2) :=
  ⟨.step (next := w 1) (by decide) (.step (by decide) .done), by decide, by decide⟩

private theorem rooted {interfaces bound address : Digest}
    (inner : (⟨w 4, interfaces, bound⟩ : Call) ∈ model)
    (outer : (⟨w 6, bound, address⟩ : Call) ∈ model) :
    Rooted model slot (family address) (w 2) interfaces where
  header := ⟨0, 0, 1, [w 9], rfl, rfl, rfl, opens.chain⟩
  members := by
    intro j m at_
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ m = ⟨⟨slot address, .anonymous, .bvar 0⟩, 0, []⟩ := by
      cases j with
      | zero => exact ⟨rfl, (Option.some.inj at_).symm⟩
      | succ j => simp [family] at at_
    exact ⟨0, address, rfl,
      ⟨bound, .step (next := w 3) (by decide) (.step (next := w 4) (by decide) (.step inner .done)),
        .step (next := w 6) (by decide) (.step outer .done)⟩, rfl⟩

theorem first_rooted : Rooted model slot (family (w 7)) (w 2) (w 10) :=
  rooted (bound := w 5) (by decide) (by decide)

theorem second_rooted : Rooted model slot (family (w 13)) (w 2) (w 11) :=
  rooted (bound := w 12) (by decide) (by decide)

private theorem address {interfaces bound address : Digest}
    (inner : (⟨w 4, interfaces, bound⟩ : Call) ∈ model)
    (outer : (⟨w 6, bound, address⟩ : Call) ∈ model) :
    MemberAddress model (w 2) interfaces 0 address :=
  ⟨bound, .step (next := w 3) (by decide) (.step (next := w 4) (by decide) (.step inner .done)),
    .step (next := w 6) (by decide) (.step outer .done)⟩

theorem first_address : MemberAddress model (w 2) (w 10) 0 (w 7) :=
  address (bound := w 5) (by decide) (by decide)

theorem second_address : MemberAddress model (w 2) (w 11) 0 (w 13) :=
  address (bound := w 12) (by decide) (by decide)

/-- The hypotheses of `groupAt_member` hold together at a family with a
member, at a root that opens to a digest, and at a slot that meets the
premises of `Homed`. The table then returns this family. -/
theorem hypotheses_satisfiable (d : Decoders) :
    ∃ (log : Log) (slot : Digest → Nat) (Group : SourceGroup → Prop) (events : List Event)
      (d' : Decoders) (g : SourceGroup) (root interfaces address : Digest) (id u : F),
      ¬Bad log ∧ Functional log ∧ Function.Injective slot ∧ Families log slot Group ∧
      Homed log events d' Group ∧
      (∀ {id : F} {address : Digest}, ((28, id :: address), (1 : F)) ∈ events →
        d'.slot id = slot address) ∧
      Group g ∧ g.members.length = 1 ∧ Opens log u 0 1 [w 9] root ∧
      MemberAddress log root interfaces 0 address ∧
      ((28, id :: address), (1 : F)) ∈ events ∧ ((7, [id, 4, u]), (1 : F)) ∈ events ∧
      groupAt log slot Group root = g := by
  let events : List Event := [((7, [0, 4, 0]), 1), ((28, 0 :: w 7), 1)]
  let d' : Decoders := { d with slot := fun _ => slot (w 7) }
  have families : Families model slot (· = family (w 7)) := by
    refine ⟨fun same => same ▸ ⟨_, _, first_rooted⟩, ?_⟩
    rintro g g' root x x' rfl rfl h h' nonempty
    exact (h.root_eq model_good slot_injective h' nonempty).2
  have homed : Homed model events d' (· = family (w 7)) := fun _ _ _ =>
    ⟨_, rfl, _, List.mem_singleton_self _, rfl⟩
  have addresses : ∀ {id : F} {address : Digest}, ((28, id :: address), (1 : F)) ∈ events →
      d'.slot id = slot address := by
    intro id address sent
    simp only [events, List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil,
      or_false] at sent
    rcases sent with ⟨⟨wrong, _⟩, _⟩ | ⟨⟨_, _, rfl⟩, _⟩
    · exact absurd wrong (by decide)
    · rfl
  have found := groupAt_member (count := 1) (u := 0) (np := 0) model_good model_functional
    slot_injective families homed addresses opens.chain rfl first_address
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ⟨[], List.mem_cons_self⟩ (by decide)
  exact ⟨model, slot, _, events, d', _, _, _, _, 0, 0, model_good, model_functional, slot_injective,
    families, homed, addresses, rfl, rfl, opens, first_address,
    List.mem_cons_of_mem _ (List.mem_singleton_self _), List.mem_cons_self, found.1⟩

/-- Without `Families.single` the conclusion fails. Both families have their
evidence at the structural root `w 2`, under different interface roots. Both
slots are formers at position zero under this root, and they are different
slots, so no table of groups by structural root answers both. -/
theorem single_needed (d : Decoders) :
    ∃ (log : Log) (slot : Digest → Nat) (Group : SourceGroup → Prop) (events : List Event)
      (d' : Decoders), ¬Bad log ∧ Functional log ∧ Function.Injective slot ∧
      (∀ {g}, Group g → ∃ root interfaces, Rooted log slot g root interfaces) ∧
      Homed log events d' Group ∧
      (∀ {id : F} {address : Digest}, ((28, id :: address), (1 : F)) ∈ events →
        d'.slot id = slot address) ∧
      ∀ tables : Digest → SourceGroup,
        ¬∀ {root interfaces address : Digest} {i id : F},
          MemberAddress log root interfaces i address →
          ((28, id :: address), (1 : F)) ∈ events →
          ∃ m, (tables root).members[i.val]? = some m ∧ m.former.index = d'.slot id := by
  let events : List Event := [((28, 0 :: w 7), 1), ((28, 1 :: w 13), 1)]
  let d' : Decoders := { d with slot := fun id => if id = 0 then slot (w 7) else slot (w 13) }
  refine ⟨model, slot, fun g => g = family (w 7) ∨ g = family (w 13), events, d', model_good,
    model_functional, slot_injective, ?_, ?_, ?_, ?_⟩
  · rintro g (rfl | rfl)
    · exact ⟨_, _, first_rooted⟩
    · exact ⟨_, _, second_rooted⟩
  · intro id u tail address _ _ _
    by_cases first : id = 0
    · exact ⟨_, .inl rfl, _, List.mem_singleton_self _, by simp [d', first]⟩
    · exact ⟨_, .inr rfl, _, List.mem_singleton_self _, by simp [d', first]⟩
  · intro id address sent
    simp only [events, List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil,
      or_false, and_true] at sent
    rcases sent with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · rfl
    · rfl
  · intro tables answers
    obtain ⟨m, at_, index⟩ := answers first_address (id := 0) List.mem_cons_self
    obtain ⟨m', at', index'⟩ := answers second_address (id := 1)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    cases Option.some.inj (at_.symm.trans at')
    have same : slot (w 7) = slot (w 13) := index.symm.trans index'
    exact absurd (slot_injective same) (by decide)

end VLean.K.Nested.Formation.SourceGroup.Witness
