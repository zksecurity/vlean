import Proof.J0.AddressHeader
import Proof.K.Nested.Formation.SourceGroup.Reads
import Mathlib.Logic.Encodable.Basic

/-! The hypotheses on the log, the families and the slots hold together, and
the table has to be keyed by bound roots.

One log without collisions holds a block root over one digest, two bound roots
of it over two interface roots, and the address of the former at position zero
under each. Each address is the only former of one family. With both families
every hypothesis of `groupAt_member` holds at two slots that meet the premises
of `Homed`, and the table answers each slot at its own bound root. No table of
groups by structural root answers both slots. -/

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
    ⟨zero, address![54, 0, 0, 0], w 6⟩, ⟨w 6, w 5, w 7⟩,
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

theorem first_bound : Hash model 58 [w 2, w 10] (w 5) :=
  .step (next := w 3) (by decide) (.step (next := w 4) (by decide) (.step (by decide) .done))

theorem second_bound : Hash model 58 [w 2, w 11] (w 12) :=
  .step (next := w 3) (by decide) (.step (next := w 4) (by decide) (.step (by decide) .done))

/-- The two families. They share the structural root `w 2`. -/
def Both (g : SourceGroup) : Prop := g = family (w 7) ∨ g = family (w 13)

/-- The records and the addresses of the two slots. -/
def events : List Event :=
  [((7, [0, 4, 0]), 1), ((28, 0 :: w 7), 1), ((7, [1, 4, 0]), 1), ((28, 1 :: w 13), 1)]

/-- The slot numbers of the two identifiers. -/
def decoders (d : Decoders) : Decoders :=
  { d with slot := fun id => if id = 0 then slot (w 7) else slot (w 13) }

theorem families : Families model slot Both := by
  rintro g (rfl | rfl)
  · exact ⟨_, _, first_rooted⟩
  · exact ⟨_, _, second_rooted⟩

theorem homed (d : Decoders) : Homed model events (decoders d) Both := by
  intro id u tail address _ _ _
  by_cases first : id = 0
  · exact ⟨_, .inl rfl, _, List.mem_singleton_self _, by simp [decoders, first]⟩
  · exact ⟨_, .inr rfl, _, List.mem_singleton_self _, by simp [decoders, first]⟩

theorem addresses (d : Decoders) {id : F} {address : Digest}
    (sent : ((28, id :: address), (1 : F)) ∈ events) : (decoders d).slot id = slot address := by
  simp only [events, List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil,
    or_false, and_true] at sent
  rcases sent with ⟨wrong, _⟩ | ⟨_, rfl, rfl⟩ | ⟨wrong, _⟩ | ⟨_, rfl, rfl⟩
  · exact absurd wrong (by decide)
  · rfl
  · exact absurd wrong (by decide)
  · rfl

/-- The hypotheses of `groupAt_member` hold together at two families with one
structural root, and the table by bound root answers the slot of each. -/
theorem hypotheses_satisfiable (d : Decoders) :
    ¬Bad model ∧ Functional model ∧ Function.Injective slot ∧ Families model slot Both ∧
      Homed model events (decoders d) Both ∧
      (∀ {id : F} {address : Digest}, ((28, id :: address), (1 : F)) ∈ events →
        (decoders d).slot id = slot address) ∧
      Opens model 0 0 1 [w 9] (w 2) ∧
      ∀ {id : F} {interfaces bound address : Digest},
        (id, interfaces, bound, address) ∈ [(0, w 10, w 5, w 7), (1, w 11, w 12, w 13)] →
        Hash model 58 [w 2, interfaces] bound ∧ MemberAddress model (w 2) interfaces 0 address ∧
        ((28, id :: address), (1 : F)) ∈ events ∧ ((7, [id, 4, 0]), (1 : F)) ∈ events ∧
        Both (groupAt model slot Both bound) ∧
        ∃ m, (groupAt model slot Both bound).members[0]? = some m ∧
          m.former.index = (decoders d).slot id := by
  refine ⟨model_good, model_functional, slot_injective, families, homed d, addresses d, opens, ?_⟩
  intro id interfaces bound address listed
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
  rcases listed with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have request : ((28, 0 :: w 7), (1 : F)) ∈ events := by decide
    have record : ((7, [0, 4, 0]), (1 : F)) ∈ events := by decide
    exact ⟨first_bound, first_address, request, record,
      groupAt_member model_good model_functional slot_injective families (homed d) (addresses d)
        first_bound opens.chain first_address request ⟨[], record⟩⟩
  · have request : ((28, 1 :: w 13), (1 : F)) ∈ events := by decide
    have record : ((7, [1, 4, 0]), (1 : F)) ∈ events := by decide
    exact ⟨second_bound, second_address, request, record,
      groupAt_member model_good model_functional slot_injective families (homed d) (addresses d)
        second_bound opens.chain second_address request ⟨[], record⟩⟩

/-- The bound root in the key of the table is needed. Under the same
hypotheses both slots are formers at position zero under the structural root
`w 2`, and they are different slots, so no table of groups by structural root
answers both. -/
theorem structural_insufficient (d : Decoders) (tables : Digest → SourceGroup) :
    ¬∀ {root interfaces address : Digest} {i id : F},
      MemberAddress model root interfaces i address →
      ((28, id :: address), (1 : F)) ∈ events →
      ∃ m, (tables root).members[i.val]? = some m ∧ m.former.index = (decoders d).slot id := by
  intro answers
  obtain ⟨m, at_, index⟩ := answers first_address (id := 0) (by decide)
  obtain ⟨m', at', index'⟩ := answers second_address (id := 1) (by decide)
  cases Option.some.inj (at_.symm.trans at')
  have same : slot (w 7) = slot (w 13) := index.symm.trans index'
  exact absurd (slot_injective same) (by decide)

end VLean.K.Nested.Formation.SourceGroup.Witness
