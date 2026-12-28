import Proof.EndToEnd.Readback.Recursors.Pins

/-! Give every recursor its parent's name with the required suffix.
This uses only block positions. The remaining addresses can take any
distinct names outside the recursor namespace. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl K J0 Encoder
open K.History (Assignment)
open K.Slot.Reserved (addressPin)
open ConLeche (Name)

structure Base where
  name : Nat → Name
  injective : Function.Injective name
  apart : ∀ i j n, name i ≠ .str (name j) (suffix n)

def Linked (log : Log) (ids : Assignment) : Prop :=
  ∀ p c n, Link log p c n →
    ids.name (ids.slot c) = .str (ids.name (ids.slot p)) (suffix n)

namespace Base
variable (base : Base) {params : Array F} {log : Log} {p c : J0.Digest}
  {i : Nat} {n : Number}

def Derived (log : Log) (i : Nat) (a : Name) : Prop :=
  ∃ p c n, Link log p c n ∧ addressSlot c = i ∧ a = .str (base.name (addressSlot p)) (suffix n)

noncomputable def nameAt (log : Log) (i : Nat) : Name := by
  classical
  exact if h : ∃ a, base.Derived log i a then h.choose else base.name i

theorem cases_name (log : Log) (i : Nat) :
    base.nameAt log i = base.name i ∨ base.Derived log i (base.nameAt log i) := by
  unfold nameAt
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem normal (bare : ∀ p c n, Link log p c n → addressSlot c = i → False) :
    base.nameAt log i = base.name i := by
  rcases base.cases_name log i with eq|⟨p, c, n, h, e, _⟩
  · exact eq
  · exact (bare p c n h e).elim

theorem recursor (good : ¬Bad log) (functional : Functional log) (h : Link log p c n) :
    base.nameAt log (addressSlot c) = .str (base.nameAt log (addressSlot p)) (suffix n) := by
  have e : base.nameAt log (addressSlot p) = base.name (addressSlot p) := by
    apply base.normal
    intro x y m r eq
    cases addressSlot_injective eq
    exact r.disjoint good h
  rw [e]
  have yes : ∃ a, base.Derived log (addressSlot c) a := ⟨_, p, c, n, h, rfl, rfl⟩
  unfold nameAt
  rw [dite_eq_left yes]
  obtain ⟨p', c', n', other, eq, value⟩ := yes.choose_spec
  cases addressSlot_injective eq
  obtain ⟨rfl, rfl⟩ := h.parent_unique good functional other
  exact value

theorem injective_nameAt (good : ¬Bad log) (functional : Functional log) :
    Function.Injective (base.nameAt log) := by
  intro i j eq
  rcases base.cases_name log i with left|⟨p, c, n, h, hi, left⟩ <;>
    rcases base.cases_name log j with right|⟨p', c', n', h', hj, right⟩ <;>
    rw [left, right] at eq
  · exact base.injective eq
  · exact (base.apart _ _ _ eq).elim
  · exact (base.apart _ _ _ eq.symm).elim
  · obtain ⟨a, b⟩ := Name.str.inj eq
    cases addressSlot_injective (base.injective a)
    cases suffix_injective b
    cases h.child_unique good functional h'
    exact hi.symm.trans hj

theorem reserved (setup : K.History.Setup params log) (i : Pins.Index) :
    base.nameAt log (addressSlot (addressPin params i)) =
      base.name (addressSlot (addressPin params i)) := by
  apply base.normal
  intro p c n h eq
  cases addressSlot_injective eq
  exact Pins.not_child setup i h

end Base
end VLean.EndToEnd.Recursors
