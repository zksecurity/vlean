import Proof.EndToEnd.Readback.Recursors.Labels

/-! Extend the 36 pin labels to all addresses and all recursor links. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl K J0 Encoder Pins Core Core.Admission
open K.History (Assignment)
open K.Slot.Reserved (addressPin)
open ConLeche (Name)

variable {params : Array F} {log : Log}

private def stem (a : Name) : Bool :=
  match a with
  | .str _ s => s.toList.take 3 != ['r', 'e', 'c']
  | _ => false

private theorem pin_stem : ∀ i : Index, stem (label i) = true := by decide
set_option maxHeartbeats 1000000 in
private theorem suffix_prefix : ∀ n : Number, (suffix n).toList.take 3 = ['r', 'e', 'c'] := by
  decide

private theorem pin_num (i : Index) (k : Nat) : label i ≠ .num .anonymous k := by
  intro eq
  have h := pin_stem i
  rw [eq] at h
  cases h

private theorem pin_rec (i : Index) (p : Name) (n : Number) : label i ≠ .str p (suffix n) := by
  intro eq
  have h := pin_stem i
  rw [eq, stem, suffix_prefix n] at h
  cases h

noncomputable def initial (params : Array F) (k : Nat) : Name := by
  classical
  exact if h : ∃ i : Index, addressSlot (addressPin params i) = k then
    label h.choose else .num .anonymous k

theorem initial_cases (params : Array F) (k : Nat) :
    initial params k = .num .anonymous k ∨
    ∃ i : Index, addressSlot (addressPin params i) = k ∧ initial params k = label i := by
  unfold initial
  split
  · rename_i h
    exact .inr ⟨_, h.choose_spec, rfl⟩
  · exact .inl rfl

theorem initial_injective (params : Array F) : Function.Injective (initial params) := by
  intro k l e
  rcases initial_cases params k with a|⟨i, hi, a⟩ <;>
    rcases initial_cases params l with b|⟨j, hj, b⟩ <;> rw [a, b] at e
  · exact (Name.num.inj e).2
  · exact (pin_num _ _ e.symm).elim
  · exact (pin_num _ _ e).elim
  · cases label_injective e
    exact hi.symm.trans hj

theorem initial_pinned (setup : K.History.Setup params log) (i : Index) :
    initial params (addressSlot (addressPin params i)) = label i := by
  obtain ⟨_, replay⟩ := setup.replay
  have yes : ∃ j : Index, addressSlot (addressPin params j) = addressSlot (addressPin params i) :=
    ⟨i, rfl⟩
  unfold initial
  rw [dite_eq_left yes]
  exact congrArg label (Pins.distinct replay setup.good (addressSlot_injective yes.choose_spec))

noncomputable def pinnedBase (params : Array F) : Base where
  name := initial params
  injective := initial_injective params
  apart := by
    intro i j n
    rcases initial_cases params i with e|⟨k, _, e⟩ <;> rw [e]
    · exact nofun
    · exact pin_rec k _ n

noncomputable def assignment (setup : K.History.Setup params log)
    (keep : List Declaration → Families.Context → Prop) : Assignment :=
  ⟨Encoder.addressSlot, (pinnedBase params).nameAt log, addressSlot_injective,
    (pinnedBase params).injective_nameAt setup.good setup.functional, keep⟩

theorem assign (setup : K.History.Setup params log)
    (keep : List Declaration → Families.Context → Prop) :
    ∃ ids : Assignment, ids.slot = Encoder.addressSlot ∧ ids.keep = keep ∧
      Pins.Named params ids ∧ Linked log ids := by
  refine ⟨assignment setup keep, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ((pinnedBase params).reserved setup i).trans (initial_pinned setup i)
  · intro p c n h
    exact (pinnedBase params).recursor setup.good setup.functional h

end VLean.EndToEnd.Recursors
