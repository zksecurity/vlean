import Proof.TermAdmission.HistoryNames

/-!
Extend the positional slot encoding to the proof's internal names on every
slot. Names outside the slot encoding go under a fresh hierarchical root.
Only injectivity is needed, so no finite-reference restriction is added to
the public rule.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedIndexRename
open ConLeche VLean.TermAdmission

def Numeric (name : Name) : Prop := ∃ i, name = .num .anonymous i

def indexRename (n : Nat → Name) (root : Nat) : Name → Name
  | .num .anonymous i => n i
  | .anonymous => .anonymous
  | name => scopeNestedName root name

theorem indexRename_slot (n : Nat → Name) (root i : Nat) :
    indexRename n root (.num .anonymous i) = n i := rfl

theorem indexRename_anonymous (n : Nat → Name) (root : Nat) :
    indexRename n root .anonymous = .anonymous := rfl

theorem indexRename_other (n : Nat → Name) (root : Nat) {name : Name}
    (ha : name ≠ .anonymous) (hn : ¬Numeric name) :
    indexRename n root name = scopeNestedName root name := by
  cases name with
  | anonymous => exact (ha rfl).elim
  | str => rfl
  | num p i =>
    cases p with
    | anonymous => exact (hn ⟨i,rfl⟩).elim
    | str => rfl
    | num => rfl

theorem scope_not_numeric (root : Nat) {name : Name} (ha : name ≠ .anonymous) :
    ¬Numeric (scopeNestedName root name) := by
  rintro ⟨i,hi⟩
  cases name with
  | anonymous => exact ha rfl
  | str => cases hi
  | num p k =>
    have hp := (Name.num.inj hi).1
    exact scopeNestedName_ne_anon root p hp

theorem image_apart {n : Nat → Name} {bound : Nat}
    (bounded : ∀ i, Numeric (n i) ∨ rootNumber (n i) ≤ bound)
    (i : Nat) {name : Name} (ha : name ≠ .anonymous) :
    n i ≠ scopeNestedName (bound+1) name := by
  intro same
  rcases bounded i with numeric | low
  · exact scope_not_numeric (bound+1) ha (same ▸ numeric)
  · rw [same,rootNumber_scoped] at low
    omega

private theorem classify (name : Name) :
    name = .anonymous ∨ Numeric name ∨ (name ≠ .anonymous ∧ ¬Numeric name) := by
  by_cases ha : name = .anonymous
  · exact .inl ha
  · by_cases hn : Numeric name
    · exact .inr (.inl hn)
    · exact .inr (.inr ⟨ha,hn⟩)

theorem indexRename_injective {n : Nat → Name} {bound : Nat}
    (inj : Function.Injective n) (nonanon : ∀ i, n i ≠ .anonymous)
    (bounded : ∀ i, Numeric (n i) ∨ rootNumber (n i) ≤ bound) :
    Function.Injective (indexRename n (bound+1)) := by
  intro a b same
  rcases classify a with rfl | ⟨i,rfl⟩ | ⟨ha,hna⟩ <;>
    rcases classify b with rfl | ⟨j,rfl⟩ | ⟨hb,hnb⟩
  · rfl
  · exact (nonanon j same.symm).elim
  · rw [indexRename_anonymous,indexRename_other n _ hb hnb] at same
    exact (scopeNestedName_ne_anon _ _ same.symm).elim
  · exact (nonanon i same).elim
  · exact congrArg (Name.num .anonymous) (inj same)
  · rw [indexRename_slot,indexRename_other n _ hb hnb] at same
    exact (image_apart bounded i hb same).elim
  · rw [indexRename_other n _ ha hna,indexRename_anonymous] at same
    exact (scopeNestedName_ne_anon _ _ same).elim
  · rw [indexRename_other n _ ha hna,indexRename_slot] at same
    exact (image_apart bounded j ha same.symm).elim
  · rw [indexRename_other n _ ha hna,indexRename_other n _ hb hnb] at same
    exact scopeNestedName_injective _ same

theorem history_indexRename {xs : List VLean.Core.Admission.Declaration}
    {Γ : VLean.Core.Families.Context} (history : VLean.Core.Admission.Admits xs Γ)
    (aux : List Name) (ha : ∀ name ∈ aux, name ≠ .anonymous) :
    ∃ r : Name → Name, Function.Injective r ∧ r .anonymous = .anonymous ∧
      ∀ i, r (.num .anonymous i) = (historyNames xs aux).constant i := by
  let bound := nestedNameRoot xs aux
  let r := indexRename (historyNames xs aux).constant (bound+1)
  refine ⟨r,indexRename_injective (fun _ _ h => historyNamesInjective history aux h)
    (historyNames_ne_anonymous xs aux ha) (historyNames_rootBound xs aux),rfl,fun _ => rfl⟩

end VLean.FamilySoundness.NestedIndexRename
