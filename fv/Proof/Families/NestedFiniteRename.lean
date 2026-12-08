import ConLeche.Kernel.Name

/-!
A finite injective assignment of constant names extends to an injective
renaming of all names. This lets the certificate transport use ordinary
injectivity lemmas without asking the history's total placeholder map to
be a permutation. Only the finite names that the certificate reads are
prescribed.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedFiniteRename
open ConLeche

def swap (a b x : Name) : Name := if x = a then b else if x = b then a else x

theorem swap_self (a b : Name) : swap a b a = b := by simp [swap]

theorem swap_fixed {a b x : Name} (ha : x ≠ a) (hb : x ≠ b) : swap a b x = x := by
  simp [swap,ha,hb]

theorem swap_twice (a b x : Name) : swap a b (swap a b x) = x := by
  by_cases ha : x = a
  · subst x
    by_cases hab : a = b
    · simp [swap,hab]
    · simp [swap,hab,Ne.symm hab]
  · by_cases hb : x = b
    · subst x
      simp [swap,ha]
    · simp [swap,ha,hb]

theorem swap_injective (a b : Name) : Function.Injective (swap a b) := by
  intro x y h
  have h' := congrArg (swap a b) h
  simpa only [swap_twice] using h'

theorem finite_injective_rename (pairs : List (Name × Name))
    (sources : (pairs.map Prod.fst).Nodup) (targets : (pairs.map Prod.snd).Nodup) :
    ∃ r : Name → Name, Function.Injective r ∧ ∀ a b, (a,b) ∈ pairs → r a = b := by
  induction pairs with
  | nil => exact ⟨id,fun _ _ h => h,by simp⟩
  | cons pair pairs ih =>
    rcases pair with ⟨a,b⟩
    obtain ⟨r,hinj,hmaps⟩ := ih (List.nodup_cons.mp sources).2 (List.nodup_cons.mp targets).2
    refine ⟨fun x => swap (r a) b (r x),?_,?_⟩
    · exact (swap_injective _ _).comp hinj
    · intro x y h
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact swap_self _ _
      · have hx : x ≠ a := by
          intro heq
          exact (List.nodup_cons.mp sources).1 (List.mem_map.mpr ⟨(x,y),h,heq⟩)
        have hy : y ≠ b := by
          intro heq
          exact (List.nodup_cons.mp targets).1 (List.mem_map.mpr ⟨(x,y),h,heq⟩)
        change swap (r a) b (r x) = y
        rw [hmaps x y h]
        apply swap_fixed
        · intro heq
          exact hx (hinj ((hmaps x y h).trans heq))
        · exact hy

theorem finite_injective_rename_fixing_anonymous (pairs : List (Name × Name))
    (sources : (pairs.map Prod.fst).Nodup) (targets : (pairs.map Prod.snd).Nodup)
    (anonymous : (.anonymous,.anonymous) ∈ pairs) :
    ∃ r : Name → Name, Function.Injective r ∧ r .anonymous = .anonymous ∧
      ∀ a b, (a,b) ∈ pairs → r a = b := by
  obtain ⟨r,hinj,hmaps⟩ := finite_injective_rename pairs sources targets
  exact ⟨r,hinj,hmaps _ _ anonymous,hmaps⟩

end VLean.FamilySoundness.NestedFiniteRename
