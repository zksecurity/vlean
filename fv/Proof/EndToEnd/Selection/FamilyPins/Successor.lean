import Proof.EndToEnd.Selection.Eligible

/-! A reserved block that declares `Nat.zero` also declares `Nat.succ`. This
form does not need an admission step of the block, only the names of its
recursors, so it applies to a block that is still being checked. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.FamilyPins
open Core Core.Families Core.Admission TermAdmission
open FamilySoundness.NestedRelaxedRoleSlots (blockMatches_decode)
open ConLeche (natZeroName natSuccName)
open K.History
open private together paired from Proof.EndToEnd.Selection.Eligible

theorem successor_entry {b : Core.Families.Block} {h : Reserved.History}
    (suffix : ∀ m ∈ b.members, m.recursor.name = .str m.former.name "rec")
    (matched : Reserved.blockMatches h b = true) {e : Entry} (member : e ∈ b.entries)
    (zero : e.constant.name = natZeroName) :
    ∃ f ∈ b.entries, f.constant.name = natSuccName := by
  obtain ⟨m, id, only, found, former, size, ctor⟩ := blockMatches_decode matched
  have pair := paired found
  simp only [together, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at pair
  obtain ⟨m', mem, entry⟩ := Closure.entryMember member
  obtain rfl : m' = m := by simpa [only] using mem
  rcases entry with former' | recursor | ⟨c, hc, eq⟩
  · exact (pair.1 (former.symm.trans ((congrArg Constant.name former').symm.trans zero))).elim
  · rw [recursor, suffix _ mem] at zero
    simp [ConLeche.natZeroName] at zero
  · obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp hc
    have lt : k < id.constructors.length := by
      rw [size]; exact (List.getElem?_eq_some_iff.mp get).1
    have name := ctor k c _ get (List.getElem?_eq_getElem lt)
    have present : natZeroName ∈ id.constructors.map Prod.fst := List.mem_map.mpr
      ⟨_, List.getElem_mem lt, name.symm.trans ((congrArg Constant.name eq).symm.trans zero)⟩
    obtain ⟨ct, hct, named⟩ := List.mem_map.mp (pair.2.resolve_left (not_not.mpr present))
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hct
    have bound : j < m'.ctors.length := by
      rw [← size]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨f, hf, feq⟩ := Closure.ctorEntry mem (List.getElem_mem bound)
    exact ⟨f, hf, (congrArg Constant.name feq).trans
      ((ctor _ _ _ (List.getElem?_eq_getElem bound) hj).trans named)⟩

end VLean.EndToEnd.Selection.FamilyPins

#print axioms VLean.EndToEnd.Selection.FamilyPins.successor_entry
