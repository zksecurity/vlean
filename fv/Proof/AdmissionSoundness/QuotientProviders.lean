import Proof.AdmissionSoundness.QuotientPackage
import Proof.AdmissionSoundness.ValueResolution

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

set_option maxHeartbeats 1500000 in
theorem quotientFields {s : Store} {j : Inputs s} (k : Part) (i : Cell) {core : Value}
    (role : (s.slot i).kind = kind k) (row : Admission s j (publication s i core)) :
    s.stored .slot i ∧ (s.slot i).name = memberName k ∧
    ∃ t q, j.available (.check (s.slot i).ty t q) ∧ Lt28 q (s.slot i).rank := by
  have head : (publication s i core).head?.map Publication.fact = some (.address i (s.slot i).address) := rfl
  generalize he : publication s i core = pubs at row head
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
    expose_names
    first | rw [‹(s.slot c).kind = 0›] at role | rw [‹(s.slot c).kind = 1›] at role
          | rw [‹(s.slot c).kind = 2›] at role | rw [‹(s.slot c).kind = 3›] at role
          | rw [‹(s.slot c).kind = 7›] at role | rw [‹(s.slot c).kind = 8›] at role
          | rw [‹(s.slot c).kind = 9›] at role | rw [‹(s.slot c).kind = 10›] at role
    cases k <;> try (exact (of_decide_eq_false rfl role).elim)
  all_goals
    refine ⟨‹s.allStored .slot _› c (by simp),by assumption,_,_,‹j.read (.check ..)›.1,?_⟩
    rwa [‹(s.slot c).rank = rank›]

theorem quotientStoreAir {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses) :
    (∀ i, s.stored .slot i → s.privateSlot i = true → Ranged (s.slot i).kind ∧ Le28 (s.slot i).kind 6) ∧
    (∀ a b, s.stored .slot a → s.stored .slot b → s.privateSlot a = false → s.privateSlot b = false →
      (s.slot a).name = (s.slot b).name → a = b) := by
  refine ⟨?_,v.publicNamesUnique⟩
  intro i hi hp
  obtain ⟨hr,_,_,_,_,_,_,_,_,privateRow,_,_⟩ := v.slots i hi
  exact ⟨hr,(privateRow hp).2.2⟩

theorem rolePublic {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) {i : Cell} {k : Part}
    (stored : s.stored .slot i) (role : (s.slot i).kind = kind k) : s.privateSlot i = false := by
  cases hp : s.privateSlot i with
  | false => rfl
  | true =>
    have le := ((quotientStoreAir tr.valid).1 i stored hp).2
    rw [role] at le
    have impossible : ¬Le28 (kind k) 6 := by cases k <;> unfold Le28 Ranged <;> decide
    exact (impossible le).elim

theorem roleOwner {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) {i : Cell} {k : Part}
    (stored : s.stored .slot i) (role : (s.slot i).kind = kind k) : i = slot k := by
  obtain ⟨_,row⟩ := tr.admissions i stored k role
  have atSlot := quotientFields k (slot k) (tr.kinds k) (tr.rows k).1.choose_spec
  exact tr.valid.publicNamesUnique i (slot k) stored atSlot.1 (rolePublic tr stored role)
    (rolePublic tr atSlot.1 (tr.kinds k)) ((quotientFields k i role row).2.1.trans atSlot.2.1.symm)

theorem typedOwner {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) (k : Part) {i u t r : Cell}
    (role : (s.slot i).kind = kind k) (typed : j.available (.constType i u t r)) :
    i = slot k ∧ u = (s.slot i).u ∧ t = (s.slot i).ty ∧ r = (s.slot i).rank := by
  obtain ⟨core,row,hp⟩ := tr.producers k i u t r role typed
  have id := roleOwner tr (quotientFields k i role row).1 role
  simpa [publication] using And.intro id hp

theorem sourceProviders {s : Store} {j : Inputs s} {eq slot names base order reserved buses}
    (tr : CheckedPackage s j eq slot names base order reserved buses) (k : Part) (c u : Nat) (t : Expr) (r : Nat)
    (read : (observed s j).constType c u t r) (role : (s.slot (Fin.ofNat _ c)).kind = kind k) :
    c = (slot k).val ∧ u = (s.slot (slot k)).u.val ∧ t = s.term (s.slot (slot k)).ty ∧
      r = (s.slot (slot k)).rank.val := by
  obtain ⟨i,ar,e,q,rfl,rfl,rfl,rfl,typed⟩ := read
  have id : Fin.ofNat 2013265921 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [id] at role
  obtain ⟨rfl,rfl,rfl,rfl⟩ := typedOwner tr k role typed
  exact ⟨rfl,rfl,rfl,rfl⟩

end VLean.AdmissionSoundness.QuotientPackage
