import Spec.Rules.AdmissionDirect
import Proof.AdmissionSoundness.Reads

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.AdmissionRules

private def precedes (a b : Cell × ConLeche.Name) : Prop :=
  a.1.val < b.1.val ∨ a.1 = b.1 ∧ nameOrderKey a.2 < nameOrderKey b.2

private theorem precedesTrans {a b c : Cell × ConLeche.Name}
    (ab : precedes a b) (bc : precedes b c) : precedes a c := by
  rcases ab with h | ⟨eq,h⟩ <;> rcases bc with h' | ⟨eq',h'⟩
  · exact .inl (Nat.lt_trans h h')
  · exact .inl (eq' ▸ h)
  · exact .inl (eq ▸ h')
  · exact .inr ⟨eq.trans eq', List.lt_trans h h'⟩

private theorem sequenceOrder {d : DirectInputs} {t : NameTable} {xs : List (Cell × ConLeche.Name)}
    (h : d.nameSequence t xs) : xs.Pairwise precedes := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    have tail := ih (fun i r hr => h (i+1) r hr)
    refine .cons (fun b hb => ?_) tail
    cases xs with
    | nil => contradiction
    | cons c cs =>
      have ⟨succ,ord⟩ := h 0 a rfl
      have ⟨_,ord'⟩ := h 1 c rfl
      change d.nextName t a.1 a.2 = some c at succ
      unfold DirectInputs.orderedName at ord ord'
      rw [succ] at ord
      have ac : precedes a c := by
        by_cases eq : a.1 = c.1
        · exact .inr ⟨eq,by simpa [eq] using ord.2⟩
        · exact .inl (earlierRank ord.1 ord'.1 (by simpa [eq] using ord.2))
      rcases List.mem_cons.mp hb with rfl | mem
      · exact ac
      · exact precedesTrans ac (List.pairwise_cons.mp tail |>.1 b mem)

private theorem distinctNames {d : DirectInputs} {t : NameTable} {xs : List (Cell × ConLeche.Name)}
    (h : d.nameSequence t xs) : xs.Nodup := by
  apply (sequenceOrder h).imp
  rintro a _ hab rfl
  rcases hab with lt | ⟨_,lt⟩
  · exact Nat.lt_irrefl _ lt
  · exact List.lt_irrefl _ lt

-- The two conclusions identify exactly the columns on which the AIRs enforce
-- uniqueness. For constructors the sorting key is the parent, for members it
-- is the block. The index and slot columns stay attached to their own rows.
theorem directNameKeys {d : DirectInputs} {s : Store} {j : Inputs s} {cs ms}
    (v : d.Valid s j cs ms) :
    (cs.map fun (ind, _, _, name) => (ind, name)).Nodup ∧
    (ms.map fun (block, _, name) => (block, name)).Nodup :=
  ⟨distinctNames v.ctorOrder, distinctNames v.memberOrder⟩

end VLean.AdmissionSoundness
