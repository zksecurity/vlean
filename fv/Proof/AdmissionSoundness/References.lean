import Proof.AdmissionSoundness.Formation

set_option autoImplicit false

namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Check may visit a free variable without checking its annotation. Closed
-- declarations contain no such variables. Opening a binder can insert them.
private def References (ks : List Cell) : Expr → Prop
  | .const c _ => ∃ k ∈ ks, k.val = c
  | .app f x | .lam f x | .pi f x => References ks f ∧ References ks x
  | .letE t v b => References ks t ∧ References ks v ∧ References ks b
  | .natLit _ | .strLit _ | .proj .. => False
  | _ => True

private theorem beforeInst {ks : List Cell} {e opened : Expr} {xs : List Expr} {k : Nat}
    (h : Inst e xs k opened) : References ks opened → References ks e := by
  induction h <;> simp_all [References]

private theorem checkedRefs {s : Store} {ks : List Cell} {e t : Expr}
    (h : CoreSoundness.Check (source s ks) e t) : References ks e := by
  apply CoreSoundness.Check.rec (motive_1 := fun e _ _ => References ks e)
    (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ => True) (t := h)
  all_goals intros <;> try trivial <;> try contradiction
  case check_const =>
    obtain ⟨i,hi,eq,_,_,_⟩ := ‹(source s ks).constType _ _ _ _›
    exact ⟨i,hi,eq⟩
  all_goals simp only [References]
  all_goals solve | constructor <;> assumption
                  | exact ⟨by assumption, beforeInst (by assumption) (by assumption)⟩
                  | exact ⟨by assumption,by assumption, beforeInst (by assumption) (by assumption)⟩

private theorem resolved {s : Store} {ks : List Cell} (n : Names) (names : n.constant = slotNames.constant)
    (e : Expr) (refs : References ks e) (hf : e.fvb = 0) :
    (term n id e).constsResolve (target s ks) = true := by
  induction e <;> simp_all [References, Expr.fvb, term, ConLeche.Expr.constsResolve]
  case const c us =>
    obtain ⟨i,hi,rfl⟩ := refs
    rw [foundSlot hi]; rfl

theorem resolvesChecked {s : Store} {ks : List Cell} {e t : Expr}
    (h : CoreSoundness.Check (source s ks) e t) (hf : e.fvb = 0)
    (n : Names) (names : n.constant = slotNames.constant) :
    (term n id e).constsResolve (target s ks) = true :=
  resolved n names _ (checkedRefs h) hf

theorem referencesOn {s : Store} {j : Inputs s} {reserved : Digest → Option Digest}
    {buses : StoreBuses} {slots : List Cell} (valid : s.Valid j reserved buses)
    (stored : ∀ i ∈ slots, s.stored .slot i)
    (checks : ∀ pre i ks, slots = pre ++ i :: ks →
      Typing (source s ks) (s.term (s.slot i).ty) (s.term (s.slot i).value) ((s.slot i).kind ≠ 0)) : PrefixSyntax s slots := by
  intro before i prior parts e he
  have typed := checks _ _ _ parts
  have hi : i ∈ slots := by simp [parts]
  have hs := valid.slots i (stored i hi)
  have pick : ∃ t, CoreSoundness.Check (source s prior) (s.term e) t := by
    rcases he with rfl | ⟨value,rfl⟩
    · obtain ⟨t,_,check,_⟩ := typed.formation; exact ⟨t,check⟩
    · have lt := (hs.2.2.2.2.2.2.2.1 value).2.2.1
      have ne : (s.slot i).kind ≠ 0 := by
        intro eq
        rw [eq] at lt
        exact (by decide : ¬ ((0 : Cell) - 0 - 1).val < 2 ^ 28) lt
      obtain ⟨t,check,_⟩ := typed.body ne
      exact ⟨t,check⟩
  obtain ⟨t,chk⟩ := pick
  have closed : s.closedDeclaration e (s.slot i).u := by
    rcases he with rfl | ⟨value,rfl⟩
    · exact hs.2.2.2.2.2.1
    · exact (hs.2.2.2.2.2.2.2.1 value).1
  apply resolved (s := s) (declarationNames slotNames (formals s i)) rfl _ (checkedRefs chk)
  rw [← (valid.expressions e closed.1).2.2.1, closed.2.2.1]; rfl

theorem prefixReferences {s : Store} {j : Inputs s} {reserved buses} {slots : List Cell}
    (valid : s.Valid j reserved buses) (trace : PointTrace s j slots)
    (bridge : CoreMessages s j slots) : PrefixSyntax s slots :=
  referencesOn valid (fun i => (trace.slotsExact i).mpr) (fun _ _ _ => decodePoint valid trace bridge)

end VLean.AdmissionSoundness
