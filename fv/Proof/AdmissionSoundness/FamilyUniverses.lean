import Proof.AdmissionSoundness.FamilyAssembly
import Proof.AdmissionSoundness.Records
import ConLeche.Verify.InstLevels

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private theorem paramsFrom {us : List Level} {d : Nat} (h : LevelParams us d) :
    us = (List.range us.length).map (fun i => Level.param (d+i)) := by
  induction h with
  | lparams_nil => rfl
  | lparams_snoc p u d entry prev ih =>
    simp only [List.length_append,List.length_singleton] at entry ⊢
    rw [List.range_succ,List.map_append,← ih]
    simp [entry,Nat.add_assoc]

private theorem selectedLevels (ps : List ConLeche.Name) (n : Names) (extra : Bool) :
    let lps := if extra then ConLeche.Name.str .anonymous "motive" :: ps else ps
    ((List.range ps.length).map (fun i => Level.param (extra.toNat+i))).map (level (declarationNames n lps)) =
      ps.map ConLeche.Level.param := by
  dsimp only
  apply List.ext_getElem
  · simp
  · intro i hi _
    have lt : i < ps.length := by simpa using hi
    cases extra <;> simp [level,declarationNames,List.getElem?_eq_getElem lt,Nat.add_comm]

-- The recursor has one extra formal exactly in the large-elimination case.
-- The shifted instance uses precisely the former's original formal names.
theorem familyUniverseLayout {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ps : List Publication} {f : FamilyContext} (member : Admission s j ps)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps) (n : Names) :
    (familyRecFormals s f).length = (s.slot f.recursor).u.val ∧
    (familyRecFormals s f).Nodup ∧
    (s.universes f.shifted).map (level (declarationNames n (familyRecFormals s f))) =
      (formals s f.ind).map ConLeche.Level.param := by
  cases member <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    dsimp only [familyRecFormals]
    have lc := (v.levelArrays shifted (by apply ‹s.allStored .levelArray _›; simp)).2.1
    rw [‹(s.levelArray shifted).len = (s.slot c).u›] at lc
    have vals := paramsFrom ‹j.read (.levelParams shifted large)›.2
    rw [← lc,← formalLength s c] at vals
    have hu := (v.slots c (by apply ‹s.allStored .slot _›; simp)).2.2.1
    have ar : (s.slot r).u.val = (s.slot c).u.val + large.val := by
      rw [‹(s.slot r).u = _›]
      apply Nat.mod_eq_of_lt
      have hl := ‹Ranged large›
      change (s.slot c).u.val + large.val < 2013265921
      change (s.slot c).u.val < 2^28 at hu
      unfold Ranged at hl
      omega
    rcases ‹IsBit large› with zero | one
    · simp [zero] at vals ar ⊢
      refine ⟨(formalLength s c).trans ar.symm,formalDistinct s c,?_⟩
      rw [vals]
      simpa using selectedLevels (formals s c) n false
    · simp only [one,↓reduceIte, List.length_cons,List.nodup_cons] at ⊢
      refine ⟨?_,⟨?_,formalDistinct s c⟩,?_⟩
      · rw [formalLength,ar,one]; rfl
      · simp [formals]
      · rw [vals,one]
        exact selectedLevels (formals s c) n true

-- Thus universe substitution on either the former or a constructor at this
-- occurrence gives back its published template, even if it is polymorphic.
theorem atFamilyFormals {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ps : List Publication} {f : FamilyContext} (member : Admission s j ps)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps) (n : Names) (r : Nat → Nat)
    {e t : Expr} (sub : LInst e (s.universes f.shifted) t) :
    term (declarationNames n (familyRecFormals s f)) r t =
      term (declarationNames n (formals s f.ind)) id e := by
  have ly := (familyUniverseLayout v member out n).2.2
  have len := congrArg List.length ly
  have eq := plainView (declarationNames n (familyRecFormals s f)) r (formals s f.ind) _
    (formalDistinct s f.ind) (by simpa using len) sub
  rw [ly,ConLeche.Expr.instantiateLevelParams_self] at eq
  exact eq

end VLean.AdmissionSoundness
