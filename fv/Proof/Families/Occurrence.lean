import Proof.CoreSoundness.Substitution
import Spec.Rules.Families
import ConLeche.Kernel.Inductives.Positivity

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

def memberNames (n : Names) (block : List Expr) : List ConLeche.Name :=
  block.filterMap fun e => match e with | .const i _ => some (n.constant i) | _ => none

private theorem memberHit (n : Names) (inj : Function.Injective n.constant) {i : Nat}
    {block : List Expr} {b : Bool} (h : IndMember i block b) :
    (memberNames n block).contains (n.constant i) = b := by
  induction h with
  | ind_member_nil => rfl
  | ind_member_snoc entry us p b prev ih =>
    by_cases same : i = entry
    · subst entry
      simp [memberNames,List.filterMap_append]
    · have diff : ¬ n.constant entry = n.constant i := fun eq => same (inj eq).symm
      simpa [memberNames,List.filterMap_append,same,diff,Ne.symm diff,List.contains_append] using ih

-- This empty-hole test covers the member-constant part of the positivity walk.
-- The separate raw recursion flag traverses annotations and projection names.
theorem occurrenceAtRoot (n : Names) (inj : Function.Injective n.constant) (index : Nat → Nat)
    {e : Expr} {block : List Expr} {b : Bool} (h : Occurs e block b) :
    (term n index e).nestOcc (memberNames n block) 0 0 = b := by
  induction h with
  | occurs_leaf e block leaf => cases e <;> simp_all [occurrenceLeaf,term,ConLeche.Expr.nestOcc]
  | occurs_const _ _ _ _ member => exact memberHit n inj member
  | occurs_let => simp_all [term,ConLeche.Expr.nestOcc,Bool.or_comm,Bool.or_left_comm]
  | _ => simp_all [term,ConLeche.Expr.nestOcc]

end VLean.AdmissionSoundness
