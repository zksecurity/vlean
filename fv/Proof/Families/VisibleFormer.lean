import Proof.Families.Constructor
import Proof.TermAdmission.ReservedTelescope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

-- Opening may use arbitrary fresh depths. Substituting for those binders
-- leaves the terminal sort of a syntactic former unchanged.
private theorem openedSort {Γ : Context} {ann : Nat → Option Nat} {raw : Bool} {p : Nat}
    {t z : Expr} {xs ds : List Expr} {u w : Level} {k : Nat}
    (opening : Opens ann Γ raw p t xs ds z) (shape : PiTail t k (.sort u))
    (endSort : Reduces Γ z (.sort w)) : k = xs.length ∧ u = w := by
  induction opening generalizing k with
  | nil t _ =>
    rcases endSort with h | red
    · subst t
      cases shape
      exact ⟨rfl,rfl⟩
    · cases shape with
      | pi_tail_nil => exact (Core.Examples.Inversion.noSort (Recursive.fullRestriction red)).elim
      | pi_tail_step => exact (noPiRed red).elim
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst tail ih =>
    have eq : t = .pi A B := by
      rcases head with h | ⟨_,red⟩
      · exact h
      · cases shape with
        | pi_tail_nil => exact (Core.Examples.Inversion.noSort (Recursive.fullRestriction red)).elim
        | pi_tail_step => exact (noPiRed red).elim
    subst t
    cases shape with
    | pi_tail_step _ _ _ _ next =>
      obtain ⟨count,levelEq⟩ := ih (piTailSubst next inst) endSort
      exact ⟨congrArg Nat.succ count,levelEq⟩

private theorem visibleSpine (n : Names) (t : Expr)
    (visible : (ConLeche.formerResSort (term n id t)).isSome) : FormerSpine t := by
  induction t with
  | sort l => exact ⟨0,l,.pi_tail_nil _⟩
  | pi a b _ ih =>
    obtain ⟨k,u,tail⟩ := ih visible
    exact ⟨k+1,u,.pi_tail_step _ _ _ _ tail⟩
  | _ => contradiction

private theorem translatedSpine {t : Expr} {k : Nat} {u : Level} (sp : PiTail t k (.sort u))
    (n : Names) : ∃ ds, (term n id t).stripPis k = some (ds,.sort (level n u)) := by
  generalize eq : Expr.sort u = last at sp
  induction sp with
  | pi_tail_nil => rw [← eq]; exact ⟨[],rfl⟩
  | pi_tail_step a b _ k _ ih =>
    obtain ⟨ds,st⟩ := ih eq
    exact ⟨term n id a :: ds,by simp [term,ConLeche.Expr.stripPis,st]⟩

-- Use the declared former itself whenever its telescope is visible. This
-- preserves the actual domains, including their binder annotations, for
-- the syntactic read-back law of a stored inductive.
theorem visibleFormer {Γ : Context} {ann : Nat → Option Nat} {b : Block}
    {t shifted z : Expr} {xs ds : List Expr} {w : Level}
    (shift : LInst t (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted xs ds z) (endSort : Reduces Γ z (.sort w))
    (n : Names) (visible : (ConLeche.formerResSort (term (declarationNames n (familyFormals b.numUniverses)) id t)).isSome) :
    ∃ qs, (term (declarationNames n (familyFormals b.numUniverses)) id t).stripPis xs.length =
      some (qs,.sort (level (declarationNames n b.recFormals) w)) := by
  obtain ⟨k,u,sp⟩ := visibleSpine _ _ visible
  obtain ⟨v,st⟩ := shiftedFormer sp shift
  obtain ⟨rfl,rfl⟩ := openedSort opening st endSort
  rw [← translatedShift b n id shift]
  exact translatedSpine st _

end VLean.Core.Families
