import Proof.Families.RecursiveFunctionAccess

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- Domain agreement and invariance for successive recursive arguments.
Fibre typing is separate because only the final argument needs a
typing fact about the recursive endpoint. -/
def RecursivePiDomains (R : FrameRel V) (allowed : Nat → Prop) (base : Nat)
    (domains : List ((Nat → V) → V)) : Prop :=
  match domains with
  | [] => True
  | D :: domains => ConstOnF R D ∧ InvOnF allowed D ∧
      RecursivePiDomains (R.underBoth base D) (fun i => i = base ∨ allowed i) (base+1) domains

theorem recursivePiIsTy (base : Nat) (domains : List ((Nat → V) → V))
    (target : (Nat → V) → V) (σ : Nat → V)
    (typed : IsTy (target σ)) : IsTy (recursivePi base domains target σ) := by
  cases domains with
  | nil => exact typed
  | cons => exact IsTy_piV

/-- A selected recursive endpoint is typed only on the argument values
reached from a candidate. This supplies every Pi fibre check without
asserting typing at arbitrary frames. -/
theorem recursivePiInputsOfEndpoint (R : FrameRel V) (allowed : Nat → Prop) (base : Nat)
    (domains : List ((Nat → V) → V)) (target : (Nat → V) → V)
    (inputs : RecursivePiDomains R allowed base domains)
    (typed : ∀ σ τ, recursiveUnder base domains R σ τ → IsTy (target σ) ∧ IsTy (target τ)) :
    RecursivePiInputs R allowed base domains target := by
  induction domains generalizing R allowed base with
  | nil => trivial
  | cons D domains ih =>
    obtain ⟨constant,invariant,rest⟩ := inputs
    refine ⟨constant,invariant,?_,ih _ _ _ rest typed⟩
    intro σ τ related
    have same := constant σ τ related
    cases domains with
    | cons => exact ⟨fun _ _ => IsTy_piV,fun _ _ => IsTy_piV⟩
    | nil =>
      constructor
      · intro x member
        exact (typed (setF σ base x) (setF τ base x)
          ⟨x,σ,τ,rfl,rfl,related,member,same ▸ member⟩).1
      · intro x member
        exact (typed (setF σ base x) (setF τ base x)
          ⟨x,σ,τ,rfl,rfl,related,same.symm ▸ member,member⟩).2

end VLean.Core.Families
