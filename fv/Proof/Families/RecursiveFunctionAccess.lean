import ConLeche.Model.Inductives.NestPosAcc

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- The opened arguments of a function-valued recursive field. -/
noncomputable def recursivePi (base : Nat) (domains : List ((Nat → V) → V))
    (target : (Nat → V) → V) : (Nat → V) → V :=
  match domains with
  | [] => target
  | D :: domains => piF base D (recursivePi (base+1) domains target)

/-- The support bound glues the target's singleton support over the
argument domains. It reads no recursive-field value when those domains
do not read one. -/
noncomputable def recursivePiBound (w base : Nat) (domains : List ((Nat → V) → V)) : (Nat → V) → V :=
  match domains with
  | [] => fun _ => unitSet
  | D :: domains => piBoundF w base D (recursivePiBound w (base+1) domains)

/-- The frame relation after supplying all function arguments. -/
def recursiveUnder (base : Nat) (domains : List ((Nat → V) → V)) (R : FrameRel V) : FrameRel V :=
  match domains with
  | [] => R
  | D :: domains => recursiveUnder (base+1) domains (R.underBoth base D)

/-- Each opened argument is hole-free and the remaining Pi has type
fibres. The invariance predicate grows only by the argument being bound. -/
def RecursivePiInputs (R : FrameRel V) (allowed : Nat → Prop) (base : Nat)
    (domains : List ((Nat → V) → V)) (target : (Nat → V) → V) : Prop :=
  match domains with
  | [] => True
  | D :: domains => ConstOnF R D ∧ InvOnF allowed D ∧
      FibTyOnF R base D (recursivePi (base+1) domains target) ∧
      RecursivePiInputs (R.underBoth base D) (fun i => i = base ∨ allowed i)
        (base+1) domains target

/-- Function-valued recursive fields have a single support bound. This
uses the smallness check inside piBoundF, so it imposes no numerical
universe bound on an argument domain. -/
theorem recursiveFunctionAccessible (w base : Nat) (Q : Nat → Nat → Prop)
    (R : FrameRel V) (allowed : Nat → Prop) (domains : List ((Nat → V) → V))
    (h : Nat) (indices : List ((Nat → V) → V))
    (inputs : RecursivePiInputs R allowed base domains (holeAppF h indices))
    (levels : ∀ i n, Q i n → i < base)
    (target : Q h indices.length)
    (clear : ∀ e ∈ indices, ConstOnF (recursiveUnder base domains R) e)
    (pointFree : w ≠ 0 → PtFreeOnF Q R) :
    AccOnF w Q R (recursivePiBound w base domains) (recursivePi base domains (holeAppF h indices)) ∧
      SizeOnF w R (recursivePiBound w base domains) ∧
      InvOnF allowed (recursivePiBound w base domains) ∧
      (w ≠ 0 → PtOnF R (recursivePi base domains (holeAppF h indices))) := by
  induction domains generalizing R allowed base with
  | nil =>
    refine ⟨AccOnF.holeApp target ?_,?_,InvOnF.const _ _,fun hw => PtOnF.holeApp (pointFree hw) target⟩
    · simpa [recursiveUnder] using clear
    · intro σ σ' relation hw
      exact unitSet_mem_tg w
  | cons D domains ih =>
    obtain ⟨constant,invariant,typed,rest⟩ := inputs
    have levels' : ∀ i n, Q i n → i < base+1 := fun i n q => by have := levels i n q; omega
    have free' : w ≠ 0 → PtFreeOnF Q (R.underBoth base D) := fun hw =>
      (pointFree hw).underBoth (fun i n q => by have := levels i n q; omega) D
    have clear' : ∀ e ∈ indices, ConstOnF (recursiveUnder (base+1) domains (R.underBoth base D)) e := clear
    obtain ⟨access,small,bound,point⟩ := ih (base+1) (R.underBoth base D) (fun i => i = base ∨ allowed i) rest levels' clear' free'
    exact ⟨AccOnF.pi (fun i n q => by have := levels i n q; omega) constant access typed point,
      SizeOnF.pi constant small,InvOnF.pi invariant bound,fun hw => PtOnF.pi constant typed (point hw)⟩

end VLean.Core.Families
