/- A saturated HMul call retains the exported typeclass operations.
The preceding history supplies the same declaration types, not a
replacement definition of multiplication. -/
import Proof.TermAdmission.NatShiftLeftWitnessHelper

set_option autoImplicit false
namespace VLean.TermAdmission.NatShiftHelper
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitnessCases.MatchOne (appCheckC)

private abbrev T : Expr := .sort L
def homMul (m : Nat) (a : Expr) := Expr.app (.const m [.zero]) a
def heteroMul (h : Nat) (a b c : Expr) := apps (.const h [.zero,.zero,.zero]) [a,b,c]
def outSort (op : Nat) := Expr.app (.const op [.succ L]) T
def operatorType (h op : Nat) : Expr :=
  .pi T (.pi T (.pi (outSort op)
    (.pi (heteroMul h (.bvar 2) (.bvar 1) (.bvar 0)) (.pi (.bvar 3) (.pi (.bvar 3) (.bvar 3))))))
def adapterType (m h : Nat) : Expr :=
  .pi T (.pi (homMul m (.bvar 0)) (heteroMul h (.bvar 1) (.bvar 1) (.bvar 1)))

/-- The universe-instantiated reads in the context before the shift helper. -/
structure TypedClassSlots (G : Context) (p : ClassSlots) (m h op : Nat) : Prop where
  operator : Core.Check G.1 G.2 (.const p.hMul [.zero,.zero,.zero]) (operatorType h op)
  adapter : Core.Check G.1 G.2 (.const p.instHMul [.zero]) (adapterType m h)
  instanceNat : Core.Check G.1 G.2 (.const p.instMulNat []) (homMul m N)
  annotation : Core.DefEq G.1 G.2 T (outSort op) true
  numeral : Core.Check G.1 G.2 (NatWitnessOfNat.numeral 2) N

theorem twiceTyped {G : Context} {p : ClassSlots} {m h op : Nat}
    (nat : NatSlots G) (s : TypedClassSlots G p m h op)
    {a : Expr} (checked : Core.Check G.1 G.2 a N) (closed : a.lbr = 0) :
    Core.Check G.1 G.2 (twice p a) N := by
  let inst := apps (.const p.instHMul [.zero]) [N,.const p.instMulNat []]
  have adapter := appCheck (Γ := G)
    (B := .pi (homMul m (.bvar 0)) (heteroMul h (.bvar 1) (.bvar 1) (.bvar 1)))
    s.adapter (checkN nat) rfl (by change 1 ≤ 1; decide) ⟨rfl,rfl⟩
  have instTy : Core.Check G.1 G.2 inst (heteroMul h N N N) :=
    appCheck (Γ := G) (B := heteroMul h N N N) adapter s.instanceNat
      rfl (by change 0 ≤ 1; decide) ⟨rfl,rfl⟩
  have h₁ := appCheck (Γ := G) (B := .pi T (.pi (outSort op)
    (.pi (heteroMul h (.bvar 2) (.bvar 1) (.bvar 0)) (.pi (.bvar 3) (.pi (.bvar 3) (.bvar 3))))))
    s.operator (checkN nat) rfl (by change 1 ≤ 1; decide) ⟨rfl,rfl⟩
  have h₂ := appCheck (Γ := G) (B := .pi (outSort op)
    (.pi (heteroMul h N (.bvar 1) (.bvar 0)) (.pi N (.pi (.bvar 3) (.bvar 3)))))
    h₁ (checkN nat) rfl (by change 1 ≤ 1; decide) ⟨rfl,rfl⟩
  have h₃ := appCheckC (Γ := G) (B := .pi (heteroMul h N N (.bvar 0)) (.pi N (.pi N (.bvar 3))))
    h₂ (checkN nat) (fun _ => s.annotation) rfl (by change 1 ≤ 1; decide) ⟨rfl,rfl⟩
  have h₄ := appCheck (Γ := G) (B := .pi N (.pi N N)) h₃ instTy
    rfl (by decide) ⟨rfl,rfl⟩
  have h₅ := appCheck (Γ := G) (B := .pi N N) h₄ s.numeral
    rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := N) h₅ checked closed (by decide)
    ⟨by change max 0 a.lbr = 0; simp [closed],rfl⟩

end VLean.TermAdmission.NatShiftHelper
