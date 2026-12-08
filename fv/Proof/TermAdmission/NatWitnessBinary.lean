/- A checked heterogeneous binary operation on Nat, before unfolding
   its library instance. The exported Add and Sub calls use this type. -/
import Proof.TermAdmission.NatShiftLeftWitnessTypes

set_option autoImplicit false
namespace VLean.TermAdmission.NatWitnessBinary
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitnessCases.MatchOne (appCheckC)
open NatShiftHelper (ClassSlots homMul heteroMul outSort operatorType adapterType)

private abbrev T : Expr := .sort L

def call (p : ClassSlots) (a b : Expr) :=
  apps (.const p.hMul [.zero,.zero,.zero])
    [N,N,N,apps (.const p.instHMul [.zero]) [N,.const p.instMulNat []],a,b]

structure Slots (G : Context) (p : ClassSlots) (m h op : Nat) : Prop where
  operator : Core.Check G.1 G.2 (.const p.hMul [.zero,.zero,.zero]) (operatorType h op)
  adapter : Core.Check G.1 G.2 (.const p.instHMul [.zero]) (adapterType m h)
  instanceNat : Core.Check G.1 G.2 (.const p.instMulNat []) (homMul m N)
  annotation : Core.DefEq G.1 G.2 T (outSort op) true

theorem checked {G : Context} {p : ClassSlots} {m h op : Nat}
    (nat : NatSlots G) (s : Slots G p m h op)
    {a b : Expr} (ca : Core.Check G.1 G.2 a N) (cb : Core.Check G.1 G.2 b N) (cla : a.lbr = 0) (clb : b.lbr = 0) :
    Core.Check G.1 G.2 (call p a b) N := by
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
  have h₅ := appCheck (Γ := G) (B := .pi N N) h₄ ca
    cla (by decide) ⟨by simp [Expr.lbr,cla,inst,N,homMul,heteroMul,apps],rfl⟩
  exact appCheck (Γ := G) (B := N) h₅ cb clb (by decide)
    ⟨by simp [Expr.lbr,cla,clb,inst,N,homMul,heteroMul,apps],rfl⟩

end VLean.TermAdmission.NatWitnessBinary
