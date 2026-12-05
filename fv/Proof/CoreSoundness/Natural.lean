import ConLeche.Model.Rules.RedSoundLit
import ConLeche.Model.Rules.DefEqSound

import Proof.CoreSoundness.Arithmetic.Results
import Spec.Rules.NatLiteral
import ConLeche.Model.Env.BasisPinned

set_option autoImplicit false
namespace VLean.CoreSoundness.Natural
open ConLeche ConLeche.Model ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
variable {V : Type _} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

theorem commonEq {a b w : ConLeche.Expr} {d : Nat} (h₁ : RedSem M φ d a w)
    (h₂ : RedSem M φ d b w) : DefEqSem M φ d a b :=
  DefEq.redL_sound h₁ (DefEq.symm_sound (DefEq.redL_sound h₂ DefEq.refl_sound))

theorem commonNat {env : Env} (m : EnvModel V env) {d n : Nat} {a : ConLeche.Expr}
    (supported : natLitSupported env = true)
    (equal : DefEqSem m.M φ d a (.lit (.natVal n))) (fa : Frame d a) (σ : Nat → V)
    (ok : FvarsOk m.M φ σ a) (wd : WellDenoted m.M φ σ ρ₀ a)
    (mem : eval m.M φ σ ρ₀ a ∈ˢ m.M natName []) :
    eval m.M φ σ ρ₀ a = natLitVal m.M n := by
  obtain ⟨hz,hs,hN⟩ := m.laws.nat_heads supported
  obtain ⟨litWd,litMem⟩ := natLit_facts hz hs hN n
  apply hN.eq_of_ne_pt mem litMem
  intro hn hl
  have fr := frame_atom (d := d) (e := .lit (.natVal n)) (by simp [ConLeche.Expr.fvarLeaves])
    (by simp [ConLeche.Expr.WScoped]) (by simp [ConLeche.Expr.looseBVarsBounded])
  exact equal fa fr.1 σ ok (FvarsOk.of_nil (by simp [ConLeche.Expr.fvarLeaves])) wd litWd hn hl

theorem optional {d : Nat} {a b : ConLeche.Expr} (present : Bool)
    (step : present = true → RedSem M φ d a b) (same : present = false → a = b) :
    RedSem M φ d a b := by
  cases present with
  | true => exact step rfl
  | false => rw [same rfl]; exact Red.refl_sound

theorem succPacked {env : Env} (m : EnvModel V env) {d n : Nat} {a w : ConLeche.Expr}
    (supported : natLitSupported env = true) (arg : RedSem m.M φ d a w)
    (lit : RedSem m.M φ d (.lit (.natVal n)) w) :
    RedSem m.M φ d (.app (.const natSuccName []) a) (.lit (.natVal (n+1))) := by
  intro frame
  obtain ⟨hz,hs,hN⟩ := m.laws.nat_heads supported
  obtain ⟨fr,ls⟩ := frame_atom (d := d) (e := .lit (.natVal (n+1)))
    (by simp [ConLeche.Expr.fvarLeaves]) (by simp [ConLeche.Expr.WScoped]) (by simp [ConLeche.Expr.looseBVarsBounded])
  refine ⟨fr,ls _,fun σ ok wd nonpoint => ?_⟩
  rw [WD_app] at wd
  obtain ⟨_,ha,ap⟩ := wd
  simp only [eval_app,eval_const,List.map_nil] at ap nonpoint ⊢
  have eq := commonNat m supported (commonEq arg lit) (Frame.app frame).2 σ
    (ok.of_subset LeavesSub.app_arg) ha (arg_mem_of_head ap nonpoint hs)
  rw [eq] at ap ⊢
  exact ⟨⟨(natLit_facts hz hs hN n).1, ap⟩,rfl⟩

open VLean.Core.Arithmetic VLean.Core.Primitive

theorem sumOne {x pred one : VLean.Core.Primitive.Literal} (len : one.digits.length = 1)
    (unit : digit one.digits 0 = 1) (nz : 0 < max pred.digits.length x.digits.length)
    (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false) :
    decode x.digits = decode pred.digits + 1 := by
  have h := addition _ _ _ _ _ sum
  rw [fullTake _ (max pred.digits.length x.digits.length) (by omega),
    fullTake _ _ (by omega), fullTake _ _ (by omega), oneDigit one.digits (by omega), unit] at h
  simpa using h.symm

end VLean.CoreSoundness.Natural
