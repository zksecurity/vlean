/- The exact exported fuel inequality and its theorem admission. -/
import Proof.TermAdmission.NatDivisionPoint
import Proof.TermAdmission.NatWitnessBinary
import Proof.TermAdmission.WitnessTheoremProxy

set_option autoImplicit false
namespace VLean.TermAdmission.NatDivFuel
open Core Core.Admission Core.Families
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitness.PUnitBlock (piAt)
open NatDivPoint (zeroTerm positive)
open NatDec (ltApp leApp)

def addPin : NatShiftHelper.ClassSlots := ⟨100,101,96⟩
def subPin : NatShiftHelper.ClassSlots := ⟨110,111,106⟩
def add (x y : Expr) : Expr := NatWitnessBinary.call addPin x y
def sub (x y : Expr) : Expr := NatWitnessBinary.call subPin x y
def oneTerm := NatWitnessOfNat.numeral 1
def declType : Expr :=
  .pi N (.pi N (.pi N (.pi (positive (.bvar 1)) (.pi (leApp (.bvar 2) (.bvar 3))
    (.pi (ltApp (.bvar 4) (add (.bvar 2) oneTerm)) (ltApp (sub (.bvar 5) (.bvar 4)) (.bvar 3)))))))

def key : ConLeche.Name := ConLeche.natName.str "div_rec_fuel_lemma"
def proxy := WitnessTheoremProxy.assumption 191 (.str .anonymous "witness_div_rec_fuel") 0 declType
def point := WitnessTheoremProxy.proved 189 key 0 declType 191

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  order : NatDec.LtSlots 21 G
  zero : Core.Check G.1 G.2 zeroTerm N
  one : Core.Check G.1 G.2 oneTerm N
  add : NatWitnessBinary.Slots G addPin 92 97 81
  sub : NatWitnessBinary.Slots G subPin 102 107 81

private def x : Expr := .fvar 0 N
private def y : Expr := .fvar 1 N
private def fuel : Expr := .fvar 2 N

theorem formed {G : Context} (s : Slots G) : HasSort G declType .zero := by
  have tx : Core.Check G.1 G.2 x N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have ty : Core.Check G.1 G.2 y N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have tf : Core.Check G.1 G.2 fuel N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have t₁ := NatDec.typeLt s.order s.zero ty rfl rfl
  have t₂ := NatDec.typeLe s.order.dec.le ty tx rfl rfl
  have t₃ := NatDec.typeLt s.order tx (NatWitnessBinary.checked s.nat s.add tf s.one rfl rfl) rfl rfl
  have target := NatDec.typeLt s.order (NatWitnessBinary.checked s.nat s.sub tx ty rfl rfl) tf rfl rfl
  have f₅ := piAt (Γ := G) (d := 5) t₃ target (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have f₄ := piAt (Γ := G) (d := 4) t₂ f₅ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have f₃ := piAt (Γ := G) (d := 3) t₁ f₄ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have f₂ := piAt (Γ := G) (d := 2) (checkN s.nat) f₃ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  have f₁ := piAt (Γ := G) (d := 1) (checkN s.nat) f₂ (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (checkN s.nat) f₁ (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem proxyStep {G : Context} {auth : Point → Prop} (n : Slots G) (fresh : Fresh G 191)
    (matchAuth : auth proxy) : PointStep auth G proxy (publishPoint G proxy) :=
  WitnessTheoremProxy.assumptionStep fresh ⟨rfl,rfl,by decide⟩ (formed n) matchAuth

theorem step {G : Context} {auth : Point → Prop} (n : Slots G) (fresh : Fresh G 189)
    (ty : G.1.constType 191 0 declType 0) (matchAuth : auth point) :
    PointStep auth G point (publishPoint G point) :=
  WitnessTheoremProxy.theoremStep fresh ⟨rfl,rfl,by decide⟩ (formed n) rfl ty
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl,by decide⟩ matchAuth

private def reference : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 74 => some (.str (.str .anonymous "LE") "le")
  | 75 => some (.str .anonymous "instLENat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 96 => some (.str .anonymous "instAddNat")
  | 100 => some (.str (.str .anonymous "HAdd") "hAdd")
  | 101 => some (.str .anonymous "instHAdd")
  | 106 => some (.str .anonymous "instSubNat")
  | 110 => some (.str (.str .anonymous "HSub") "hSub")
  | 111 => some (.str .anonymous "instHSub")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatDivFuel
