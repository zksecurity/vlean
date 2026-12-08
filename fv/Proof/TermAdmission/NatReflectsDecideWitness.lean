/- The exact proposition of Decidable.reflects_decide. A user declaration
   supplies the proof for this admission witness, not a Lean axiom. -/
import Proof.TermAdmission.DiteWitness
import Proof.TermAdmission.WitnessTheoremProxy

set_option autoImplicit false
namespace VLean.TermAdmission.NatReflectsDecide
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitnessCases (fixedConst)
open NatAddWitness.PUnitBlock (piAt)

def key : ConLeche.Name := DecidableClass.key.str "reflects_decide"
def proposition := DiteWitness.reflectsType
def proxy := WitnessTheoremProxy.assumption 181 (.str .anonymous "witness_reflects_decide") 0 proposition
def point := WitnessTheoremProxy.proved 182 key 0 proposition 181

private abbrev P : Expr := .sort .zero
private abbrev one : Level := .succ .zero
private abbrev B : Expr := .const 15 []
private def q := Expr.fvar 0 P
private def dT := Expr.app (.const 162 []) q
private def d := Expr.fvar 1 dT

structure Needs (G : Context) : Prop where
  dec : G.1.constType 162 0 DecidableClass.formerType 0
  decides : G.1.constType 165 0 DecidableClass.projType 0
  reflects : G.1.constType 159 0 (.pi B (.pi P P)) 0

theorem formed {G : Context} (s : Needs G) : HasSort G proposition .zero := by
  have pq : Core.Check G.1 G.2 q P := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have pd : Core.Check G.1 G.2 d dT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have td : Core.Check G.1 G.2 dT (.sort one) :=
    appCheck (Γ := G) (B := .sort one) (fixedConst s.dec rfl rfl rfl) pq rfl (by decide) ⟨rfl,rfl⟩
  have pr := appCheck (Γ := G) (B := .pi (.app (.const 162 []) (.bvar 0)) B)
    (fixedConst s.decides rfl rfl rfl) pq rfl (by decide) ⟨rfl,rfl⟩
  have atD := appCheck (Γ := G) (B := B) pr pd rfl (by decide) ⟨rfl,rfl⟩
  have rf := appCheck (Γ := G) (B := .pi P P) (fixedConst s.reflects rfl rfl rfl) atD
    rfl (by decide) ⟨rfl,rfl⟩
  have result := appCheck (Γ := G) (B := P) rf pq rfl (by decide) ⟨rfl,rfl⟩
  have inner := piAt (Γ := G) (d := 1) td result (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) inner
    (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem proxyStep {G : Context} {auth : Point → Prop} (n : Needs G) (fresh : Fresh G 181)
    (matchAuth : auth proxy) : PointStep auth G proxy (publishPoint G proxy) :=
  WitnessTheoremProxy.assumptionStep fresh ⟨rfl,rfl,by decide⟩ (formed n) matchAuth

theorem step {G : Context} {auth : Point → Prop} (n : Needs G) (fresh : Fresh G 182)
    (ty : G.1.constType 181 0 proposition 0) (matchAuth : auth point) :
    PointStep auth G point (publishPoint G point) :=
  WitnessTheoremProxy.theoremStep fresh ⟨rfl,rfl,by decide⟩ (formed n) rfl ty
    (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl,by decide⟩ matchAuth

end VLean.TermAdmission.NatReflectsDecide
