/- WellFounded.Nat.fix uses a measure into Nat, and packages the
   decreasing-step premise through the exact InvImage declaration. -/
import Proof.TermAdmission.NatWitnessInvImage
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatWitnessFixTypes
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L S)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (NatSlots checkN checkS fixedConst)
open NatDec (ltApp)
open EqualityElimination (lamCheck)

private abbrev P : Expr := .sort .zero
def measure (T : Expr) := Expr.pi T N
def result (T : Expr) (w : Level) := Expr.pi T (.sort w)
def order : Expr := .lam N (.lam N (ltApp (.bvar 1) (.bvar 0)))

def inv (w : Level) (T f a b : Expr) : Expr :=
  apps (.const 234 [w,L]) [T,N,order,f,a,b]

def recur (w : Level) (T M f x : Expr) : Expr :=
  .pi T (.pi (inv w T f (.bvar 0) x) (.app M (.bvar 1)))
def worker (w : Level) (T M f : Expr) : Expr :=
  .pi T (.pi (.pi T (.pi (inv w T f (.bvar 0) (.bvar 1)) (.app M (.bvar 1))))
    (.app M (.bvar 1)))

-- Use explicit de Bruijn shifts only for the open template used as the
-- declaration type. The checking lemmas use closed locals instead.
def workerBody (w : Level) : Expr :=
  .pi (.bvar 2) (.pi (.pi (.bvar 3) (.pi (inv w (.bvar 4) (.bvar 2) (.bvar 0) (.bvar 1))
    (.app (.bvar 4) (.bvar 1)))) (.app (.bvar 3) (.bvar 1)))
def fixTypeAt (u v : Level) : Expr :=
  .pi (.sort u) (.pi (result (.bvar 0) v) (.pi (measure (.bvar 1))
    (.pi (workerBody u) (.pi (.bvar 3) (.app (.bvar 3) (.bvar 0))))))
def goTypeAt (u v : Level) : Expr :=
  .pi (.sort u) (.pi (result (.bvar 0) v) (.pi (measure (.bvar 1)) (.pi (workerBody u)
    (.pi N (.pi (.bvar 4) (.pi (ltApp (.app (.bvar 3) (.bvar 0)) (.bvar 1)) (.app (.bvar 5) (.bvar 1))))))))

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  order : NatDec.LtSlots 21 G
  inv : G.1.constType 234 2 (NatWitnessInvImage.typeAt (.param 0) (.param 1)) 0

private theorem typeNLocal (G : Context) (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem orderType {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 order (.pi N (.pi N P)) := by
  have b := s.order
  have t := NatDec.typeLt b (typeNLocal G 0) (typeNLocal G 1) rfl rfl
  have f := lamCheck (Γ := G) (d := 1) (D := N) (b := ltApp (.fvar 0 N) (.bvar 0)) (T := P)
    (checkN s.nat) t (by decide) ⟨rfl,rfl⟩ trivial (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N (ltApp (.bvar 1) (.bvar 0)))
    (T := .pi N P) (checkN s.nat) f (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)

private theorem invLevels (w : Level) :
    LInstS (NatWitnessInvImage.typeAt (.param 0) (.param 1)) [w,L] (NatWitnessInvImage.typeAt w L) := by
  unfold NatWitnessInvImage.typeAt
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_prev [w] _ _ 0 (of_decide_eq_true rfl) (.lget_last [] _ _ rfl)
  | exact .lget_last [_] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

theorem invTypedC {G : Context} (s : Slots G) (w : Level) {T f a b Tf : Expr}
    (tt : Core.Check G.1 G.2 T (.sort w)) (tf : Core.Check G.1 G.2 f Tf)
    (eq : Tf ≠ measure T → Core.DefEq G.1 G.2 Tf (measure T) true)
    (ta : Core.Check G.1 G.2 a T) (tb : Core.Check G.1 G.2 b T)
    (ct : T.lbr = 0) (cf : f.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (inv w T f a b) P := by
  have c : Core.Check G.1 G.2 (.const 234 [w,L]) (NatWitnessInvImage.typeAt w L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.inv (invLevels w) ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (A := .sort w) (B := .pi (.sort L)
    (.pi (.pi (.bvar 0) (.pi (.bvar 1) P)) (.pi (.pi (.bvar 2) (.bvar 2))
      (.pi (.bvar 3) (.pi (.bvar 4) P))))) c tt ct (by decide)
    ⟨ct,by simp [Expr.lbr,plug,ct]⟩
  have f₁' : Core.Check G.1 G.2 (.app (.const 234 [w,L]) T)
      (.pi (.sort L) (.pi (.pi (.bvar 0) (.pi (.bvar 1) P))
          (.pi (.pi T (.bvar 2)) (.pi T (.pi T P))))) := f₁
  have f₂ := appCheck (Γ := G) (A := .sort L) (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) P))
    (.pi (.pi T (.bvar 2)) (.pi T (.pi T P)))) f₁' (checkN s.nat) rfl
    (by simp [Expr.lbr,ct]) ⟨by simp [Expr.lbr,N,ct],by simp [Expr.lbr,plug,N,ct,NatAddGo.plugClosed _ ct]⟩
  have f₂' : Core.Check G.1 G.2 (apps (.const 234 [w,L]) [T,N])
      (.pi (.pi N (.pi N P)) (.pi (measure T) (.pi T (.pi T P)))) := by
    simpa [apps,measure,N,plug,NatAddGo.plugClosed _ ct] using f₂
  have f₃ := appCheck (Γ := G) (A := .pi N (.pi N P)) (B := .pi (measure T) (.pi T (.pi T P))) f₂'
    (orderType s) rfl (by simp [Expr.lbr,measure,ct,N])
    ⟨by simp [apps,Expr.lbr,ct,N,order,ltApp],by simp [Expr.lbr,measure,N,plug,ct,NatAddGo.plugClosed _ ct]⟩
  have f₃' : Core.Check G.1 G.2 (apps (.const 234 [w,L]) [T,N,order])
      (.pi (measure T) (.pi T (.pi T P))) := by simpa [apps,measure,N,plug,NatAddGo.plugClosed _ ct] using f₃
  have f₄ := NatAddWitnessCases.MatchOne.appCheckC (Γ := G) (A := measure T) (A' := Tf)
    (B := .pi T (.pi T P)) f₃' tf eq cf
    (by simp [Expr.lbr,ct])
    ⟨by simp [apps,Expr.lbr,ct,N,order,ltApp,cf],by simp [Expr.lbr,plug,ct,NatAddGo.plugClosed _ ct]⟩
  have f₄' : Core.Check G.1 G.2 (apps (.const 234 [w,L]) [T,N,order,f]) (.pi T (.pi T P)) := by
    simpa [apps,plug,NatAddGo.plugClosed _ ct] using f₄
  have f₅ := appCheck (Γ := G) (A := T) (B := .pi T P) f₄' ta ca
    (by simp [Expr.lbr,ct])
    ⟨by simp [apps,Expr.lbr,ct,N,order,ltApp,cf,ca],by simp [Expr.lbr,plug,ct,NatAddGo.plugClosed _ ct]⟩
  have f₅' : Core.Check G.1 G.2 (apps (.const 234 [w,L]) [T,N,order,f,a]) (.pi T P) := by
    simpa [apps,plug,NatAddGo.plugClosed _ ct] using f₅
  exact appCheck (Γ := G) (A := T) (B := P) f₅' tb cb (by decide)
    ⟨by simp [apps,Expr.lbr,ct,N,order,ltApp,cf,ca,cb],rfl⟩

theorem invTyped {G : Context} (s : Slots G) (w : Level) {T f a b : Expr}
    (tt : Core.Check G.1 G.2 T (.sort w)) (tf : Core.Check G.1 G.2 f (measure T))
    (ta : Core.Check G.1 G.2 a T) (tb : Core.Check G.1 G.2 b T)
    (ct : T.lbr = 0) (cf : f.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (inv w T f a b) P :=
  invTypedC s w tt tf (fun h => (h rfl).elim) ta tb ct cf ca cb

end VLean.TermAdmission.NatWitnessFixTypes
