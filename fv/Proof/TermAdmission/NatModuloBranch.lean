/- The exported nondependent ite used by Nat.mod. It delegates to the
   already-admitted dependent conditional and ignores both proofs. -/
import Proof.TermAdmission.DiteWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatModuloBranch
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitnessCases (fixedConst)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev S : Expr := .sort u
private abbrev P : Expr := .sort .zero
private def dec (p : Expr) := Expr.app (.const 162 []) p
private def no (p : Expr) := Expr.app (.const 155 []) p
private def A : Expr := .fvar 0 S
private def p : Expr := .fvar 1 P
private def d : Expr := .fvar 2 (dec p)
private def x : Expr := .fvar 3 A
private def y : Expr := .fvar 4 A

def iteType : Expr := .pi S (.pi P (.pi (dec (.bvar 0)) (.pi (.bvar 2) (.pi (.bvar 3) (.bvar 4)))))
def iteValue : Expr :=
  .lam S (.lam P (.lam (dec (.bvar 0)) (.lam (.bvar 2) (.lam (.bvar 3)
    (apps (.const 166 [u]) [.bvar 4,.bvar 3,.bvar 2,.lam (.bvar 3) (.bvar 2),.lam (no (.bvar 3)) (.bvar 1)])))))
def itePoint : Point := ⟨132,.str .anonymous "ite",1,iteType,.definition iteValue⟩

structure Slots (G : Context) : Prop where
  dec : G.1.constType 162 0 DecidableClass.formerType 0
  not : G.1.constType 155 0 (.pi P P) 0
  dite : G.1.constType 166 1 (DiteWitness.diteType 155) 0

private theorem typeA (G : Context) : Core.Check G.1 G.2 A S := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typeP (G : Context) : Core.Check G.1 G.2 p P := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typePr (G : Context) : Core.Check G.1 G.2 P (.sort (.succ .zero)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeDec {G : Context} (s : Slots G) : Core.Check G.1 G.2 (dec p) (.sort (.succ .zero)) :=
  appCheck (Γ := G) (B := .sort (.succ .zero)) (fixedConst s.dec rfl rfl rfl)
    (typeP G) rfl (by decide) ⟨rfl,rfl⟩

theorem formed {G : Context} (s : Slots G) : ∃ w, HasSort G iteType w := by
  have v₄ := piAt (Γ := G) (d := 4) (typeA G) (typeA G) (.limax_same _) (by decide) (by decide) rfl rfl
  have v₃ := piAt (Γ := G) (d := 3) (typeA G) v₄ (.limax_same _) (by decide) (by decide) rfl rfl
  have v₂ := piAt (Γ := G) (d := 2) (typeDec s) v₃ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have v₁ := piAt (Γ := G) (d := 1) (typePr G) v₂ (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) v₁
    (k := .imax (.succ u) u) (by familyImaxFact) (by decide) (by decide) rfl rfl,.inl rfl⟩

private theorem diteLevels : LInstS (DiteWitness.diteType 155) [u] (DiteWitness.diteType 155) := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param

private theorem yes {G : Context} : Core.Check G.1 G.2 (.lam p x) (.pi p A) :=
  lamCheck (Γ := G) (d := 5) (D := p) (b := x) (typeP G)
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,A]) (by decide)

private theorem negative {G : Context} (s : Slots G) : Core.Check G.1 G.2 (.lam (no p) y) (.pi (no p) A) :=
  lamCheck (Γ := G) (d := 5) (D := no p) (b := y)
    (appCheck (Γ := G) (B := P) (fixedConst s.not rfl rfl rfl) (typeP G) rfl (by decide) ⟨rfl,rfl⟩)
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (by decide) ⟨rfl,rfl⟩ (by simp [agrees,A]) (by decide)

private def call := apps (.const 166 [u]) [A,p,d,.lam p x,.lam (no p) y]

private theorem lamBind {G : Context} {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 iteValue iteType := by
  have hd : Core.Check G.1 G.2 (.const 166 [u]) (DiteWitness.diteType 155) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.dite diteLevels ⟨rfl,rfl⟩)
  have f₁ := appCheck (Γ := G) (B := .pi P (.pi (dec (.bvar 0)) (.pi (.pi (.bvar 1) (.bvar 3))
    (.pi (.pi (no (.bvar 2)) (.bvar 4)) (.bvar 4))))) hd (typeA G) rfl (by decide) ⟨rfl,rfl⟩
  have f₂ := appCheck (Γ := G) (B := .pi (dec (.bvar 0)) (.pi (.pi (.bvar 1) A)
    (.pi (.pi (no (.bvar 2)) A) A))) f₁ (typeP G) rfl (by decide) ⟨rfl,rfl⟩
  have f₃ := appCheck (Γ := G) (B := .pi (.pi p A) (.pi (.pi (no p) A) A)) f₂
    (baseFull (.check_fvar 2 (dec p) ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have f₄ := appCheck (Γ := G) (B := .pi (.pi (no p) A) A) f₃ yes rfl (by decide) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2 call A :=
    appCheck (Γ := G) (B := A) f₄ (negative s) rfl (by decide) ⟨rfl,rfl⟩
  have h₄ := lamBind (d := 4) (typeA G) body rfl (by decide) ⟨rfl,rfl⟩ (by simp [agrees,A]) (by decide)
  have h₃ := lamBind (d := 3) (typeA G) h₄ rfl (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,A]) (by decide)
  have h₂ := lamBind (d := 2) (typeDec s) h₃ rfl (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,A,dec,p]) (by decide)
  have h₁ := lamBind (d := 1) (typePr G) h₂ rfl (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,A,dec,p]) (by decide)
  exact lamBind (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) h₁ rfl (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,A,dec,p]) (by decide)

theorem iteStep {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 132)
    (matched : auth itePoint) : PointStep auth G itePoint (publishPoint G itePoint) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : iteValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,iteType,checked s,.inl rfl⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 155 => some (.str .anonymous "Not")
  | 162 => some (.str .anonymous "Decidable")
  | 166 => some (.str .anonymous "dite")
  | _ => none

set_option maxRecDepth 100000 in
theorem iteAuthenticated : Reserved.pointMatches reference itePoint = true := by decide

end VLean.TermAdmission.NatModuloBranch
