/- The exported False.elim definition used by the division matcher. -/
import Proof.TermAdmission.NatWitnessFalseFamily
import Proof.TermAdmission.EqualityElimination

set_option autoImplicit false
namespace VLean.TermAdmission.NatFalseElim
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatFalseFamily (former recType)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (piDefEq)
open EqualityElimination (lamCheck)

private abbrev u : Level := .param 0
private abbrev T : Expr := .sort u
private def a : Expr := .fvar 0 T
private def f : Expr := .fvar 1 former
private def motive : Expr := .lam former a
def declType : Expr := .pi T (.pi former (.bvar 1))
def declValue : Expr := .lam T (.lam former (apps (.const 154 [u]) [.lam former (.bvar 2),.bvar 0]))
def point : Point := ⟨156,ConLeche.falseName.str "elim",1,declType,.definition declValue⟩

private theorem recLevels : LInstS recType [u] recType :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))) (.linsts_skip _ _ rfl rfl)

private theorem sortT (G : Context) : Core.Check G.1 G.2 T (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeA (G : Context) : Core.Check G.1 G.2 a T :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formed {G : Context} (s : G.1.constType 153 0 (.sort .zero) 0) : ∃ k, HasSort G declType k := by
  have t := piCheck (Γ := G) (A := former) (B := a) (fixedConst s rfl rfl rfl) (typeA G)
    (.limax_zero_l _) rfl
  exact ⟨_,_,piCheck (Γ := G) (B := .pi former (.bvar 1)) (sortT G) t
    (w := .imax (.succ u) u) (by familyImaxFact) rfl,.inl rfl⟩

private theorem typeMotive {G : Context} (s : G.1.constType 153 0 (.sort .zero) 0) :
    Core.Check G.1 G.2 motive (.pi former T) :=
  lamCheck (Γ := G) (d := 1) (D := former) (b := a) (fixedConst s rfl rfl rfl) (typeA G)
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,a]) (by decide)

private def inferred : Expr := .pi T (.pi former (.app (.lam former (.bvar 2)) (.bvar 0)))

theorem checked {G : Context} (s : G.1.constType 153 0 (.sort .zero) 0)
    (recRead : G.1.constType 154 1 recType 0) : Core.Check G.1 G.2 declValue inferred := by
  have head : Core.Check G.1 G.2 (.const 154 [u]) recType :=
    baseFull (.check_const _ _ 0 _ _ _ rfl recRead recLevels ⟨rfl,rfl⟩)
  have app := appCheck (Γ := G) (B := .pi former (.app (.bvar 1) (.bvar 0)))
    head (typeMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have result : Core.Check G.1 G.2 (apps (.const 154 [u]) [motive,f]) (.app motive f) :=
    appCheck (Γ := G) (B := .app motive (.bvar 0)) app
      (baseFull (.check_fvar 1 former ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := G) (d := 1) (D := former) (b := apps (.const 154 [u]) [motive,.bvar 0])
    (fixedConst s rfl rfl rfl) result (by decide) ⟨rfl,rfl⟩ (by simp [agrees,motive,a,former,f]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := T)
    (b := .lam former (apps (.const 154 [u]) [.lam former (.bvar 2),.bvar 0])) (sortT G) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motive,a,former,f]) (by decide)

private theorem converts (G : Context) : Converts G inferred declType := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact baseFull (.defeq_red _ _ _ true true false
    (Recursive.betaStepRow rfl ⟨rfl,rfl⟩ : Core.Red G.1 G.2 (.app motive f) a)
    (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,.inr rfl⟩)

theorem step {G : Context} {prior : List Declaration} (s : G.1.constType 153 0 (.sort .zero) 0)
    (recRead : G.1.constType 154 1 recType 0) (fresh : Fresh G 156) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl : declValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s recRead,converts G⟩

private def reference : Reserved.History := fun i =>
  if i = 153 then some ConLeche.falseName
  else if i = 154 then some (ConLeche.falseName.str "rec") else none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatFalseElim
