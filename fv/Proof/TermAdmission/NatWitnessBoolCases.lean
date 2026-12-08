/- The exported Bool.casesOn helper, at slot 157 after the canonical Bool slots. -/
import Proof.TermAdmission.BoolWitnessSlots
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
namespace VLean.TermAdmission.NatBoolCases
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open BoolWitness (choice left right motiveLevel motiveType motive recTy)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (fixedConst)

private abbrev u : Level := motiveLevel
private def leftTy := Expr.app motive left
private def rightTy := Expr.app motive right
private def test := Expr.fvar 1 choice
private def low := Expr.fvar 2 leftTy
private def high := Expr.fvar 3 rightTy

def casesType : Expr := .pi motiveType (.pi choice (.pi (.app (.bvar 1) left)
  (.pi (.app (.bvar 2) right) (.app (.bvar 3) (.bvar 2)))))
def casesValueAt (v : Level) : Expr := .lam (.pi choice (.sort v)) (.lam choice (.lam (.app (.bvar 1) left)
  (.lam (.app (.bvar 2) right) (apps (.const 18 [v]) [.bvar 3,.bvar 1,.bvar 0,.bvar 2]))))
def casesValue : Expr := casesValueAt u
def point : Point := ⟨157,ConLeche.boolName.str "casesOn",1,casesType,.definition casesValue⟩

structure Slots (G : Context) : Prop where
  choiceType : G.1.constType 15 0 (.sort (.succ .zero)) 0
  low : G.1.constType 16 0 choice 0
  high : G.1.constType 17 0 choice 0
  recursor : G.1.constType 18 1 recTy 0

theorem BoolType (G : Context) (s : Slots G) : Core.Check G.1 G.2 choice (.sort (.succ .zero)) :=
  fixedConst s.choiceType rfl rfl rfl

private theorem typeMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motiveType (.sort (.max (.succ .zero) (.succ u))) :=
  piCheck (Γ := G) (B := .sort u) (BoolType G s) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl

private theorem motiveAt {G : Context} {x : Expr} (s : Core.Check G.1 G.2 x choice) (closed : x.lbr = 0) :
    Core.Check G.1 G.2 (.app motive x) (.sort u) :=
  appCheck (Γ := G) (B := .sort u) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) s closed (by decide)
    ⟨by change max 0 x.lbr = 0; simp [closed],rfl⟩

theorem formed {G : Context} (s : Slots G) : ∃ k, HasSort G casesType k := by
  have tyL := motiveAt (fixedConst s.low rfl rfl rfl) rfl
  have tyR := motiveAt (fixedConst s.high rfl rfl rfl) rfl
  have tyM := motiveAt (G := G) (baseFull (.check_fvar 1 choice ⟨rfl,rfl⟩)) rfl
  have last := piCheck (Γ := G) (B := .app motive test) tyR tyM (.limax_same _) rfl
  have l := piCheck (Γ := G) (B := .pi rightTy (.app motive test)) tyL last (.limax_same _) rfl
  have b := piCheck (Γ := G) (B := .pi leftTy (.pi rightTy (.app motive (.bvar 2)))) (BoolType G s)
    l (.limax_one_l _ rfl) rfl
  exact ⟨_,_,piCheck (Γ := G) (B := .pi choice (.pi (.app (.bvar 1) left)
    (.pi (.app (.bvar 2) right) (.app (.bvar 3) (.bvar 2)))))
    (typeMotive s) b (w := .imax (.max (.succ .zero) (.succ u)) u) (by familyImaxFact) rfl,.inl rfl⟩

private theorem recLevels : LInstS recTy [u] recTy :=
  .linsts_pi _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))) (.linsts_skip _ _ rfl rfl)

theorem checked {G : Context} (s : Slots G) : Core.Check G.1 G.2 casesValue casesType := by
  have head : Core.Check G.1 G.2 (.const 18 [u]) recTy :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.recursor recLevels ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi (.app (.bvar 0) left) (.pi (.app (.bvar 1) right)
    (.pi choice (.app (.bvar 3) (.bvar 0))))) head (baseFull (.check_fvar 0 motiveType ⟨rfl,rfl⟩))
    rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi rightTy (.pi choice (.app motive (.bvar 0))))
    f (baseFull (.check_fvar 2 leftTy ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have h := appCheck (Γ := G) (B := .pi choice (.app motive (.bvar 0)))
    g (baseFull (.check_fvar 3 rightTy ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2 (apps (.const 18 [u]) [motive,low,high,test]) (.app motive test) :=
    appCheck (Γ := G) (B := .app motive (.bvar 0)) h
      (baseFull (.check_fvar 1 choice ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have tyL := motiveAt (fixedConst s.low rfl rfl rfl) rfl
  have tyR := motiveAt (fixedConst s.high rfl rfl rfl) rfl
  have hi := lamCheck (Γ := G) (d := 3) (D := rightTy)
    (b := apps (.const 18 [u]) [motive,low,.bvar 0,test]) tyR body (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motive,motiveType,test,choice]) (by decide)
  have lo := lamCheck (Γ := G) (d := 2) (D := leftTy) (b := .lam rightTy
    (apps (.const 18 [u]) [motive,.bvar 1,.bvar 0,test])) tyL hi (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,motive,motiveType,test,choice,leftTy,left,rightTy,right]) (by decide)
  have mid := lamCheck (Γ := G) (d := 1) (D := choice) (b := .lam leftTy (.lam rightTy
    (apps (.const 18 [u]) [motive,.bvar 1,.bvar 0,.bvar 2]))) (BoolType G s) lo
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,motive,motiveType,test,choice,leftTy,left,rightTy,right]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := motiveType)
    (b := .lam choice (.lam (.app (.bvar 1) left) (.lam (.app (.bvar 2) right)
      (apps (.const 18 [u]) [.bvar 3,.bvar 1,.bvar 0,.bvar 2])))) (typeMotive s) mid
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,motive,motiveType,test,choice,leftTy,rightTy,right,left]) (by decide)

theorem step {G : Context} {prior : List Declaration} (s : Slots G) (fresh : Fresh G 157) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  obtain ⟨k,formed⟩ := formed s
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ k formed ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : casesValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s,.inl rfl⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 15 => some ConLeche.boolName
  | 16 => some ConLeche.boolFalseName
  | 17 => some ConLeche.boolTrueName
  | 18 => some (ConLeche.boolName.str "rec")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatBoolCases
