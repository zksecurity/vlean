/- The exported Bool.Reflects is the application of its checked matcher
   to the two proposition branches. -/
import Proof.TermAdmission.NatWitnessReflectsMatch
import Proof.TermAdmission.NatWitnessFalseFamily

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatReflects
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull betaChainRow)
open BoolWitness (choice left right)
open NatAddWitnessCases (fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)

private abbrev P : Expr := .sort .zero
private abbrev one : Level := .succ .zero
def declType : Expr := .pi choice (.pi P P)
private def b : Expr := .fvar 0 choice
private def p : Expr := .fvar 1 P
private def no : Expr := .const 155 []
private def motive : Expr := .lam choice (.lam P P)
private def altF : Expr := .lam P (.app no (.bvar 0))
private def altT : Expr := .lam P (.bvar 0)
private abbrev ret (x y : Expr) := apps motive [x,y]
def declValue : Expr :=
  .lam choice (.lam P (apps (.const 158 [one]) [motive,.bvar 1,.bvar 0,altF,altT]))
def point : Point := ⟨159,NatReflectsMatch.reflectsName,0,declType,.definition declValue⟩

private theorem typeP (G : Context) : Core.Check G.1 G.2 P (.sort one) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem typeDecl {G : Context} (s : NatBoolCases.Slots G) :
    Core.Check G.1 G.2 declType (.sort one) :=
  piCheck (Γ := G) (B := .pi P P) (NatBoolCases.BoolType G s)
    (piCheck (Γ := G) (B := P) (typeP G) (typeP G) (.limax_same _) rfl) (.limax_same _) rfl

private theorem motiveTyped {G : Context} (s : NatBoolCases.Slots G) :
    Core.Check G.1 G.2 motive (.pi choice (.pi P (.sort one))) := by
  have hp := lamCheck (Γ := G) (d := 0) (D := P) (b := P) (typeP G) (typeP G)
    (by decide) ⟨rfl,rfl⟩ True.intro (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := choice) (b := .lam P P) (NatBoolCases.BoolType G s) hp
    (by decide) ⟨rfl,rfl⟩ ⟨trivial,trivial⟩ (by decide)

private theorem sortBeta {G : Context} {x y : Expr} (cx : x.lbr = 0) (cy : y.lbr = 0) :
    Core.DefEq G.1 G.2 (ret x y) P true := by
  have red : Core.Red G.1 G.2 (ret x y) P := betaChainRow (k := 1) (by
    simp [Core.Recursive.betaChain,Core.Recursive.betaStep,Core.Recursive.openOne,
      apps,motive,choice,Expr.lbr,cx,cy]) rfl
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨by simp [apps,motive,choice,Expr.lbr,cx,cy],rfl,.inr rfl⟩)

private theorem minorConv {G : Context} (i : Nat) :
    Core.DefEq G.1 G.2 (.pi P P) (.pi P (ret (.const i []) (.bvar 0))) true := by
  apply piDefEq (d := 0) (by decide) (by simp [apps,motive,choice,Expr.fvb]) (by decide) (by simp [apps,motive,choice,Expr.lbr]) rfl rfl
  exact baseFull (.defeq_symm _ _ true true (sortBeta rfl rfl) ⟨rfl,rfl,.inr rfl⟩)

private theorem minorFalse {G : Context} (nt : G.1.constType 155 0 (.pi P P) 0) :
    Core.Check G.1 G.2 altF (.pi P P) := by
  have inner := appCheck (Γ := G) (B := P) (fixedConst nt rfl rfl rfl)
    (baseFull (.check_fvar 0 P ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (d := 0) (D := P) (b := .app no (.bvar 0)) (typeP G) inner
    (by decide) ⟨rfl,rfl⟩ True.intro (by decide)

private theorem minorTrue (G : Context) : Core.Check G.1 G.2 altT (.pi P P) :=
  lamCheck (Γ := G) (d := 0) (D := P) (b := .bvar 0) (typeP G) (baseFull (.check_fvar 0 P ⟨rfl,rfl⟩))
    (by decide) ⟨rfl,rfl⟩ True.intro (by decide)

private def inferred : Expr := .pi choice (.pi P (ret (.bvar 1) (.bvar 0)))

theorem checked {G : Context} (s : NatBoolCases.Slots G)
    (mt : G.1.constType 158 1 NatReflectsMatch.matchType 0)
    (nt : G.1.constType 155 0 (.pi P P) 0) : Core.Check G.1 G.2 declValue inferred := by
  have hd : Core.Check G.1 G.2 (.const 158 [one]) (NatReflectsMatch.matchTypeAt one) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl mt NatReflectsMatch.levelsOne ⟨rfl,rfl⟩)
  have f := appCheck (Γ := G) (B := .pi choice (.pi P
    (.pi (.pi P (apps (.bvar 3) [left,.bvar 0]))
      (.pi (.pi P (apps (.bvar 4) [right,.bvar 0])) (apps (.bvar 4) [.bvar 3,.bvar 2])))))
    hd (motiveTyped s) rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := G) (B := .pi P
    (.pi (.pi P (ret left (.bvar 0))) (.pi (.pi P (ret right (.bvar 0))) (ret (.bvar 3) (.bvar 2)))))
    f (baseFull (.check_fvar 0 choice ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have h := appCheck (Γ := G) (B := .pi (.pi P (ret left (.bvar 0)))
    (.pi (.pi P (ret right (.bvar 0))) (ret b (.bvar 2))))
    g (baseFull (.check_fvar 1 P ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have hF := appCheckC (Γ := G) (B := .pi (.pi P (ret right (.bvar 0))) (ret b p))
    h (minorFalse nt) (fun _ => minorConv 16) rfl (by decide) ⟨rfl,rfl⟩
  have body : Core.Check G.1 G.2 (apps (.const 158 [one]) [motive,b,p,altF,altT]) (ret b p) :=
    appCheckC (Γ := G) (B := ret b p) hF (minorTrue G) (fun _ => minorConv 17)
      rfl (by decide) ⟨rfl,rfl⟩
  have hp := lamCheck (Γ := G) (d := 1) (D := P)
    (b := apps (.const 158 [one]) [motive,b,.bvar 0,altF,altT]) (typeP G) body
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,apps,b,p,choice,motive]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := choice)
    (b := .lam P (apps (.const 158 [one]) [motive,.bvar 1,.bvar 0,altF,altT])) (NatBoolCases.BoolType G s) hp
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,apps,b,p,choice,motive]) (by decide)

private theorem converts (G : Context) : Converts G inferred declType := by
  apply Or.inr
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact sortBeta rfl rfl

theorem step {G : Context} {prior : List Declaration} (s : NatBoolCases.Slots G)
    (mt : G.1.constType 158 1 NatReflectsMatch.matchType 0)
    (nt : G.1.constType 155 0 (.pi P P) 0) (fresh : Fresh G 159) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ one ⟨_,typeDecl s,.inl rfl⟩ ?_ (fun _ bad => nomatch bad)
  intro body h
  obtain rfl : declValue = body := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checked s mt nt,converts G⟩

private def reference : Reserved.History := fun i =>
  match i with
  | 15 => some ConLeche.boolName
  | 155 => some (.str .anonymous "Not")
  | 158 => some (NatReflectsMatch.reflectsName.str "match_1")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches reference point = true := by decide

end VLean.TermAdmission.NatReflects
