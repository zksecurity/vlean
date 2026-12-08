/- The protected Nat.beq definition: the structural fold of Nat.beq._f on the first argument. -/
import Proof.TermAdmission.NatBleWitnessHelper
import Proof.TermAdmission.NatAddWitnessAdd

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatBeqPoint
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck agrees)
open Core.Families.Example.Natural (N L U)
open NatAddWitnessCases (NatSlots checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)
open NatBleHelper (B result motive belowAt helperType)

def beqType : Expr := .pi N (.pi N B)
def beqValue : Expr := .lam N (.lam N
  (.app (.app (.app (.app (.const 14 [L]) motive) (.bvar 1)) (.const 25 [])) (.bvar 0)))
def beqPoint : Point := ⟨26,ConLeche.natBeqName,0,beqType,.definition beqValue⟩

structure Slots (G : Context) : Prop where
  nat : NatSlots G
  boolTy : G.1.constType 15 0 (.sort L) 0
  brec : G.1.constType 14 1 NatAddBrecOn.brecType 0
  helper : G.1.constType 25 0 helperType 0

private theorem brecLevels : LInstS NatAddBrecOn.brecType [L] NatAddPoint.brecTypeAt := by
  unfold NatAddBrecOn.brecType NatAddBrecOn.stepType NatAddBrecOn.below
    NatAddBelow.motiveTy NatAddPoint.brecTypeAt
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))
  | exact .linsts_const _ _ _ _ rfl
      (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl

theorem formed {G : Context} (s : Slots G) : HasSort G beqType L := by
  have n := checkN s.nat
  have b : Core.Check G.1 G.2 B (.sort L) := fixedConst s.boolTy rfl rfl rfl
  exact ⟨_,piCheck (Γ := G) (B := .pi N B) n (piCheck (Γ := G) (B := B) n b (.limax_same _) rfl)
    (.limax_same _) rfl,.inl rfl⟩

private theorem motiveConv {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 (.app motive k) result true := by
  have step : Core.Red G.1 G.2 (.app motive k) result :=
    Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := result) cl (by decide)
      ⟨by change max 0 k.lbr = 0; simp [cl],rfl⟩
  exact baseFull (.defeq_red _ _ _ true true false step (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨by simp [Expr.lbr,motive,result,N,B,cl],rfl,.inr rfl⟩)

private theorem fromMotive {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 result (.app motive k) true :=
  baseFull (.defeq_symm _ _ true true (motiveConv cl)
    ⟨rfl,by simp [Expr.lbr,motive,result,N,B,cl],.inr rfl⟩)

private theorem helperConv {G : Context} :
    Core.DefEq G.1 G.2 helperType
      (.pi N (.pi (belowAt (.bvar 0)) (.app motive (.bvar 1)))) true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (fromMotive (k := .fvar 0 N) rfl)

private theorem checkMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := result) (T := .sort L) (checkN s.nat)
    (piCheck (Γ := G) (B := B) (checkN s.nat) (fixedConst s.boolTy rfl rfl rfl) (.limax_same _) rfl)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkedBody {G : Context} (s : Slots G) : Core.Check G.1 G.2 beqValue beqType := by
  let a := Expr.fvar 0 N
  let b := Expr.fvar 1 N
  have bc : Core.Check G.1 G.2 (.const 14 [L]) NatAddPoint.brecTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.brec brecLevels ⟨rfl,rfl⟩)
  have hc : Core.Check G.1 G.2 (.const 25 []) helperType := fixedConst s.helper rfl rfl rfl
  have h₁ := appCheck (Γ := G) (B := .pi N (.pi
    (.pi N (.pi (.app (.app (.const 10 [L]) (.bvar 2)) (.bvar 0)) (.app (.bvar 3) (.bvar 1))))
    (.app (.bvar 2) (.bvar 1)))) bc (checkMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have h₂ := appCheck (Γ := G) (x := a)
    (B := .pi (.pi N (.pi (belowAt (.bvar 0)) (.app motive (.bvar 1)))) (.app motive (.bvar 1))) h₁
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have h₃ := appCheckC (Γ := G) (B := .app motive a) h₂ hc (fun _ => helperConv) rfl
    (by decide) ⟨rfl,rfl⟩
  let hd := Expr.app (.app (.app (.const 14 [L]) motive) a) (.const 25 [])
  have h₄ : Core.Check G.1 G.2 (.app hd b) B :=
    baseFull (.check_app _ _ _ _ _ _ _ h₃ (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩))
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (fun ne => (ne rfl).elim)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have h₅ := lamCheck (Γ := G) (d := 1) (D := N)
    (b := .app (.app (.app (.app (.const 14 [L]) motive) a) (.const 25 [])) (.bvar 0)) (T := B)
    (checkN s.nat) h₄ (by decide) ⟨rfl,rfl⟩ (by simp [agrees,N,B]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N
    (.app (.app (.app (.app (.const 14 [L]) motive) (.bvar 1)) (.const 25 [])) (.bvar 0)))
    (checkN s.nat) h₅ (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,N,B,motive,result]) (by decide)

theorem step {G : Context} (s : Slots G) {prior : List Declaration}
    (exactIdentity : Reserved.pointMatches (canonical prior) beqPoint = true)
    (fresh : Fresh G beqPoint.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G beqPoint (publishPoint G beqPoint) := by
  refine .admit fresh (fun _ => exactIdentity) ⟨rfl,rfl,by decide⟩ L (formed s) ?_ ?_
  · intro w e
    have same : beqValue = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s,.inl rfl⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatBeqPoint
