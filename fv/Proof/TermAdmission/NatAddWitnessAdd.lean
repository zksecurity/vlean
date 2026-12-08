/- The actual protected Nat.add definition in the source arithmetic history.
The checked typing uses the exact Nat.brecOn and Nat.add._f slot types. -/
import Proof.TermAdmission.NatAddWitnessBrecOn
import Proof.TermAdmission.NatAddWitnessCases

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddPoint
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck agrees)
open Core.Families.Example.Natural (N L U)
open NatAddWitnessCases (NatSlots checkN)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open EqualityElimination (lamCheck)

def addType : Expr := .pi N (.pi N N)
def result : Expr := .pi N N
def motive : Expr := .lam N result
def belowAt (k : Expr) := Expr.app (.app (.const 10 [L]) motive) k
def helperType : Expr := .pi N (.pi (belowAt (.bvar 0)) result)
def brecTypeAt : Expr :=
  .pi (.pi N (.sort L)) (.pi N (.pi
    (.pi N (.pi (.app (.app (.const 10 [L]) (.bvar 2)) (.bvar 0)) (.app (.bvar 3) (.bvar 1))))
    (.app (.bvar 2) (.bvar 1))))
def binaryBrecValue (f : Nat) : Expr := .lam N (.lam N
  (.app (.app (.app (.app (.const 14 [L]) motive) (.bvar 0)) (.const f [])) (.bvar 1)))
def addValue : Expr := binaryBrecValue 15
def addPoint : Point := ⟨16,ConLeche.natAddName,0,addType,.definition addValue⟩

private theorem brecLevels : LInstS NatAddBrecOn.brecType [L] brecTypeAt := by
  unfold NatAddBrecOn.brecType NatAddBrecOn.stepType NatAddBrecOn.below
    NatAddBelow.motiveTy brecTypeAt
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))
  | exact .linsts_const _ _ _ _ rfl
      (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl

theorem formed {G : Context} (s : NatSlots G) : HasSort G addType L := by
  have n := checkN s
  exact ⟨_,piCheck (Γ := G) (B := result) n (piCheck (Γ := G) (B := N) n n (.limax_same _) rfl)
    (.limax_same _) rfl,.inl rfl⟩

private theorem motiveConv {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 (.app motive k) result true := by
  have step : Core.Red G.1 G.2 (.app motive k) result :=
    Recursive.beta (s := G.1) (ds := G.2) (a := N) (b := result) cl (by decide)
      ⟨by change max 0 k.lbr = 0; simp [cl],rfl⟩
  exact baseFull (.defeq_red _ _ _ true true false step (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨by simp [Expr.lbr,motive,result,N,cl],rfl,.inr rfl⟩)

private theorem fromMotive {G : Context} {k : Expr} (cl : k.lbr = 0) :
    Core.DefEq G.1 G.2 result (.app motive k) true :=
  baseFull (.defeq_symm _ _ true true (motiveConv cl)
    ⟨rfl,by simp [Expr.lbr,motive,result,N,cl],.inr rfl⟩)

private theorem helperConv {G : Context} :
    Core.DefEq G.1 G.2 helperType
      (.pi N (.pi (belowAt (.bvar 0)) (.app motive (.bvar 1)))) true := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (fromMotive (k := .fvar 0 N) rfl)

private theorem checkMotive {G : Context} (s : NatSlots G) :
    Core.Check G.1 G.2 motive (.pi N (.sort L)) :=
  lamCheck (Γ := G) (d := 0) (D := N) (b := result) (T := .sort L) (checkN s)
    (piCheck (Γ := G) (B := N) (checkN s) (checkN s) (.limax_same _) rfl)
    (by decide) ⟨rfl,rfl⟩ trivial (by decide)

theorem checkedBinaryBrec {G : Context} {f : Nat} (s : NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0)
    (helper : G.1.constType f 0 helperType 0) :
    Core.Check G.1 G.2 (binaryBrecValue f) addType := by
  let a := Expr.fvar 0 N
  let b := Expr.fvar 1 N
  have bc : Core.Check G.1 G.2 (.const 14 [L]) brecTypeAt :=
    baseFull (.check_const _ _ 0 _ _ _ rfl brec brecLevels ⟨rfl,rfl⟩)
  have hc : Core.Check G.1 G.2 (.const f []) helperType :=
    NatAddWitnessCases.fixedConst helper rfl rfl rfl
  have h₁ := appCheck (Γ := G) (B := .pi N (.pi
    (.pi N (.pi (.app (.app (.const 10 [L]) (.bvar 2)) (.bvar 0)) (.app (.bvar 3) (.bvar 1))))
    (.app (.bvar 2) (.bvar 1)))) bc (checkMotive s) rfl (by decide) ⟨rfl,rfl⟩
  have h₂ := appCheck (Γ := G) (x := b)
    (B := .pi (.pi N (.pi (belowAt (.bvar 0)) (.app motive (.bvar 1)))) (.app motive (.bvar 1))) h₁
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have h₃ := appCheckC (Γ := G) (B := .app motive b) h₂ hc (fun _ => helperConv) rfl
    (by decide) ⟨rfl,rfl⟩
  let hd := Expr.app (.app (.app (.const 14 [L]) motive) b) (.const f [])
  have h₄ : Core.Check G.1 G.2 (.app hd a) N :=
    baseFull (.check_app _ _ _ _ _ _ _ h₃ (.inr (Recursive.betaStepRow rfl ⟨rfl,rfl⟩))
      (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (fun ne => (ne rfl).elim)
      (.inst_skip N _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  have h₅ := lamCheck (Γ := G) (d := 1) (D := N)
    (b := .app (.app (.app (.app (.const 14 [L]) motive) (.bvar 0)) (.const f [])) a)
    (checkN s) h₄ (by simp [a,Expr.fvb,N,motive,result]) ⟨rfl,rfl⟩ (by simp [agrees,N]) (by decide)
  exact lamCheck (Γ := G) (d := 0) (D := N) (b := .lam N
    (.app (.app (.app (.app (.const 14 [L]) motive) (.bvar 0)) (.const f [])) (.bvar 1)))
    (checkN s) h₅ (by simp [Expr.fvb,N,motive,result]) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,N]) (by decide)

theorem checkedBody {G : Context} (s : NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0)
    (helper : G.1.constType 15 0 helperType 0) : Core.Check G.1 G.2 addValue addType :=
  checkedBinaryBrec s brec helper

theorem step {G : Context} (s : NatSlots G)
    (brec : G.1.constType 14 1 NatAddBrecOn.brecType 0)
    (helper : G.1.constType 15 0 helperType 0) {prior : List Declaration}
    (exactIdentity : Reserved.pointMatches (canonical prior) addPoint = true)
    (fresh : Fresh G addPoint.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G addPoint (publishPoint G addPoint) := by
  refine .admit fresh (fun _ => exactIdentity) ⟨rfl,rfl,by decide⟩ L (formed s) ?_ ?_
  · intro w e
    have same : addValue = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s brec helper,.inl rfl⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatAddPoint
