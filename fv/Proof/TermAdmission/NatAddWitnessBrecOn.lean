/- Exact Nat.brecOn in the source arithmetic history. Its body reads the
first projection of Nat.brecOn.go. The projection certificate uses the
actual PProd block admitted before the definition. -/
import Proof.TermAdmission.NatAddWitnessPrefix
import Proof.TermAdmission.NatAddWitnessBelow

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddBrecOn
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example
open Core.Families.Example.Natural (N L U)
open NatAddBelow (motiveTy carrier resultLevel declType)
open NatAddWitness.PUnitBlock (piAt)
open CoreSoundness.IotaWitness (spine)

def below (p k : Expr) := Expr.app (.app (.const 10 [U]) p) k
def prod (a b : Expr) := Expr.app (.app (.const 7 [U,resultLevel]) a) b
def stepType (pUnderBinder pUnderTwoBinders : Expr) :=
  Expr.pi N (.pi (below pUnderBinder (.bvar 0)) (.app pUnderTwoBinders (.bvar 1)))
def goType : Expr := .pi motiveTy (.pi N (.pi (stepType (.bvar 2) (.bvar 3))
  (prod (.app (.bvar 2) (.bvar 1)) (below (.bvar 2) (.bvar 1)))))
def brecType : Expr := .pi motiveTy (.pi N (.pi (stepType (.bvar 2) (.bvar 3))
  (.app (.bvar 2) (.bvar 1))))
def brecVal : Expr := .lam motiveTy (.lam N (.lam (stepType (.bvar 2) (.bvar 3))
  (.proj 7 0 (.app (.app (.app (.const 13 [U]) (.bvar 2)) (.bvar 1)) (.bvar 0)))))
def point : Point := ⟨14,ConLeche.natName.str "brecOn",1,brecType,.definition brecVal⟩

abbrev p := Expr.fvar 0 motiveTy
abbrev k := Expr.fvar 1 N
abbrev F := stepType p p
abbrev f := Expr.fvar 2 F
abbrev setA := Expr.app p k
abbrev setB := below p k
abbrev target := prod setA setB
abbrev major := Expr.app (.app (.app (.const 13 [U]) p) k) f

structure Slots (G : Context) : Prop where
  basis : NatAddBelow.Slots G
  belowTy : G.1.constType 10 1 declType 0
  goTy : G.1.constType 13 1 goType 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0

private theorem typeNat {G : Context} (s : Slots G) : Core.Check G.1 G.2 N (.sort L) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl s.basis.nat (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

private theorem sortAt {G : Context} (u : Level) : Core.Check G.1 G.2 (.sort u) (.sort (.succ u)) :=
  baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem typeMotive {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 motiveTy (.sort (.max L (.succ U))) :=
  piCheck (Γ := G) (A := N) (B := .sort U) (typeNat s) (sortAt U) (by familyImaxFact) rfl

private theorem appMotive {G : Context} {x : Expr} (hx : Core.Check G.1 G.2 x N) (cl : x.lbr = 0) :
    Core.Check G.1 G.2 (.app p x) (.sort U) :=
  appCheck (Γ := G) (B := .sort U) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

local syntax "idLevel" : tactic
local macro_rules | `(tactic| idLevel) => `(tactic|
  first | exact .linstls_skip _ _ rfl
        | exact .linstls_param _ _ _ (.lget_last [] _ _ rfl)
        | exact .linstls_max _ _ _ _ _ _ (by decide) (by idLevel) (by idLevel) (by familyMaxFact))
local syntax "idLevels" : tactic
local macro_rules | `(tactic| idLevels) => `(tactic|
  first | exact .linsts_skip _ _ rfl rfl
        | apply LInstS.linsts_sort <;> first | rfl | idLevel
        | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (by idLevel))
        | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [_] [_] _ _ _
            (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (by idLevel)) (by idLevel))
        | apply LInstS.linsts_pi <;> first | rfl | idLevels
        | apply LInstS.linsts_app <;> first | rfl | idLevels)

private theorem typeBelow {G : Context} (s : Slots G) {x : Expr}
    (hx : Core.Check G.1 G.2 x N) (cl : x.lbr = 0) : Core.Check G.1 G.2 (below p x) carrier := by
  have hh : Core.Check G.1 G.2 (.const 10 [U]) declType := baseFull (.check_const _ _ 0 _ _ _ rfl s.belowTy
    (by unfold declType motiveTy carrier resultLevel U L; idLevels) ⟨rfl,rfl⟩)
  have h := appCheck (Γ := G) (x := p) (B := .pi N carrier) hh (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (B := carrier) h hx cl (by decide)
    ⟨by simp [Expr.lbr,cl],rfl⟩

local macro "stepIMax" : tactic => `(tactic|
  apply LIMaxS.limax_plain <;> first | rfl | (intro h; cases h) | familyDistinctFact)

private theorem stepFormed {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 F (.sort (.imax resultLevel U)) := by
  let j := Expr.fvar 1 N
  have arg : Core.Check G.1 G.2 j N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have A := typeBelow s arg rfl
  have B := appMotive arg rfl
  have inner := piAt (Γ := G) (d := 2) A B (k := .imax resultLevel U)
    (by stepIMax) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 1) (typeNat s) inner (k := .imax resultLevel U)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl

theorem formed {G : Context} (s : Slots G) : ∃ u, HasSort G brecType u := by
  have A := stepFormed s
  have B := appMotive (G := G) (x := k) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
  have inn := piAt (Γ := G) (d := 2) A B (k := .imax (.imax resultLevel U) U)
    (by stepIMax) (by decide) (by decide) rfl rfl
  have mid := piAt (Γ := G) (d := 1) (typeNat s) inn
    (k := .imax (.imax resultLevel U) U)
    (.limax_one_l _ rfl) (by decide) (by decide) rfl rfl
  have out := piAt (Γ := G) (d := 0) (typeMotive s) mid
    (k := .imax (.max L (.succ U)) (.imax (.imax resultLevel U) U))
    (by stepIMax) (by decide) (by decide) rfl rfl
  exact ⟨_,_,out,.inl rfl⟩

private theorem checkMajor {G : Context} (s : Slots G) : Core.Check G.1 G.2 major target := by
  have hh : Core.Check G.1 G.2 (.const 13 [U]) goType := baseFull (.check_const _ _ 0 _ _ _ rfl s.goTy
    (by unfold goType motiveTy prod below stepType resultLevel U L; idLevels) ⟨rfl,rfl⟩)
  have hp := appCheck (Γ := G) (x := p) (B := .pi N (.pi (stepType (.bvar 2) (.bvar 3))
    (prod (.app (.bvar 2) (.bvar 1)) (below (.bvar 2) (.bvar 1))))) hh
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have hk := appCheck (Γ := G) (x := k) (B := .pi F (prod (.app p (.bvar 1)) (below p (.bvar 1)))) hp
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := G) (x := f) (B := target) hk (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
    (by decide) ⟨rfl,rfl⟩

private def prodShifted : Expr := .pi (.sort U) (.pi carrier carrier)
private def mkShifted : Expr := .pi (.sort U) (.pi carrier
  (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2)))))

private theorem lgetFirst : LGet [U,resultLevel] 0 U :=
  .lget_prev [U] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
private theorem lgetSecond : LGet [U,resultLevel] 1 resultLevel := .lget_last [U] _ _ rfl

private theorem prodLevels : LInstS StructuralShape.pprodFormer [U,resultLevel] prodShifted := by
  have a : LInstLS (.param 0) [U,resultLevel] U := .linstls_param _ _ _ lgetFirst
  have b : LInstLS (.param 1) [U,resultLevel] resultLevel := .linstls_param _ _ _ lgetSecond
  have out : LInstLS (.max (.max L (.param 0)) (.param 1)) [U,resultLevel] resultLevel :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) a (by familyMaxFact))
      b (.lmax_same _)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl a)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl b) (.linsts_sort _ _ _ rfl out))

private theorem mkLevels : LInstS (StructuralShape.pprodCtor 7) [U,resultLevel] mkShifted := by
  unfold StructuralShape.pprodCtor mkShifted prod carrier
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl (.linstls_param 0 _ _ lgetFirst)
  | exact .linsts_sort _ _ _ rfl (.linstls_param 1 _ _ lgetSecond)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | exact .linstls_param 0 _ _ lgetFirst
  | exact .linstls_param 1 _ _ lgetSecond

private theorem inferProduct {G : Context} (s : Slots G) : Core.Infer G.1 G.2 target carrier := by
  have hd : Core.Infer G.1 G.2 (.const 7 [U,resultLevel]) prodShifted :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.basis.pprod prodLevels ⟨rfl,rfl⟩)
  have st := appInfer (Γ := G) (x := setA) (B := .pi carrier carrier) hd rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := setB) (B := carrier) st rfl (by decide) ⟨rfl,rfl⟩

private theorem checkProj {G : Context} (s : Slots G) :
    Core.Check G.1 G.2 (.proj 7 0 major) setA := by
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨rfl,rfl⟩))
  refine ⟨target,target,StructuralShape.pprodCtor 7,mkShifted,8,2,0,0,[U,resultLevel],
    [setA,setB],[],[],s.univs.symm,by decide,s.parent,spine 7 [U,resultLevel] [setA,setB],
    rfl,mkLevels,checkMajor s,.inl rfl,s.ind,s.fields,s.mkTy,?_,rfl,StructuralShape.pprodFormer,
    0,2,.max (.max L (.param 0)) (.param 1),s.basis.pprod,.inl ⟨?_,rfl⟩⟩
  · apply ProjectionRows.Result.proj_result_data setA (.pi setB target)
    · exact ⟨carrier,resultLevel,inferProduct s,.inl rfl,rfl⟩
    · refine .proj_cursor_param [setA] setB carrier
          (.pi setA (.pi (.bvar 1) (prod setA (.bvar 2)))) _ ?_ (by decide)
          (plugCorrect [setB] rfl (.pi setA (.pi (.bvar 1) (prod setA (.bvar 2)))) 0 (by decide))
      exact .proj_cursor_param [] setA (.sort U) _ _ .proj_cursor_nil (by decide)
        (plugCorrect [setA] rfl _ 0 (by decide))
  · exact .pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _))

theorem checkedBody {G : Context} (s : Slots G) : Core.Check G.1 G.2 brecVal brecType := by
  have inn := EqualityElimination.lamCheck (Γ := G) (d := 2) (D := F)
    (b := .proj 7 0 (.app (.app (.app (.const 13 [U]) p) k) (.bvar 0))) (T := setA)
    (stepFormed s) (checkProj s) (by decide) ⟨rfl,rfl⟩ (by simp [agrees]) (by decide)
  have mid := EqualityElimination.lamCheck (Γ := G) (d := 1) (D := N)
    (b := .lam F (.proj 7 0 (.app (.app (.app (.const 13 [U]) p) (.bvar 1)) (.bvar 0))))
    (typeNat s) inn (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,stepType,below,N,motiveTy]) (by decide)
  exact EqualityElimination.lamCheck (Γ := G) (d := 0) (D := motiveTy)
    (b := .lam N (.lam (stepType (.bvar 2) (.bvar 3))
      (.proj 7 0 (.app (.app (.app (.const 13 [U]) (.bvar 2)) (.bvar 1)) (.bvar 0)))))
    (typeMotive s) mid (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,Example.bind,stepType,below,N,motiveTy]) (by decide)

theorem step {G : Context} (s : Slots G) {prior : List Declaration} (fresh : Fresh G point.index) :
    PointStep (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true)
      G point (publishPoint G point) := by
  obtain ⟨u,ht⟩ := formed s
  refine .admit fresh (fun h => ((by decide : point.name ∉ Reserved.protectedNames) h).elim)
    ⟨rfl,rfl,by decide⟩ u ht ?_ ?_
  · intro w e
    have same : brecVal = w := Option.some.inj e
    subst w
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s,.inl rfl⟩
  · intro _ h
    contradiction

end VLean.TermAdmission.NatAddBrecOn
