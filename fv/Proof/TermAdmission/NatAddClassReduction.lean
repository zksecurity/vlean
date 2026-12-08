/- The compiler's HAdd Nat call reduces through the exact two instance
   constructors to Nat.add. No arithmetic equation is assumed here. -/
import Proof.TermAdmission.NatDivisionFuel
import Proof.TermAdmission.NatWitnessHAdd

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.NatAddClassReduction
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull betaChainRow)
open Core.Families.Example.Natural (N L)
open CoreSoundness.IotaWitness (spine)
open Core.Primitive (app₂)

structure Reads (G : Context) : Prop where
  add : NatWitnessAdd.Slots G
  hAdd : NatWitnessHAdd.Slots G
  projType : G.1.constType 95 1 NatWitnessAdd.projType 0
  projValue : G.1.constValue 95 NatWitnessAdd.projValue 0
  instType : G.1.constType 96 0 NatWitnessAdd.instType 0
  instValue : G.1.constValue 96 (NatWitnessAdd.instValue 50) 0
  hProjType : G.1.constType 100 3 NatWitnessHAdd.projType 0
  hProjValue : G.1.constValue 100 NatWitnessHAdd.projValue 0
  hInstType : G.1.constType 101 1 NatWitnessHAdd.instType 0
  hInstValue : G.1.constValue 101 NatWitnessHAdd.instValue 0
  projClass : G.1.natOpClass 95 = 0
  projElim : G.1.eliminator 95 = false
  instClass : G.1.natOpClass 96 = 0
  instElim : G.1.eliminator 96 = false
  hProjClass : G.1.natOpClass 100 = 0
  hProjElim : G.1.eliminator 100 = false
  hInstClass : G.1.natOpClass 101 = 0
  hInstElim : G.1.eliminator 101 = false

private def hProjVal : Expr :=
  .lam (.sort L) (.lam (.sort L) (.lam (NatShiftHelper.outSort 81)
    (.lam (NatShiftHelper.heteroMul 97 (.bvar 2) (.bvar 1) (.bvar 0)) (.proj 97 0 (.bvar 0)))))
private def addProjVal : Expr :=
  .lam (.sort L) (.lam (.app (.const 92 [.zero]) (.bvar 0)) (.proj 92 0 (.bvar 0)))
private def hInstVal : Expr :=
  .lam (.sort L) (.lam (.app (.const 92 [.zero]) (.bvar 0))
    (apps (.const 98 [.zero,.zero,.zero]) [.bvar 1,.bvar 1,.bvar 1,
      .lam (.bvar 1) (.lam (.bvar 2) (apps (.const 95 [.zero]) [.bvar 3,.bvar 2,.bvar 1,.bvar 0]))]))

local macro "classLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

private theorem addLevel : LInstS NatWitnessAdd.projValue [.zero] addProjVal := by classLevels
private theorem hAddLevel : LInstS NatWitnessHAdd.projValue [.zero,.zero,.zero] hProjVal := by classLevels
private theorem hInstLevel : LInstS NatWitnessHAdd.instValue [.zero] hInstVal := by classLevels

private def hInst := apps (.const 101 [.zero]) [N,.const 96 []]
private def hField : Expr := .lam N (.lam N (apps (.const 95 [.zero]) [N,.const 96 [],.bvar 1,.bvar 0]))
private def hCtor := apps (.const 98 [.zero,.zero,.zero]) [N,N,N,hField]

theorem acrossApps {G : Context} {f g : Expr} (d : Core.Red G.1 G.2 f g)
    (cf : f.lbr = 0) (cg : g.lbr = 0) (args : List Expr) (closed : ∀ a ∈ args, a.lbr = 0) :
    Core.Red G.1 G.2 (apps f args) (apps g args) := by
  induction args generalizing f g with
  | nil => exact d
  | cons a rest ih =>
    have ca := closed a (.head _)
    have fc : (Expr.app f a).lbr = 0 := by simp [Expr.lbr,cf,ca]
    have gc : (Expr.app g a).lbr = 0 := by simp [Expr.lbr,cg,ca]
    exact ih (baseFull (.red_app _ _ _ d ⟨fc,gc⟩)) fc gc (fun x mem => closed x (.tail _ mem))

private theorem hProjection {G : Context} (s : Reads G) :
    Core.Red G.1 G.2 (apps (.const 100 [.zero,.zero,.zero]) [N,N,N,hInst]) hField := by
  have d₁ : Core.Red G.1 G.2 (.const 100 [.zero,.zero,.zero]) hProjVal :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.hProjClass s.hProjElim s.hProjValue s.hProjType hAddLevel ⟨rfl,rfl⟩)
  have f₁ := acrossApps d₁ rfl rfl [N,N,N,hInst] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl)
  have f₂ : Core.Red G.1 G.2 (apps hProjVal [N,N,N,hInst]) (.proj 97 0 hInst) :=
    betaChainRow (k := 3) rfl rfl
  have di : Core.Red G.1 G.2 (.const 101 [.zero]) hInstVal :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.hInstClass s.hInstElim s.hInstValue s.hInstType hInstLevel ⟨rfl,rfl⟩)
  have fi := acrossApps di rfl rfl [N,.const 96 []] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> rfl)
  have bi : Core.Red G.1 G.2 (apps hInstVal [N,.const 96 []]) hCtor := betaChainRow (k := 1) rfl rfl
  have pr : Core.Red G.1 G.2 (.proj 97 0 hInst) hField := by
    refine Recursive.deriveFull (.core (.reduce (.red_proj 97 0 hInst hCtor hField (.inr (NatAddGo.redTrans fi bi ⟨rfl,rfl⟩)) ?_ ⟨rfl,rfl⟩)))
    exact ⟨98,3,1,0,0,[.zero,.zero,.zero],[N,N,N,hField],s.hAdd.fields,by decide,s.hAdd.parent,
      spine 98 [.zero,.zero,.zero] [N,N,N,hField],getOfLookup rfl,⟨rfl,⟨0,s.hAdd.data⟩,rfl,s.hAdd.universes.symm⟩⟩
  exact NatAddGo.redTrans f₁ (NatAddGo.redTrans f₂ pr ⟨rfl,rfl⟩) ⟨rfl,rfl⟩

private theorem projection {G : Context} (s : Reads G) :
    Core.Red G.1 G.2 (apps (.const 95 [.zero]) [N,.const 96 []]) (.const 50 []) := by
  have d₁ : Core.Red G.1 G.2 (.const 95 [.zero]) addProjVal :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.projClass s.projElim s.projValue s.projType addLevel ⟨rfl,rfl⟩)
  have f₁ := acrossApps d₁ rfl rfl [N,.const 96 []] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> rfl)
  have f₂ : Core.Red G.1 G.2 (apps addProjVal [N,.const 96 []]) (.proj 92 0 (.const 96 [])) :=
    betaChainRow (k := 1) rfl rfl
  have di : Core.Red G.1 G.2 (.const 96 []) (NatWitnessAdd.instValue 50) :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.instClass s.instElim s.instValue s.instType
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have pr : Core.Red G.1 G.2 (.proj 92 0 (.const 96 [])) (.const 50 []) := by
    refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 _ _ _ (.inr di) ?_ ⟨rfl,rfl⟩)))
    exact ⟨93,1,1,0,0,[.zero],[N,.const 50 []],s.add.fields,by decide,s.add.parent,
      spine 93 [.zero] [N,.const 50 []],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩
  exact NatAddGo.redTrans f₁ (NatAddGo.redTrans f₂ pr ⟨rfl,rfl⟩) ⟨rfl,rfl⟩

theorem reduces {G : Context} (s : Reads G) {a b : Expr} (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Red G.1 G.2 (NatDivFuel.add a b) (app₂ 50 a b) := by
  have f₁ := acrossApps (hProjection s) rfl rfl [a,b] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> assumption)
  have f₂ : Core.Red G.1 G.2 (apps hField [a,b]) (apps (.const 95 [.zero]) [N,.const 96 [],a,b]) :=
    betaChainRow (k := 1) (by
      simp [Recursive.betaChain,Recursive.betaStep,Recursive.openOne,hField,apps,Expr.lbr,N,ca,cb,
         NatAddGo.openClosed _ ca]) (by simp [apps,Expr.lbr,N,ca,cb])
  have f₃ := acrossApps (projection s) rfl rfl [a,b] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> assumption)
  have cl : (app₂ 50 a b).lbr = 0 := by simp [app₂,Expr.lbr,ca,cb]
  exact NatAddGo.redTrans f₁ (NatAddGo.redTrans f₂ f₃ ⟨by simp [apps,hField,Expr.lbr,N,ca,cb],cl⟩)
    ⟨by simp [NatDivFuel.add,NatWitnessBinary.call,NatDivFuel.addPin,apps,Expr.lbr,N,ca,cb],cl⟩

end VLean.TermAdmission.NatAddClassReduction
