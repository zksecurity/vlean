/- `List.below.{S b, a}` at a cons with the closed motive `fun _ => List β`: the delta of slot 361, three betas, the
ordinary iota step of `List.rec.{S w, a}` with `w = max (S a) (S b)` and nine betas, down to
`PProd.{S b, w} (List β) (List.rec … t)`, and the typing of the first field of that package. -/
import Proof.TermAdmission.StringWitnessListBelowAt

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringListMapBelow
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open CoreSoundness.IotaWitness (spine)
open VLean.TermAdmission.StringListMatch (a lv Ls Lc nilE consE)
open VLean.Core.Families.Example.ListStringSlots (formerType recursorType consBody)
open VLean.TermAdmission.StringWitnessListBelowReduction (Slots)
open VLean.TermAdmission.StringListMatch renaming T → Ts, A → As
open VLean.TermAdmission.StringListBelowAt (ProdSlots prodL firstField)

def bL : Level := .param 1
def vL : Level := .succ bL
def wL : Level := .max (.succ a) vL
def rL : Level := .succ wL

/-- The target element type `β` and the target list type. -/
def B : Expr := .fvar 1 (.sort vL)
def Lb (x : Expr) : Expr := .app (.const 200 [bL]) x
/-- The motive of the below package: `fun _ => List β`. -/
def Fm : Expr := .lam (Ls As) (Lb B)
/-- `List.below.{S b, a} α (fun _ => List β) x`. -/
def bel (x : Expr) : Expr := apps (.const 361 [vL,a]) [As,Fm,x]

def carrierS : Expr := .sort wL
def fixedMotS : Expr := .lam (Ls As) carrierS
def unitS : Expr := .const 4 [wL]
def prodC : Expr := .const 7 [vL,wL]
def stepS : Expr :=
  .lam As (.lam (Ls As) (.lam carrierS (apps prodC [.app Fm (.bvar 1),.bvar 0])))
def recG : Expr := .const 218 [rL,a]
def argsAt : List Expr := [As,fixedMotS,unitS,stepS]
def reduceAt (x : Expr) : Expr := apps recG (argsAt ++ [x])
def prodAt (x : Expr) : Expr := apps prodC [.app Fm x,reduceAt x]

def hd : Expr := .fvar 5 As
def tl : Expr := .fvar 6 (Ls As)
def consH : Expr := consE As hd tl

/-- The instantiated body of `List.below`. -/
def valueAt : Expr :=
  .lam Ts (.lam (.pi (Ls (.bvar 0)) (.sort vL)) (.lam (Ls (.bvar 1))
    (apps recG [.bvar 2,.lam (Ls (.bvar 2)) carrierS,unitS,
      .lam (.bvar 2) (.lam (Ls (.bvar 3)) (.lam carrierS (apps prodC [.app (.bvar 4) (.bvar 1),.bvar 0]))),.bvar 0])))

def consRhsAt (r : Level) : Expr :=
  .lam Ts (.lam (.pi (Ls (.bvar 0)) (.sort r)) (.lam (.app (.bvar 0) (nilE (.bvar 1)))
    (.lam (.pi (.bvar 2) (.pi (Ls (.bvar 3)) (.pi (.app (.bvar 3) (.bvar 0))
      (.app (.bvar 4) (consE (.bvar 5) (.bvar 2) (.bvar 1))))))
      (.lam (.bvar 3) (.lam (Ls (.bvar 4))
        (apps (.bvar 2) [.bvar 1,.bvar 0,apps (.const 218 [r,a]) [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]]))))))

private theorem idV (r : Level) : LInstLS (.param 0) [r,a] r :=
  .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by simp) (.lget_last [] _ _ rfl))
private theorem idU (r : Level) : LInstLS (.param 1) [r,a] a :=
  .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
private theorem idW : LInstLS StringWitnessListBelow.w [vL,a] wL :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ (idU vL)) (idV vL) (by unfold wL vL bL a; familyMaxFact)

local macro "rhsLevels" : tactic => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact idV _
  | exact idU _
  | exact idW
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ)

theorem consLevels : LInstS consBody [rL,a] (consRhsAt rL) := by
  change LInstS (VLean.TermAdmission.StringWitnessListBelowReduction.consRhsAt (.param 0)) _ _
  unfold VLean.TermAdmission.StringWitnessListBelowReduction.consRhsAt
    VLean.TermAdmission.StringWitnessListBelowReduction.rhsHeader consRhsAt
  unfold StringListMatch.T StringListMatch.Ls StringListMatch.Lc StringListMatch.nilE StringListMatch.consE
  unfold VLean.Core.Families.Example.ListStringSlots.T VLean.Core.Families.Example.ListStringSlots.F
    VLean.Core.Families.Example.ListStringSlots.nilAt VLean.Core.Families.Example.ListStringSlots.consAt
    VLean.Core.Families.Example.ListStringSlots.N VLean.Core.Families.Example.ListStringSlots.C apps
  rhsLevels

theorem valueLevels : LInstS StringWitnessListBelow.value [vL,a] valueAt := by
  change LInstS (.lam ListStringSlots.T (.lam (.pi (.app ListStringSlots.F (.bvar 0)) (.sort ListStringSlots.v))
    (.lam (.app ListStringSlots.F (.bvar 1))
    (apps StringWitnessListBelow.rec [.bvar 2,.lam (.app ListStringSlots.F (.bvar 2)) StringWitnessListBelow.carrier,
      StringWitnessListBelow.baseUnit,
      .lam (.bvar 2) (.lam (.app ListStringSlots.F (.bvar 3)) (.lam StringWitnessListBelow.carrier
        (StringWitnessListBelow.pairType (.bvar 4) (.bvar 1) (.bvar 0)))),.bvar 0])))) _ _
  unfold valueAt recG unitS prodC carrierS rL StringListMatch.T StringListMatch.Ls StringListMatch.Lc
  unfold StringWitnessListBelow.rec StringWitnessListBelow.carrier StringWitnessListBelow.baseUnit
    StringWitnessListBelow.pairType StringWitnessListBelow.prod
    VLean.Core.Families.Example.ListStringSlots.T VLean.Core.Families.Example.ListStringSlots.F apps
  rhsLevels

def consArgs : List Expr := argsAt ++ [hd,tl]

theorem consFires {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (reduceAt consH) (apps (consRhsAt rL) consArgs) := by
  let row : RecursorRows.Row :=
    ⟨218,210,0,1,[rL,a],[a],argsAt,[],[],consH,consH,[As],[hd,tl],consBody,consRhsAt rL⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨s.recKind,s.recArity.symm,spine 218 [rL,a] (argsAt ++ [consH]),s.recData⟩
  · exact .inl rfl
  · exact ⟨s.consKind,s.privRec,s.consPriv,s.consRhsPriv⟩
  · intro h; exact (s.consClass h).elim
  · exact spine 210 [a] [As,hd,tl]
  · exact ⟨rfl,rfl,by rw [s.recArity]; change exprLpb consBody ≤ 2; decide,s.consRec,consLevels,rfl⟩
  · left
    refine ⟨200,1,0,1,0,1,recursorType,.app (.bvar 3) (.bvar 0),formerType,.succ ListStringSlots.v,
      s.consOf,s.consData,s.basis.recursor,?_,s.basis.former,.pi_tail_step _ _ _ _ (.pi_tail_nil _),.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem delta {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.const 361 [vL,a]) valueAt :=
  baseFull (.red_delta _ _ _ _ _ _ _ rfl s.plain s.notElim s.declValue s.declType valueLevels ⟨rfl,rfl⟩)
theorem delta1 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.app (.const 361 [vL,a]) As) (.app valueAt As) :=
  baseFull (.red_app _ _ _ (delta s) ⟨rfl,rfl⟩)
theorem delta2 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (apps (.const 361 [vL,a]) [As,Fm]) (apps valueAt [As,Fm]) :=
  baseFull (.red_app _ _ _ (delta1 s) ⟨rfl,rfl⟩)

theorem unfoldCons {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (bel consH) (reduceAt consH) :=
  baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ _ (delta2 s) ⟨rfl,rfl⟩))
    (Recursive.betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩)

theorem reduceCons {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (bel consH) (prodAt tl) :=
  baseFull (.red_trans _ _ _ (unfoldCons s)
    (baseFull (.red_trans _ _ _ (consFires s)
      (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩))
    ⟨rfl,rfl⟩)

theorem vMax1 : LMaxS (.succ .zero) vL (.max (.succ .zero) vL) := by
  unfold vL bL
  familyMaxFact
theorem vMax2 : LMaxS (.max (.succ .zero) vL) wL (.max (.max (.succ .zero) vL) wL) := by
  unfold wL vL bL a
  familyMaxFact

/-- The projection `(below at cons).1` has type `List β`, the motive at the tail. -/
theorem projChecked {G : Context} (s : Slots G) (p : ProdSlots G) :
    Core.Check G.1 G.2 (.proj 7 0 (.fvar 7 (bel consH))) (.app Fm tl) :=
  firstField p vL wL _ _ vMax1 vMax2 rfl (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.inr (reduceCons s)) rfl rfl rfl

end VLean.TermAdmission.StringListMapBelow
