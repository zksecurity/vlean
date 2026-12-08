/- Specialize List.below at the exact byte fold motive. -/
import Proof.TermAdmission.StringWitnessListBelowAt
import Proof.TermAdmission.StringWitnessByteLoopMatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.StringWitnessByteBelow
open Core Core.Admission Core.Families Core.Families.Example CoreSoundness
open Core.Recursive (baseFull)
open CoreSoundness.IotaWitness (spine)
open VLean.Core.Families.Example.ListStringSlots (formerType recursorType consBody)
open VLean.TermAdmission.StringWitnessListBelowReduction (Slots)

open StringWitnessArrayEmpty (BA)
open StringWitnessUtf8Char (B)
def a : Level := .zero
def lv : Level := .succ .zero
def Ts : Expr := .sort lv
def As : Expr := B
def Ls (x : Expr) := Expr.app (.const 200 [a]) x
def nilE (x : Expr) := Expr.app (.const 209 [a]) x
def consE (x h t : Expr) := apps (.const 210 [a]) [x,h,t]

/-- `List.below.{S a, a} A F x`. -/
def bel (F x : Expr) : Expr := apps (.const 361 [lv,a]) [As,F,x]
/-- The motive of the below package: `fun _ => Y → List α`. -/
def Fm : Expr := .lam (Ls As) (.pi BA BA)

def rL : Level := .succ lv
def carrierS : Expr := .sort lv
def fixedMotS : Expr := .lam (Ls As) carrierS
def unitS : Expr := .const 4 [lv]
def prodC : Expr := .const 7 [lv,lv]
def stepS : Expr :=
  .lam As (.lam (Ls As) (.lam carrierS (apps prodC [.app (Fm) (.bvar 1),.bvar 0])))
def recG : Expr := .const 218 [rL,a]
def argsAt : List Expr := [As,fixedMotS,unitS,stepS]
def reduceAt (x : Expr) : Expr := apps recG (argsAt ++ [x])
def prodAt (x : Expr) : Expr := apps prodC [.app (Fm) x,reduceAt x]

def hd : Expr := .fvar 4 As
def tl : Expr := .fvar 5 (Ls As)
def consH : Expr := consE As hd tl

/-- The instantiated body of `List.below`. -/
def valueAt : Expr :=
  .lam Ts (.lam (.pi (Ls (.bvar 0)) (.sort lv)) (.lam (Ls (.bvar 1))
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
private theorem idW : LInstLS StringWitnessListBelow.w [lv,a] lv :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ (idU lv)) (idV lv) (.lmax_same _)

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
  unfold Ts Ls nilE consE
  unfold VLean.Core.Families.Example.ListStringSlots.T VLean.Core.Families.Example.ListStringSlots.F
    VLean.Core.Families.Example.ListStringSlots.nilAt VLean.Core.Families.Example.ListStringSlots.consAt
    VLean.Core.Families.Example.ListStringSlots.N VLean.Core.Families.Example.ListStringSlots.C apps
  rhsLevels

theorem valueLevels : LInstS StringWitnessListBelow.value [lv,a] valueAt := by
  change LInstS (.lam ListStringSlots.T (.lam (.pi (.app ListStringSlots.F (.bvar 0)) (.sort ListStringSlots.v))
    (.lam (.app ListStringSlots.F (.bvar 1))
    (apps StringWitnessListBelow.rec [.bvar 2,.lam (.app ListStringSlots.F (.bvar 2)) StringWitnessListBelow.carrier,
      StringWitnessListBelow.baseUnit,
      .lam (.bvar 2) (.lam (.app ListStringSlots.F (.bvar 3)) (.lam StringWitnessListBelow.carrier
        (StringWitnessListBelow.pairType (.bvar 4) (.bvar 1) (.bvar 0)))),.bvar 0])))) _ _
  unfold valueAt recG unitS prodC carrierS rL Ts Ls
  unfold StringWitnessListBelow.rec StringWitnessListBelow.carrier StringWitnessListBelow.baseUnit
    StringWitnessListBelow.pairType StringWitnessListBelow.prod
    VLean.Core.Families.Example.ListStringSlots.T VLean.Core.Families.Example.ListStringSlots.F apps
  rhsLevels

def consArgs : List Expr := argsAt ++ [hd,tl]

theorem consFires {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (reduceAt consH) (apps (consRhsAt rL) (consArgs)) := by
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
    refine ⟨200,1,0,1,0,1,recursorType,.app (.bvar 3) (.bvar 0),formerType,(.succ ListStringSlots.v),
      s.consOf,s.consData,s.basis.recursor,?_,s.basis.former,.pi_tail_step _ _ _ _ (.pi_tail_nil _),.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨by rfl,by rfl⟩

theorem delta {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.const 361 [lv,a]) valueAt :=
  baseFull (.red_delta _ _ _ _ _ _ _ rfl s.plain s.notElim s.declValue s.declType valueLevels ⟨rfl,rfl⟩)
theorem delta1 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.app (.const 361 [lv,a]) As) (.app valueAt As) :=
  baseFull (.red_app _ _ _ (delta s) ⟨rfl,rfl⟩)
theorem delta2 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (apps (.const 361 [lv,a]) [As,Fm]) (apps valueAt [As,Fm]) :=
  baseFull (.red_app _ _ _ (delta1 s) (by exact ⟨rfl,rfl⟩))

theorem unfoldCons {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (bel (Fm) consH) (reduceAt consH) :=
  baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ _ (delta2 s) (by exact ⟨rfl,rfl⟩)))
    (Recursive.betaChainRow (k := 2) (by rfl) (by rfl)) (by exact ⟨rfl,rfl⟩))

theorem reduceCons {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (bel (Fm) consH) (prodAt tl) :=
  baseFull (.red_trans _ _ _ (unfoldCons s)
    (baseFull (.red_trans _ _ _ (consFires s)
      (Recursive.betaChainRow (k := 8) (by rfl) (by rfl)) (by exact ⟨rfl,rfl⟩)))
    (by exact ⟨rfl,rfl⟩))


theorem projChecked {G : Context} (s : Slots G) (p : StringListBelowAt.ProdSlots G) :
    Core.Check G.1 G.2 (.proj 7 0 (.fvar 7 (bel Fm consH))) (.app Fm tl) :=
  StringListBelowAt.firstField p lv lv lv lv
    (.lmax_same _) (.lmax_same _)
    rfl (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.inr (reduceCons s)) rfl rfl rfl

end VLean.TermAdmission.StringWitnessByteBelow
