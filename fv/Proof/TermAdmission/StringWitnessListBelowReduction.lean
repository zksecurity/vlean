/- The List.below equations at the locals of the exported brecOn.go.
   They use the actual delta and ordinary iota rows of the source model. -/
import Proof.TermAdmission.StringWitnessListBrecOn

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.StringWitnessListBelowReduction
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.ListStringSlots
open Core.Families.Example.ListStringSlots.CasesOn (m z)
open CoreSoundness.IotaWitness (spine)
open StringWitnessListBelow (w carrier fixedMot baseUnit prod rec pairType)
open StringWitnessListBrecOn (below)

def h := Expr.fvar 4 A
def t := Expr.fvar 5 L
def nil := nilAt A
def cons := consAt A h t
def stepAt := Expr.lam A (.lam L (.lam carrier (pairType m (.bvar 1) (.bvar 0))))
def reduceAt (x : Expr) := apps rec [A,fixedMot,baseUnit,stepAt,x]
def residual := reduceAt t
def product := pairType m t residual

private def rhsHeader (r : Level) (body : Expr) : Expr :=
  let motiveType := Expr.pi (.app F (.bvar 0)) (.sort r)
  let zeroType := Expr.app (.bvar 0) (nilAt (.bvar 1))
  let stepType := Expr.pi (.bvar 2) (.pi (.app F (.bvar 3))
    (.pi (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (consAt (.bvar 5) (.bvar 2) (.bvar 1)))))
  .lam T (.lam motiveType (.lam zeroType (.lam stepType body)))
def nilRhsAt (r : Level) : Expr := rhsHeader r (.bvar 1)
def consRhsAt (r : Level) : Expr :=
  rhsHeader r (.lam (.bvar 3) (.lam (.app F (.bvar 4))
    (apps (.bvar 2) [.bvar 1,.bvar 0,apps (.const 218 [r,u]) [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]])))

structure Slots (G : Context) : Prop where
  basis : CasesOn.Slots G
  plain : G.1.natOpClass 361 = 0
  notElim : G.1.eliminator 361 = false
  declType : G.1.constType 361 2 StringWitnessListBelow.declaredType 0
  declValue : G.1.constValue 361 StringWitnessListBelow.value 0
  recData : G.1.recData 218 4 0 0
  recKind : G.1.kind 218 = .recursorSlot
  privRec : G.1.slotPrivate 218 = false
  recArity : G.2.universeCount 218 = 2
  nilKind : G.1.kind 209 = .ctorSlot
  nilPriv : G.1.slotPrivate 209 = false
  nilClass : G.1.natOpClass 209 ≠ 15
  nilRhsPriv : G.2.exprPrivate nilBody = false
  nilRec : G.2.recItem 218 0 0 209 nilBody
  nilOf : G.2.ctorOf 209 200 0
  nilData : G.2.ctorData 209 1 0 0
  consKind : G.1.kind 210 = .ctorSlot
  consPriv : G.1.slotPrivate 210 = false
  consClass : G.1.natOpClass 210 ≠ 15
  consRhsPriv : G.2.exprPrivate consBody = false
  consRec : G.2.recItem 218 1 2 210 consBody
  consOf : G.2.ctorOf 210 200 1
  consData : G.2.ctorData 210 1 2 0
  listIsInd : G.2.isInd 200 = true
  listPriv : G.1.slotPrivate 200 = false
  listData : G.2.indData 200 1 0 2 1

private theorem idV (r : Level) : LInstLS v [r,u] r :=
  .linstls_param _ _ _ (.lget_prev [_] _ _ 0 (by change 0 + 1 < 2; decide) (.lget_last [] _ _ rfl))
private theorem idU (r : Level) : LInstLS u [r,u] u :=
  .linstls_param _ _ _ (.lget_last [_] _ _ rfl)
private theorem idW : LInstLS w [v,u] w :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_succ _ _ _ (idU _)) (idV _) (by familyMaxFact)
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

private theorem nilLevels (r : Level) : LInstS nilBody [r,u] (nilRhsAt r) := by
  change LInstS (nilRhsAt v) _ _
  unfold nilRhsAt rhsHeader T F nilAt consAt N C apps
  rhsLevels
private theorem consLevels (r : Level) : LInstS consBody [r,u] (consRhsAt r) := by
  change LInstS (consRhsAt v) _ _
  unfold consRhsAt rhsHeader T F nilAt consAt N C apps
  rhsLevels

private theorem bodyLevels : LInstS StringWitnessListBelow.value [v,u] StringWitnessListBelow.value := by
  change LInstS (.lam T (.lam (.pi (.app F (.bvar 0)) (.sort v)) (.lam (.app F (.bvar 1))
    (apps rec [.bvar 2,.lam (.app F (.bvar 2)) carrier,baseUnit,
      .lam (.bvar 2) (.lam (.app F (.bvar 3)) (.lam carrier (pairType (.bvar 4) (.bvar 1) (.bvar 0)))),
      .bvar 0])))) _ _
  unfold rec T F carrier baseUnit pairType prod apps
  rhsLevels

private def Args := [A,fixedMot,baseUnit,stepAt]

private theorem nilFires {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (reduceAt nil) (apps (nilRhsAt (.succ w)) Args) := by
  let row : RecursorRows.Row :=
    ⟨218,209,0,0,[.succ w,u],[u],Args,[],[],nil,nil,[A],[],nilBody,nilRhsAt (.succ w)⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨s.recKind,s.recArity.symm,spine 218 [.succ w,u] (Args ++ [nil]),s.recData⟩
  · exact .inl rfl
  · exact ⟨s.nilKind,s.privRec,s.nilPriv,s.nilRhsPriv⟩
  · intro h; exact (s.nilClass h).elim
  · exact spine 209 [u] [A]
  · exact ⟨rfl,rfl,by rw [s.recArity]; decide,s.nilRec,nilLevels _,rfl⟩
  · left
    refine ⟨200,0,0,1,0,1,recursorType,.app (.bvar 3) (.bvar 0),formerType,.succ v,
      s.nilOf,s.nilData,s.basis.recursor,?_,s.basis.former,.pi_tail_step _ _ _ _ (.pi_tail_nil _),.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

private theorem consFires {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (reduceAt cons) (apps (consRhsAt (.succ w)) (Args ++ [h,t])) := by
  let row : RecursorRows.Row :=
    ⟨218,210,0,1,[.succ w,u],[u],Args,[],[],cons,cons,[A],[h,t],consBody,consRhsAt (.succ w)⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨s.recKind,s.recArity.symm,spine 218 [.succ w,u] (Args ++ [cons]),s.recData⟩
  · exact .inl rfl
  · exact ⟨s.consKind,s.privRec,s.consPriv,s.consRhsPriv⟩
  · intro h; exact (s.consClass h).elim
  · exact spine 210 [u] [A,h,t]
  · exact ⟨rfl,rfl,by rw [s.recArity]; decide,s.consRec,consLevels _,rfl⟩
  · left
    refine ⟨200,1,0,1,0,1,recursorType,.app (.bvar 3) (.bvar 0),formerType,.succ v,
      s.consOf,s.consData,s.basis.recursor,?_,s.basis.former,.pi_tail_step _ _ _ _ (.pi_tail_nil _),.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

private theorem delta {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.const 361 [v,u]) StringWitnessListBelow.value :=
  baseFull (.red_delta _ _ _ _ _ _ _ rfl s.plain s.notElim s.declValue s.declType bodyLevels ⟨rfl,rfl⟩)
private theorem delta1 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (.app (.const 361 [v,u]) A) (.app StringWitnessListBelow.value A) :=
  baseFull (.red_app _ _ _ (delta s) ⟨rfl,rfl⟩)
private theorem delta2 {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (apps (.const 361 [v,u]) [A,m]) (apps StringWitnessListBelow.value [A,m]) :=
  baseFull (.red_app _ _ _ (delta1 s) ⟨rfl,rfl⟩)

inductive Arg where
  | nil | cons | tail

def argument : Arg → Expr
  | .nil => nil
  | .cons => cons
  | .tail => t

theorem unfoldAt {G : Context} (s : Slots G) (a : Arg) :
    Core.Red G.1 G.2 (below m A (argument a)) (reduceAt (argument a)) := by
  cases a <;>
    exact baseFull (.red_trans _ _ _ (baseFull (.red_app _ _ _ (delta2 s) ⟨rfl,rfl⟩))
      (Recursive.betaChainRow (k := 2) rfl rfl) ⟨rfl,rfl⟩)

theorem reduceNil {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (below m A nil) baseUnit :=
  baseFull (.red_trans _ _ _ (unfoldAt s .nil)
    (baseFull (.red_trans _ _ _ (nilFires s) (Recursive.betaChainRow (k := 3) rfl rfl) ⟨rfl,rfl⟩)) ⟨rfl,rfl⟩)

theorem reduceCons {G : Context} (s : Slots G) :
    Core.Red G.1 G.2 (below m A cons) product :=
  baseFull (.red_trans _ _ _ (unfoldAt s .cons)
    (baseFull (.red_trans _ _ _ (consFires s) (Recursive.betaChainRow (k := 8) rfl rfl) ⟨rfl,rfl⟩)) ⟨rfl,rfl⟩)

private theorem stuckResidual {G : Context} (s : Slots G) :
    Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) residual true := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.guard
  refine ⟨.many,.stuck_rec _ t t L 218 200 1 0 2 1
    ⟨rfl,[.succ w,u],Args ++ [t],Args,[],[],0,spine 218 [.succ w,u] (Args ++ [t]),
      s.recKind,s.privRec,s.recData,rfl,.inl rfl⟩
    (baseFull (.stuck_fvar _ _ 5 [] rfl (.spine_head _ (fun _ _ h => nomatch h))))
    ⟨L,[u],[A],baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,
      spine 200 [u] [A],s.listIsInd,s.listPriv,s.listData⟩ (by decide)⟩

theorem residualConv {G : Context} (s : Slots G) :
    Core.DefEq G.1 G.2 (below m A t) residual true :=
  baseFull (.defeq_red_ev _ _ _ residual residual L L L .zero true true false false (unfoldAt s .tail)
    (fun h => nomatch h) (fun _ => rfl) (fun h => nomatch h)
    (fun h => (h ⟨rfl,rfl⟩).elim) (.inl rfl) (.inr ⟨rfl,fun h => h.2.2.1 rfl⟩)
    (fun _ => baseFull (.normal_stuck _ 2 true (.inr rfl) (stuckResidual s)))
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl) (.inl rfl)
    (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)

end VLean.TermAdmission.StringWitnessListBelowReduction
