/- The two reductions needed to check the exported dependent conditional.
   They use three stored definitions and the actual Bool iota rows. -/
import Proof.TermAdmission.NatWitnessReflects
import Proof.TermAdmission.DiteWitness
import Proof.TermAdmission.NatAddWitnessGo

set_option autoImplicit false
namespace VLean.TermAdmission.NatReflectsReduction
open Core Core.Admission Core.Families
open Core.Recursive (baseFull betaChainRow)
open CoreSoundness.IotaWitness (spine)
open BoolWitness (choice left right rhs recTy)
open NatReflects (declValue declType motive altF altT)

private abbrev one : Level := .succ .zero
private abbrev P : Expr := .sort .zero
private def q : Expr := .fvar 1 P
def isTrue (b : Bool) : Expr := if b then right else left
private def index (b : Bool) : Nat := if b then 17 else 16
private def ordinal (b : Bool) : Nat := if b then 1 else 0
def branch (b : Bool) : Nat := if b then 0 else 1
def shifted (i : Nat) : Expr :=
  .lam (.pi choice (.sort one)) (.lam (.app (.bvar 0) left) (.lam (.app (.bvar 1) right) (.bvar i)))

structure BoolColumns (G : Context) : Prop where
  kindR : G.1.kind 18 = .recursorSlot
  privR : G.1.slotPrivate 18 = false
  kindB : ∀ b, G.1.kind (index b) = .ctorSlot
  privB : ∀ b, G.1.slotPrivate (index b) = false
  privRhs : ∀ b, G.2.exprPrivate (rhs (branch b)) = false
  natClass : ∀ b, G.1.natOpClass (index b) ≠ 15
  arity : G.2.universeCount 18 = 1
  data : G.1.recData 18 3 0 0
  item : ∀ b, G.2.recItem 18 (ordinal b) 0 (index b) (rhs (branch b))
  parent : ∀ b, G.2.ctorOf (index b) 15 (ordinal b)
  fields : ∀ b, G.2.ctorData (index b) 0 0 0
  former : G.1.constType 15 0 (.sort one) 0
  recursor : G.1.constType 18 1 recTy 0

private theorem rhsLevels (i : Nat) : LInstS (rhs i) [one] (shifted i) :=
  .linsts_lam _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))))
    (.linsts_skip _ _ rfl rfl)

theorem dispatchReduced {G : Context} (s : BoolColumns G) (b : Bool) {f l r major : Expr}
    (step : major = isTrue b ∨ Core.Red G.1 G.2 major (isTrue b))
    (cm : major.lbr = 0) (cf : f.lbr = 0) (cl : l.lbr = 0) (cr : r.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const 18 [one]) [f,l,r,major]) (apps (shifted (branch b)) [f,l,r]) := by
  let row : RecursorRows.Row :=
    ⟨18,index b,0,ordinal b,[one],[],[f,l,r],[],[],major,isTrue b,[],[],rhs (branch b),shifted (branch b)⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨s.kindR,s.arity.symm,spine 18 [one] [f,l,r,major],s.data⟩
  · exact step
  · exact ⟨s.kindB b,s.privR,s.privB b,s.privRhs b⟩
  · exact fun h => (s.natClass b h).elim
  · cases b <;> exact spine _ [] []
  · exact ⟨by cases b <;> rfl,by cases b <;> rfl,by change exprLpb (rhs (branch b)) ≤ G.2.universeCount 18; rw [s.arity]; cases b <;> decide,
      s.item b,rhsLevels _,rfl⟩
  · left
    refine ⟨15,ordinal b,0,0,0,0,recTy,.app (.bvar 3) (.bvar 0),.sort one,one,
      s.parent b,s.fields b,s.recursor,?_,s.former,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · cases b <;> exact ⟨by simp [apps,Expr.lbr,isTrue,left,right,cf,cl,cr,cm],
      by simp [apps,Expr.lbr,shifted,branch,choice,left,right,cf,cl,cr,cm]⟩

private theorem dispatch {G : Context} (s : BoolColumns G) (b : Bool) {f l r : Expr}
    (cf : f.lbr = 0) (cl : l.lbr = 0) (cr : r.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const 18 [one]) [f,l,r,isTrue b]) (apps (shifted (branch b)) [f,l,r]) :=
  dispatchReduced s b (.inl rfl) (by cases b <;> rfl) cf cl cr

structure DeltaReads (G : Context) : Prop where
  reflectV : G.1.constValue 159 declValue 0
  reflectT : G.1.constType 159 0 declType 0
  matchV : G.1.constValue 158 NatReflectsMatch.matchValue 0
  matchT : G.1.constType 158 1 NatReflectsMatch.matchType 0
  casesV : G.1.constValue 157 NatBoolCases.casesValue 0
  casesT : G.1.constType 157 1 NatBoolCases.casesType 0
  reflectPlain : G.1.natOpClass 159 = 0
  matchPlain : G.1.natOpClass 158 = 0
  casesPlain : G.1.natOpClass 157 = 0
  reflectNotElim : G.1.eliminator 159 = false
  matchNotElim : G.1.eliminator 158 = false
  casesNotElim : G.1.eliminator 157 = false
  notPlain : G.1.natOpClass 155 = 0
  notNotElim : G.1.eliminator 155 = false

private theorem casesLevels :
    LInstS NatBoolCases.casesValue [one] (NatBoolCases.casesValueAt one) := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param

private theorem deltaApps {G : Context} {f g : Expr} (d : Core.Red G.1 G.2 f g)
    (cf : f.lbr = 0) (cg : g.lbr = 0) (args : List Expr) (closed : ∀ x ∈ args, x.lbr = 0) :
    Core.Red G.1 G.2 (apps f args) (apps g args) := by
  induction args generalizing f g with
  | nil => exact d
  | cons a rest ih =>
    have ca := closed a (.head _)
    have fc : (Expr.app f a).lbr = 0 := by simp [Expr.lbr,cf,ca]
    have gc : (Expr.app g a).lbr = 0 := by simp [Expr.lbr,cg,ca]
    exact ih (baseFull (.red_app _ _ _ d ⟨fc,gc⟩)) fc gc (fun x mem => closed x (.tail _ mem))

private def answer (b : Bool) : Expr := if b then q else .app (.const 155 []) q
private def slice : Expr := .lam choice (apps motive [.bvar 0,q])
private def args : List Expr := [slice,.app altF q,.app altT q]

theorem reduces {G : Context} (bs : BoolColumns G) (s : DeltaReads G) (bit : Bool) :
    Core.Red G.1 G.2 (apps (.const 159 []) [isTrue bit,q]) (answer bit) := by
  have a : Core.Red G.1 G.2 (.const 159 []) declValue :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.reflectPlain s.reflectNotElim s.reflectV s.reflectT
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have b : Core.Red G.1 G.2 (.const 158 [one]) (NatReflectsMatch.matchValueAt one) :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.matchPlain s.matchNotElim s.matchV s.matchT
      NatReflectsMatch.valueLevelsOne ⟨rfl,rfl⟩)
  have c : Core.Red G.1 G.2 (.const 157 [one]) (NatBoolCases.casesValueAt one) :=
    baseFull (.red_delta _ _ _ _ _ _ _ rfl s.casesPlain s.casesNotElim s.casesV s.casesT
      casesLevels ⟨rfl,rfl⟩)
  have d₁ := deltaApps a rfl rfl [isTrue bit,q] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> cases bit <;> rfl)
  have d₂ : Core.Red G.1 G.2 (apps declValue [isTrue bit,q])
      (apps (.const 158 [one]) [motive,isTrue bit,q,altF,altT]) :=
    betaChainRow (k := 1) (by cases bit <;> rfl) (by cases bit <;> rfl)
  have d₃ := deltaApps b rfl rfl [motive,isTrue bit,q,altF,altT] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> cases bit <;> rfl)
  have d₄ : Core.Red G.1 G.2 (apps (NatReflectsMatch.matchValueAt one) [motive,isTrue bit,q,altF,altT])
      (apps (.const 157 [one]) [slice,isTrue bit,.app altF q,.app altT q]) :=
    betaChainRow (k := 4) (by cases bit <;> rfl) (by cases bit <;> rfl)
  have d₅ := deltaApps c rfl rfl [slice,isTrue bit,.app altF q,.app altT q] (by
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> cases bit <;> rfl)
  have d₆ : Core.Red G.1 G.2 (apps (NatBoolCases.casesValueAt one) [slice,isTrue bit,.app altF q,.app altT q])
      (apps (.const 18 [one]) (args ++ [isTrue bit])) :=
    betaChainRow (k := 3) (by cases bit <;> rfl) (by cases bit <;> rfl)
  have d₇ : Core.Red G.1 G.2 (apps (.const 18 [one]) (args ++ [isTrue bit]))
      (apps (shifted (branch bit)) args) := dispatch bs bit rfl rfl rfl
  have d₈ : Core.Red G.1 G.2 (apps (shifted (branch bit)) args) (answer bit) :=
    betaChainRow (k := 3) (by cases bit <;> rfl) (by cases bit <;> rfl)
  cases bit <;>
    exact NatAddGo.redTrans d₁ (NatAddGo.redTrans d₂ (NatAddGo.redTrans d₃ (NatAddGo.redTrans d₄
      (NatAddGo.redTrans d₅ (NatAddGo.redTrans d₆ (NatAddGo.redTrans d₇ d₈ ⟨rfl,rfl⟩) ⟨rfl,rfl⟩)
      ⟨rfl,rfl⟩) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩

theorem convertsFalse {G : Context} (bs : BoolColumns G) (s : DeltaReads G) :
    Core.DefEq G.1 G.2 (.app (.const 155 []) q) (apps (.const 159 []) [left,q]) true := by
  apply baseFull
  refine .defeq_symm _ _ true true (baseFull (.defeq_red _ _ _ true true false (reduces bs s false)
    (fun h => nomatch h) (fun _ => rfl) ?_ ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩
  exact fun _ => .shape_const _ 155 [] [q] (spine 155 [] [q]) s.notNotElim
    (fun h => (h s.notPlain).elim) (fun h => (by decide : (0 : Nat) ≠ 15) (s.notPlain.symm.trans h) |>.elim)

theorem convertsTrue {G : Context} (bs : BoolColumns G) (s : DeltaReads G) :
    Core.DefEq G.1 G.2 q (apps (.const 159 []) [right,q]) true := by
  apply baseFull
  refine .defeq_symm _ _ true true (baseFull (.defeq_red _ _ _ true true false (reduces bs s true)
    (fun h => nomatch h) (fun _ => rfl) ?_ ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inr rfl⟩
  exact fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial

end VLean.TermAdmission.NatReflectsReduction
