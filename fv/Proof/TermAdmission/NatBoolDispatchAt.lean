/- The two Bool iota rows at an arbitrary motive universe. -/
import Proof.TermAdmission.NatReflectsReduction

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VLean.TermAdmission.NatBoolDispatchAt
open Core Core.Admission Core.Families
open CoreSoundness.IotaWitness (spine)
open BoolWitness (choice left right rhs recTy)
open NatReflectsReduction (BoolColumns branch)

private abbrev one : Level := .succ .zero
private def index (b : Bool) : Nat := if b then 17 else 16
private def ordinal (b : Bool) : Nat := if b then 1 else 0
def shiftedAt (u : Level) (i : Nat) : Expr :=
  .lam (.pi choice (.sort u)) (.lam (.app (.bvar 0) left) (.lam (.app (.bvar 1) right) (.bvar i)))

private theorem rhsLevels (u : Level) (i : Nat) : LInstS (rhs i) [u] (shiftedAt u i) :=
  .linsts_lam _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
    (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))))
    (.linsts_skip _ _ rfl rfl)

theorem dispatchReduced {G : Context} (s : BoolColumns G) (u : Level) (b : Bool) {f l r major : Expr}
    (step : major = NatReflectsReduction.isTrue b ∨ Core.Red G.1 G.2 major (NatReflectsReduction.isTrue b))
    (cm : major.lbr = 0) (cf : f.lbr = 0) (cl : l.lbr = 0) (cr : r.lbr = 0) :
    Core.Red G.1 G.2 (apps (.const 18 [u]) [f,l,r,major]) (apps (shiftedAt u (branch b)) [f,l,r]) := by
  let row : RecursorRows.Row :=
    ⟨18,index b,0,ordinal b,[u],[],[f,l,r],[],[],major,NatReflectsReduction.isTrue b,[],[],rhs (branch b),shiftedAt u (branch b)⟩
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ row
  · exact ⟨s.kindR,s.arity.symm,spine 18 [u] [f,l,r,major],s.data⟩
  · exact step
  · exact ⟨s.kindB b,s.privR,s.privB b,s.privRhs b⟩
  · exact fun h => (s.natClass b h).elim
  · cases b <;> exact spine _ [] []
  · exact ⟨by cases b <;> rfl,by cases b <;> rfl,by change exprLpb (rhs (branch b)) ≤ G.2.universeCount 18; rw [s.arity]; cases b <;> decide,
      s.item b,rhsLevels u _,rfl⟩
  · left
    refine ⟨15,ordinal b,0,0,0,0,recTy,.app (.bvar 3) (.bvar 0),.sort one,one,
      s.parent b,s.fields b,s.recursor,?_,s.former,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · cases b <;> exact ⟨by simp [apps,Expr.lbr,NatReflectsReduction.isTrue,left,right,cf,cl,cr,cm],
      by simp [apps,Expr.lbr,shiftedAt,branch,choice,left,right,cf,cl,cr,cm]⟩

end VLean.TermAdmission.NatBoolDispatchAt
