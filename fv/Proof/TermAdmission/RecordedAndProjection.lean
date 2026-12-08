/- The two proof fields of the exported And structure. The projection
   guard checks the opened domains at their actual sort, Prop. -/
import Proof.TermAdmission.NatWitnessAnd

set_option autoImplicit false
namespace VLean.TermAdmission.RecordedAndProjection
open Core Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
open NatWitnessAnd (a b atAB formerType ctorType)

structure Slots (G : Context) : Prop where
  former : G.1.constType 334 0 formerType 0
  ctor : G.1.constType 335 0 ctorType 0
  count : G.2.universeCount 334 = 0
  parent : G.2.ctorOf 335 334 0
  ind : G.2.indData 334 2 0 1 0
  fields : G.2.ctorData 335 2 2 0

private abbrev P : Expr := .sort .zero
private abbrev afterA : Expr := Example.plug [a] 0
  (.pi P (.pi (.bvar 1) (.pi (.bvar 1) (.app (.app (.const 334 []) (.bvar 3)) (.bvar 2)))))
private abbrev tail : Expr := .pi a (.pi b atAB)
private abbrev whenA : Expr := .pi b atAB

variable {G : Context}

private theorem sortA : ProjectionRows.SortFlag (Infer G.1 G.2) (Red G.1 G.2) a true :=
  ⟨P,.zero,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,rfl⟩
private theorem sortB : ProjectionRows.SortFlag (Infer G.1 G.2) (Red G.1 G.2) b true :=
  ⟨P,.zero,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,rfl⟩

private theorem guard (i : Nat) (small : i ≤ 1) :
    ProjectionGuard (Infer G.1 G.2) (Red G.1 G.2) ctorType [] 2 i := by
  refine ⟨ctorType,.linst_skip _ _ rfl rfl,?_⟩
  intro j hj
  have two : j = 0 ∨ j = 1 := by omega
  rcases two with rfl | rfl
  · exact ⟨a,.pi b atAB,.bind _ _ _ _ afterA _
      (plugCorrect [a] rfl _ 0 (by decide)) (.bind _ _ _ _ tail _
        (plugCorrect [b] rfl _ 0 (by decide)) (.done _ _)),fun _ => sortA⟩
  · exact ⟨b,atAB,.bind _ _ _ _ afterA _
      (plugCorrect [a] rfl _ 0 (by decide)) (.bind _ _ _ _ tail _
        (plugCorrect [b] rfl _ 0 (by decide)) (.bind _ _ _ _ whenA _
          (plugCorrect [.fvar 2 a] rfl _ 0 (by decide)) (.done _ _))),fun _ => sortB⟩

private theorem cursor (x : Expr) :
    ProjectionRows.Cursor (Infer G.1 G.2) (Red G.1 G.2) 334 x 2 true ctorType [a,b] tail :=
  .proj_cursor_param [a] b _ _ _ (.proj_cursor_param [] a _ _ _ .proj_cursor_nil (by decide)
    (plugCorrect [a] rfl _ 0 (by decide))) (by decide) (plugCorrect [b] rfl _ 0 (by decide))

private theorem sortAnd (s : Slots G) :
    ProjectionRows.SortFlag (Infer G.1 G.2) (Red G.1 G.2) atAB true :=
  ⟨P,.zero,baseFull (.infer_check _ _ (NatWitnessAnd.typeAtAB s.former) ⟨rfl,rfl⟩),.inl rfl,rfl⟩

theorem left (s : Slots G) {x : Expr} (checked : Check G.1 G.2 x atAB) (cx : x.lbr = 0) :
    Check G.1 G.2 (.proj 334 0 x) a := by
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨cx,rfl⟩))
  exact ⟨atAB,atAB,ctorType,ctorType,335,2,0,0,[],[a,b],[],[],s.count.symm,by decide,s.parent,
    IotaWitness.spine 334 [] [a,b],rfl,.linsts_skip _ _ rfl rfl,checked,.inl rfl,s.ind,s.fields,s.ctor,
    .proj_result_proof _ _ (sortAnd s) (cursor x) sortA,
    rfl,formerType,0,2,.zero,s.former,.inr (guard 0 (by decide))⟩

theorem right (s : Slots G) {x : Expr} (checked : Check G.1 G.2 x atAB) (cx : x.lbr = 0) :
    Check G.1 G.2 (.proj 334 1 x) b := by
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨cx,rfl⟩))
  refine ⟨atAB,atAB,ctorType,ctorType,335,2,0,0,[],[a,b],[],[.proj 334 0 x],s.count.symm,
    by decide,s.parent,IotaWitness.spine 334 [] [a,b],rfl,.linsts_skip _ _ rfl rfl,checked,
    .inl rfl,s.ind,s.fields,s.ctor,.proj_result_proof b atAB (sortAnd s) ?_ sortB,
    rfl,formerType,0,2,.zero,s.former,.inr (guard 1 (by decide))⟩
  refine .proj_cursor_proof [a,b] a (.pi b atAB) _ (cursor x) (by decide) rfl sortA ?_
  exact plugCorrect [.proj 334 0 x] (by simp [arrayLbr,Expr.lbr,cx]) _ 0 (by change (b.pi atAB).lbr ≤ 1; decide)

end VLean.TermAdmission.RecordedAndProjection
