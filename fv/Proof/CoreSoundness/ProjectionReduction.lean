import Proof.CoreSoundness.RowViews
import Proof.CoreSoundness.FamilyInduction
import Proof.CoreSoundness.Agreements.Projection
import Proof.CoreSoundness.TypingKit
import Proof.CoreSoundness.Strings
import ConLeche.Model.Rules.RedSoundLit
import ConLeche.Model.Rules.CertsSound
import ConLeche.Verify.Rules.RedBridge

set_option autoImplicit false
namespace VLean.CoreSoundness.ProjectionProof
open VLean.Core ConLeche.Sem ConLeche.Model ConLeche.Model.Rules
variable {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
variable {ds : ProjectionRows.Declarations} {φ : ConLeche.Name → Nat}

private theorem peel (k : Nat) (e : ConLeche.Expr) :
    (e.stripPis k).isSome = true → (e.peelPis k).isSome = true := by
  induction k generalizing e with
  | zero => simp [ConLeche.Expr.peelPis]
  | succ k ih => cases e <;> simp_all [ConLeche.Expr.stripPis,ConLeche.Expr.peelPis]

theorem field (m : EnvModel V env) (ag : ProjectionAgreement ds n env)
    (r : Nat → Nat) (d c i : Nat) (e out : Expr) (h : CheckedField ds c i e out) :
    RedSem m.M φ d (term n r (.proj c i e)) (term n r out) := by
  obtain ⟨k,np,nf,q,rf,us,args,data,hi,ctor,sp,get,ind,len,arity⟩ := fieldView.mp h
  obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := ag.tableLookup _ _ _ _ _ _ ind ctor data
  have bound : i < tbl.numFields := fEq ▸ hi
  have ent := ConLeche.Env.findProj?_of_table found bound
  obtain ⟨_,_,_,_,_,cv,T,decl,_,strip⟩ := m.laws.proj_ok.towerHead ent
  obtain ⟨head,arguments⟩ := spineAgreement n r _ _ _ sp
  have atIdx := lookupExpr get
  have outEq : (term n r e).getAppArgs.getD ((tbl.entry i).numParams + i) (.bvar 0) = term n r out := by
    change (term n r e).getAppArgs.getD (tbl.numParams + i) _ = _
    simp [arguments,pEq,List.getD_eq_getElem?_getD,List.getElem?_map,atIdx]
  rw [← outEq]
  refine Red.proj_sound m ent (us := us.map (level n)) ?_ bound ?_ ?_ decl ?_
  · simpa only [kEq,ConLeche.ProjTable.entry,term] using head
  · simpa [arguments,ConLeche.ProjTable.entry,pEq,fEq] using len
  · simpa [ConLeche.ProjTable.entry,uEq] using arity
  · apply teleArity_sound
    apply ConLeche.Rules.peelPis_isSome_instantiateLevelParams
    rw [arguments,List.length_map,len]
    apply peel
    simpa [ConLeche.ProjTable.entry,pEq,fEq] using strip

theorem sound (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds n env) (w : World) {e out : Expr} {kind : ProjectionRows.ReductionKind} (h : ProjectionReduction s ds kind e out) :
    RedSem m.M φ w.depth (term n w.index e) (term n w.index out) := by
  cases h with
  | red_proj c i x major out step row =>
    exact Red.trans_sound (Red.projArg_sound (redOr ag w step)) (field m pa _ _ _ _ _ _ row)
  | red_proj_string c i x ex major out str lit expand step row =>
    have exp : RedSem m.M φ w.depth (term n w.index (.strLit str)) (term n w.index ex) := by
      rw [expansionTerm ag _ expand]; exact Red.strLit_soundU.cond
    exact Red.trans_sound (Red.projArg_sound (Red.trans_sound (redOr ag w lit) (Red.trans_sound exp (redOr ag w step))))
      (field m pa _ _ _ _ _ _ row)

end VLean.CoreSoundness.ProjectionProof
