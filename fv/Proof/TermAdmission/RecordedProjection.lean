/- Inference of the first PProd field at the instantiated levels.
   The same projection cursor also justifies checking the term. -/
import Proof.TermAdmission.StringWitnessListBelowAt

set_option autoImplicit false
namespace VLean.TermAdmission.RecordedProjection
open Core Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
open StringListBelowAt (ProdSlots prodL pLevels)

theorem inferFirstField {G : Context} (s : ProdSlots G) (l1 l2 m1 m : Level) (h1 : LMaxS (.succ .zero) l1 m1)
    (h2 : LMaxS m1 l2 m) (hz : m.isZero = false) {e type a b : Expr}
    (checked : Core.Infer G.1 G.2 e type) (red : type = prodL l1 l2 a b ∨ Core.Red G.1 G.2 type (prodL l1 l2 a b))
    (ce : e.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Infer G.1 G.2 (.proj 7 0 e) a := by
  let family := prodL l1 l2 a b
  have hf : Core.Infer G.1 G.2 (.const 7 [l1,l2]) (.pi (.sort l1) (.pi (.sort l2) (.sort m))) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.prodTy (pLevels l1 l2 m1 m h1 h2) ⟨rfl,rfl⟩)
  have ha := appInfer (Γ := G) (x := a) (B := .pi (.sort l2) (.sort m)) hf ca (by simp [Expr.lbr])
    ⟨by simp [Expr.lbr,ca],rfl⟩
  have inf : Core.Infer G.1 G.2 family (.sort m) :=
    appInfer (Γ := G) (x := b) (B := .sort m) ha cb (by simp [Expr.lbr])
      ⟨by simp [Expr.lbr,ca,cb],rfl⟩
  refine Recursive.deriveFull (.core (.infer_proj _ _ _ _ ?_ ⟨ce,ca⟩))
  refine ⟨type,family,StructuralShape.pprodCtor 7,StringWitnessListBrecOn.mkShift l1 l2,8,2,0,0,[l1,l2],
    [a,b],[],[],s.univs.symm,by decide,s.parent,IotaWitness.spine 7 [l1,l2] [a,b],
    rfl,StringWitnessListBrecOn.mkShiftLevels l1 l2,checked,red,s.ind,s.fields,s.mkTy,?_,
    rfl,StructuralShape.pprodFormer,0,2,.max (.max (.succ .zero) (.param 0)) (.param 1),s.prodTy,
    .inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data a (.pi b family)
  · exact ⟨_,m,inf,.inl rfl,hz⟩
  · have c₂ : (Expr.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))).lbr ≤ 1 := by
      simp [prodL,apps,Expr.lbr,ca]
    have c₁ : arrayLbr [a] = 0 := by simp [arrayLbr,ca]
    have c₃ : arrayLbr [b] = 0 := by simp [arrayLbr,cb]
    refine .proj_cursor_param [a] b (.sort l2)
      (.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))) _ ?_ (by simp) ?_
    · exact .proj_cursor_param [] a (.sort l1) _ _ .proj_cursor_nil (by simp)
        (plugCorrect [a] c₁ _ 0 (by change (Expr.pi (.sort l2) (.pi (.bvar 1) (.pi (.bvar 1) (prodL l1 l2 (.bvar 3) (.bvar 2))))).lbr ≤ 1; simp [prodL,apps,Expr.lbr]))
    · have h := plugCorrect [b] c₃ (.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))) 0 c₂
      rw [show plug [b] 0 (.pi a (.pi (.bvar 1) (prodL l1 l2 a (.bvar 2)))) =
          .pi a (.pi b (prodL l1 l2 a b)) by
        have h₀ : plug [b] 0 a = a := by
          exact NatAddGo.plugClosed [b] ca 0
        have h₁ : plug [b] 2 a = a := by
          exact NatAddGo.plugClosed [b] ca 2
        simp [plug,prodL,apps,h₀,h₁]] at h
      exact h

end VLean.TermAdmission.RecordedProjection
