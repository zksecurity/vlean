/- The first PProd field at universe one, for any closed pair of
   actual type arguments. This is the projection needed by division's
   structurally compiled course-of-values helper. -/
import Proof.TermAdmission.NatAddWitnessHelper
import Proof.TermAdmission.NatAddWitnessGo

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.WitnessPProd
open Core Core.Admission Core.Families CoreSoundness
open Core.Families.Example
open Core.Families.Example.Natural (L)
open Core.Recursive (baseFull)
open CoreSoundness.IotaWitness (spine)

def prod (a b : Expr) := Expr.app (.app (.const 7 [L,L]) a) b

structure Slots (G : Context) : Prop where
  prodTy : G.1.constType 7 2 StructuralShape.pprodFormer 0
  mkTy : G.1.constType 8 2 (StructuralShape.pprodCtor 7) 0
  univs : G.2.universeCount 7 = 2
  parent : G.2.ctorOf 8 7 0
  fields : G.2.ctorData 8 2 2 0
  ind : G.2.indData 7 2 0 1 0

private theorem lfirst : LInstLS (.param 0) [L,L] L :=
  .linstls_param _ _ _ (.lget_prev [L] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
private theorem lsecond : LInstLS (.param 1) [L,L] L := .linstls_param _ _ _ (.lget_last [L] _ _ rfl)

private theorem prodLevels : LInstS StructuralShape.pprodFormer [L,L]
    (.pi (.sort L) (.pi (.sort L) (.sort L))) := by
  have res : LInstLS (.max (.max L (.param 0)) (.param 1)) [L,L] L :=
    .linstls_max _ _ _ _ _ _ (by decide)
      (.linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl) lfirst (.lmax_same _))
      lsecond (.lmax_same _)
  exact .linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl lfirst)
    (.linsts_pi _ _ _ _ _ rfl (.linsts_sort _ _ _ rfl lsecond) (.linsts_sort _ _ _ rfl res))

private def mkShifted := Expr.pi (.sort L) (.pi (.sort L)
  (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2)))))

private theorem mkLevels : LInstS (StructuralShape.pprodCtor 7) [L,L] mkShifted := by
  unfold StructuralShape.pprodCtor mkShifted prod
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linsts_sort _ _ _ rfl lfirst
  | exact .linsts_sort _ _ _ rfl lsecond
  | exact .linsts_const _ _ _ _ rfl
      (.linstas_snoc [_] [_] _ _ _ (.linstas_snoc [] [] _ _ _ (.linstas_nil _) lfirst) lsecond)
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl

theorem firstField {G : Context} (s : Slots G) {e type a b : Expr}
    (checked : Core.Check G.1 G.2 e type) (red : type = prod a b ∨ Core.Red G.1 G.2 type (prod a b))
    (ce : e.lbr = 0) (ca : a.lbr = 0) (cb : b.lbr = 0) :
    Core.Check G.1 G.2 (.proj 7 0 e) a := by
  let family := prod a b
  have hf : Core.Infer G.1 G.2 (.const 7 [L,L]) (.pi (.sort L) (.pi (.sort L) (.sort L))) :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl s.prodTy prodLevels ⟨rfl,rfl⟩)
  have ha := appInfer (Γ := G) (x := a) (B := .pi (.sort L) (.sort L)) hf ca (by decide)
    ⟨by simp [Expr.lbr,ca],rfl⟩
  have inf : Core.Infer G.1 G.2 family (.sort L) :=
    appInfer (Γ := G) (x := b) (B := .sort L) ha cb (by decide)
      ⟨by simp [Expr.lbr,ca,cb],rfl⟩
  refine Recursive.deriveFull (.core (.check_proj _ _ _ _ ?_ ⟨ce,ca⟩))
  refine ⟨type,family,StructuralShape.pprodCtor 7,mkShifted,8,2,0,0,[L,L],
    [a,b],[],[],s.univs.symm,by decide,s.parent,spine 7 [L,L] [a,b],
    rfl,mkLevels,checked,red,s.ind,s.fields,s.mkTy,?_,
    rfl,StructuralShape.pprodFormer,0,2,.max (.max L (.param 0)) (.param 1),s.prodTy,
    .inl ⟨.pi_tail_step _ _ _ _ (.pi_tail_step _ _ _ _ (.pi_tail_nil _)),rfl⟩⟩
  apply ProjectionRows.Result.proj_result_data a (.pi b family)
  · exact ⟨_,L,inf,.inl rfl,rfl⟩
  · have c₂ : (Expr.pi a (.pi (.bvar 1) (prod a (.bvar 2)))).lbr ≤ 1 := by
      simp [prod,Expr.lbr,ca]
    have c₁ : arrayLbr [a] = 0 := by simp [arrayLbr,ca]
    have c₃ : arrayLbr [b] = 0 := by simp [arrayLbr,cb]
    refine .proj_cursor_param [a] b (.sort L)
      (.pi a (.pi (.bvar 1) (prod a (.bvar 2)))) _ ?_ (by simp) ?_
    · exact .proj_cursor_param [] a (.sort L) _ _ .proj_cursor_nil (by simp)
        (plugCorrect [a] c₁ _ 0 (by change (Expr.pi (.sort L) (.pi (.bvar 1) (.pi (.bvar 1) (prod (.bvar 3) (.bvar 2))))).lbr ≤ 1; decide))
    · have h := plugCorrect [b] c₃ (.pi a (.pi (.bvar 1) (prod a (.bvar 2)))) 0 c₂
      rw [show plug [b] 0 (.pi a (.pi (.bvar 1) (prod a (.bvar 2)))) =
          .pi a (.pi b (prod a b)) by
        have h₀ : plug [b] 0 a = a := by
          exact NatAddGo.plugClosed [b] ca 0
        have h₁ : plug [b] 2 a = a := by
          exact NatAddGo.plugClosed [b] ca 2
        simp [plug,prod,h₀,h₁]] at h
      exact h

end VLean.TermAdmission.WitnessPProd
