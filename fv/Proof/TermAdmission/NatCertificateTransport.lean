import ConLeche.Verify.DivModInv
import ConLeche.Verify.EnvExt

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche ConLeche.Verify

private theorem certificateApplicationResolves {E : Env} {proof : Expr} {hs : List Expr}
    (nat : Res E (.const natName [])) (body : Res E proof)
    (hyps : ∀ h ∈ hs, Res E h) : Res E (divModCertApplied proof hs) := by
  rcases hs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
  all_goals simp_all [Res,divModCertApplied,Expr.constsResolve]

/-- A certificate checked in a closed canonical slice checks in every
extension retaining its stored definitions, recursors and projection tables. -/
theorem checkDivModCerts_extend {E F : Env} (ext : EnvExt E F)
    (nat : Res E (.const natName [])) {c : Name} {value : Expr}
    {ss : List (List Expr × Expr)} {ps : List Expr}
    (checked : checkDivModCerts (pureOps .verified) E c value ss ps = .ok true) :
    checkDivModCerts (pureOps .verified) F c value ss ps = .ok true := by
  have move {t : Expr} (h : Res E t) : Res F t :=
    Expr.constsResolve_of_find (fun n hn => by
      obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hn
      exact Option.isSome_iff_exists.mpr ⟨ci,ext.find n ci loc⟩) h
  have K := knot_ext .verified ext false
  have runs := checkDivModCerts_inv checked
  clear checked
  induction runs with
  | nil => rfl
  | @cons st proof srest prest head tail ih =>
    obtain ⟨hyps,eq⟩ := st
    obtain ⟨guard,tp,inf,de⟩ := head
    simp only [divModCertGuard,Bool.and_eq_true,List.all_eq_true] at guard
    rcases guard with ⟨⟨⟨⟨⟨bv,fv⟩,lv⟩,proofRef⟩,hypsRef⟩,eqRef⟩
    have hg : divModCertGuard F c value hyps eq proof = true := by
      simp only [divModCertGuard,Bool.and_eq_true,List.all_eq_true]
      exact ⟨⟨⟨⟨⟨bv,fv⟩,lv⟩,move proofRef⟩,fun h hm => move (hypsRef h hm)⟩,move eqRef⟩
    have applied := certificateApplicationResolves nat proofRef hypsRef
    have infRel := K.infer 4 applied
    have tpRes : Res E tp := infRel.2 tp inf
    have infF : inferTypeCore .verified false F 4
        (divModCertApplied (Expr.substConstAll c value proof) (hyps.map (Expr.substConst0 c value))) = .ok tp :=
      infRel.1.trans inf
    have deF : isDefEqCore .verified false F 4 tp (Expr.substConst0 c value eq) = .ok true :=
      (K.defeq 4 tpRes eqRef).1.trans de
    simp only [checkDivModCerts,pureOps_inferType,pureOps_isDefEq,hg,ite_true,infF,deF,Bind.bind,Except.bind]
    exact ih

end VLean.TermAdmission
