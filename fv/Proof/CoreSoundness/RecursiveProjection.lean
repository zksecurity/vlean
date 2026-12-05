import Proof.CoreSoundness.ErasedRows
import Spec.Rules.JudgmentRules
import Proof.CoreSoundness.ProjectionTyping
import Proof.CoreSoundness.ProjectionReduction

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)
open ConLeche.Model ConLeche.Model.Rules

private theorem typeRestriction {s : Environment} {ds : ProjectionRows.Declarations}
    {check infer red : Expr → Expr → Prop} {c i : Nat} {x out : Expr}
    (row : ProjectionType s ds check infer red c i x out) :
    ProjectionRows.TypeRowWith (fun _ _ _ _ _ _ => True) s ds check infer red c i x out := by
  obtain ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,ar,ix,ord,sp,len,sub,xt,step,ind,cd,kty,res,_⟩ := row
  exact ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,ar,ix,ord,sp,len,sub,xt,step,ind,cd,kty,res,trivial⟩

private theorem fieldRestriction {ds : ProjectionRows.Declarations} {c i : Nat} {e out : Expr}
    (row : CheckedField ds c i e out) :
    ProjectionRows.FieldRowWith (fun _ _ _ _ _ _ => True) ds c i e out := by
  obtain ⟨k,np,nf,j,q,us,args,cd,idx,ord,sp,get,_⟩ := row
  exact ⟨k,np,nf,j,q,us,args,cd,idx,ord,sp,get,trivial⟩

theorem baseRestriction {s : Environment} {inputs : Fact → Prop} {f : Fact}
    (row : BaseRow s basePremises inputs f) : BaseRow s Core.Recursive.transcribedBase inputs f := by
  cases row
  case red_beta => apply BaseRow.red_beta <;> first | assumption | trivial
  case red_zeta => apply BaseRow.red_zeta <;> first | assumption | trivial
  case red_delta => apply BaseRow.red_delta <;> first | assumption | trivial
  case red_app => apply BaseRow.red_app <;> first | assumption | trivial
  case red_trans => apply BaseRow.red_trans <;> first | assumption | trivial
  case red_nat_zero => apply BaseRow.red_nat_zero <;> first | assumption | trivial
  case red_nat_succ => apply BaseRow.red_nat_succ <;> first | assumption | trivial
  case red_nat_succ_lit => apply BaseRow.red_nat_succ_lit <;> first | assumption | trivial
  case red_nat_add => apply BaseRow.red_nat_add <;> first | assumption | trivial
  case red_nat_sub => apply BaseRow.red_nat_sub <;> first | assumption | trivial
  case red_nat_sub_trunc => apply BaseRow.red_nat_sub_trunc <;> first | assumption | trivial
  case red_nat_beq_true => apply BaseRow.red_nat_beq_true <;> first | assumption | trivial
  case red_nat_beq_less => apply BaseRow.red_nat_beq_less <;> first | assumption | trivial
  case red_nat_beq_greater => apply BaseRow.red_nat_beq_greater <;> first | assumption | trivial
  case red_nat_ble_true => apply BaseRow.red_nat_ble_true <;> first | assumption | trivial
  case red_nat_ble_false => apply BaseRow.red_nat_ble_false <;> first | assumption | trivial
  case red_nat_mul => apply BaseRow.red_nat_mul <;> first | assumption | trivial
  case red_nat_div_zero => apply BaseRow.red_nat_div_zero <;> first | assumption | trivial
  case red_nat_mod_zero => apply BaseRow.red_nat_mod_zero <;> first | assumption | trivial
  case red_nat_div => apply BaseRow.red_nat_div <;> first | assumption | trivial
  case red_nat_mod => apply BaseRow.red_nat_mod <;> first | assumption | trivial
  case red_nat_gcd_left => apply BaseRow.red_nat_gcd_left <;> first | assumption | trivial
  case red_nat_gcd_right => apply BaseRow.red_nat_gcd_right <;> first | assumption | trivial
  case red_nat_land => apply BaseRow.red_nat_land <;> first | assumption | trivial
  case red_nat_lor => apply BaseRow.red_nat_lor <;> first | assumption | trivial
  case red_nat_xor => apply BaseRow.red_nat_xor <;> first | assumption | trivial
  case red_nat_pow => apply BaseRow.red_nat_pow <;> first | assumption | trivial
  case red_nat_pow_base => apply BaseRow.red_nat_pow_base <;> first | assumption | trivial
  case red_nat_shift_left_zero => apply BaseRow.red_nat_shift_left_zero <;> first | assumption | trivial
  case red_nat_shift_right_zero => apply BaseRow.red_nat_shift_right_zero <;> first | assumption | trivial
  case red_nat_shift_left => apply BaseRow.red_nat_shift_left <;> first | assumption | trivial
  case red_nat_shift_right => apply BaseRow.red_nat_shift_right <;> first | assumption | trivial
  case red_delta_nat_left => apply BaseRow.red_delta_nat_left <;> first | assumption | trivial
  case red_delta_nat_right => apply BaseRow.red_delta_nat_right <;> first | assumption | trivial
  case stuck_fvar => apply BaseRow.stuck_fvar <;> first | assumption | trivial
  case stuck_const => apply BaseRow.stuck_const <;> first | assumption | trivial
  case stuck_proj => apply BaseRow.stuck_proj <;> first | assumption | trivial
  case stuck_quot => apply BaseRow.stuck_quot <;> first | assumption | trivial
  case stuck_succ => apply BaseRow.stuck_succ <;> first | assumption | trivial
  case normal_shape => apply BaseRow.normal_shape <;> first | assumption | trivial
  case normal_stuck => apply BaseRow.normal_stuck <;> first | assumption | trivial
  case normal_proj => apply BaseRow.normal_proj <;> first | assumption | trivial
  case normal_partial_rec => apply BaseRow.normal_partial_rec <;> first | assumption | trivial
  case normal_partial_quot => apply BaseRow.normal_partial_quot <;> first | assumption | trivial
  case nat_safe_red => apply BaseRow.nat_safe_red <;> first | assumption | trivial
  case nat_safe_stuck => apply BaseRow.nat_safe_stuck <;> first | assumption | trivial
  case check_string => apply BaseRow.check_string <;> first | assumption | trivial
  case check_nat => apply BaseRow.check_nat <;> first | assumption | trivial
  case check_fvar => apply BaseRow.check_fvar <;> first | assumption | trivial
  case check_sort => apply BaseRow.check_sort <;> first | assumption | trivial
  case check_const => apply BaseRow.check_const <;> first | assumption | trivial
  case check_app => apply BaseRow.check_app <;> first | assumption | trivial
  case check_app_open => apply BaseRow.check_app_open <;> first | assumption | trivial
  case check_lam => apply BaseRow.check_lam <;> first | assumption | trivial
  case check_pi => apply BaseRow.check_pi <;> first | assumption | trivial
  case check_let => apply BaseRow.check_let <;> first | assumption | trivial
  case infer_string => apply BaseRow.infer_string <;> first | assumption | trivial
  case infer_nat => apply BaseRow.infer_nat <;> first | assumption | trivial
  case infer_fvar => apply BaseRow.infer_fvar <;> first | assumption | trivial
  case infer_sort => apply BaseRow.infer_sort <;> first | assumption | trivial
  case infer_const => apply BaseRow.infer_const <;> first | assumption | trivial
  case infer_app => apply BaseRow.infer_app <;> first | assumption | trivial
  case infer_lam => apply BaseRow.infer_lam <;> first | assumption | trivial
  case infer_pi => apply BaseRow.infer_pi <;> first | assumption | trivial
  case infer_let => apply BaseRow.infer_let <;> first | assumption | trivial
  case infer_check => apply BaseRow.infer_check <;> first | assumption | trivial
  case defeq_delta_nat => apply BaseRow.defeq_delta_nat <;> first | assumption | trivial
  case defeq_proj => apply BaseRow.defeq_proj <;> first | assumption | trivial
  case defeq_string => apply BaseRow.defeq_string <;> first | assumption | trivial
  case defeq_symm => apply BaseRow.defeq_symm <;> first | assumption | trivial
  case defeq_red => apply BaseRow.defeq_red <;> first | assumption | trivial
  case defeq_red_ev => apply BaseRow.defeq_red_ev <;> first | assumption | trivial
  case defeq_app => apply BaseRow.defeq_app <;> first | assumption | trivial
  case defeq_app_ev => apply BaseRow.defeq_app_ev <;> first | assumption | trivial
  case defeq_lam => apply BaseRow.defeq_lam <;> first | assumption | trivial
  case defeq_pi => apply BaseRow.defeq_pi <;> first | assumption | trivial
  case defeq_sort => apply BaseRow.defeq_sort <;> first | assumption | trivial
  case defeq_const => apply BaseRow.defeq_const <;> first | assumption | trivial
  case defeq_eta => apply BaseRow.defeq_eta <;> first | assumption | trivial
  case defeq_irrel => apply BaseRow.defeq_irrel <;> first | assumption | trivial
  case string_expand => apply BaseRow.string_expand <;> first | assumption | trivial

theorem restrictRow {s : Environment} {ds : ProjectionRows.Declarations} {f : Fact}
    {inputs : Fact → Prop} (row : CoreRow s ds inputs f) : Core.Erased.CoreRow s ds inputs f := by
  cases row with
  | base r => exact .base (baseRestriction r)
  | structureEq r =>
    cases r with
    | defeq_struct => apply Core.Recursive.RowWith.structureEq; apply StructureRows.EqualityWith.defeq_struct <;> first | assumption | trivial
    | defeq_unit => apply Core.Recursive.RowWith.structureEq; apply StructureRows.EqualityWith.defeq_unit <;> first | assumption | trivial
  | reduce r =>
    cases r with
    | red_proj =>
      apply Core.Recursive.RowWith.reduce
      apply ProjectionRows.ReductionWith.red_proj <;> first | assumption | (apply fieldRestriction; assumption)
    | red_proj_string =>
      apply Core.Recursive.RowWith.reduce
      apply ProjectionRows.ReductionWith.red_proj_string <;> first | assumption | (apply fieldRestriction; assumption)
  | check_proj c i x out row cl => exact .check_proj c i x out (typeRestriction row) cl
  | infer_proj c i x out row cl => exact .infer_proj c i x out (typeRestriction row) cl

theorem restriction {s : Environment} {ds : ProjectionRows.Declarations} {f : Fact}
    (h : CoreTree s ds f) : Core.Erased.CoreTree s ds f := by
  induction h with
  | step inputs row premises ih =>
    exact Derivation.step inputs (restrictRow row) ih

abbrev ScopeResult (e t : Expr) := ∀ P : Nat → Prop, Scoped P e → Scoped P t

private theorem cursorScope {infer red : Expr → Expr → Prop} {c np : Nat} {x t o : Expr}
    {prop : Bool} {args : List Expr} {P : Nat → Prop}
    (h : ProjectionRows.Cursor infer red c x np prop t args o)
    (start : Scoped P t) (arguments : ∀ a ∈ args, Scoped P a) : Scoped P o := by
  induction h with
  | proj_cursor_nil => exact start
  | proj_cursor_param p arg a b o prev param op ih
  | proj_cursor_field p a b o prev field independent op ih
  | proj_cursor_proof p a b o prev field prop domain op ih =>
    apply substScope op _ (ih (fun a ha => arguments a (List.mem_append_left _ ha))).2
    simpa using arguments _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem projectionTypeScope {s : Environment} {ds : ProjectionRows.Declarations}
    {check infer red : Expr → Expr → Prop} {c i : Nat} {x out : Expr}
    (row : ProjectionType s ds check infer red c i x out)
    (typing : ∀ a t, check a t → ScopeResult a t) (reduction : ∀ a t, red a t → ScopeResult a t) :
    ScopeResult (.proj c i x) out := by
  intro P sx
  obtain ⟨ty,f,kt,shift,ft,k,nf,q,rf,p,count,us,ps,fs,u,arity,idx,ord,sp,len,sub,xt,step,ind,
    cd,kty,result,_⟩ := projectionView.mp row
  have sf : Scoped P f := step.elim (fun h => h ▸ typing _ _ xt P sx) (fun h => reduction _ _ h P (typing _ _ xt P sx))
  have start : Scoped P shift := closedScope _ (universeClosed sub)
  have process {flag : Bool} {o : Expr} (cur : ProjectionRows.Cursor infer red c x ps.length flag shift (ps ++ fs) o) :
      Scoped P o := by
    apply cursorScope cur start
    intro a ha
    rcases List.mem_append.mp ha with param | field
    · exact StructureProof.spineScope sp sf param
    · have onlyFields {args : List Expr} {res : Expr} (h : ProjectionRows.Cursor infer red c x ps.length flag shift args res) :
          ∀ v ∈ args.drop ps.length, ∃ j, v = .proj c j x := by
        induction h with
        | proj_cursor_nil => simp
        | proj_cursor_param p arg a b out prev small =>
          rw [List.drop_of_length_le (by simp; omega)]; simp
        | proj_cursor_field p a b out prev bound indep op ih | proj_cursor_proof p a b out prev bound prop dom op ih =>
          rw [List.drop_append_of_le_length bound]
          intro v hv
          rcases List.mem_append.mp hv with prior | last
          · exact ih _ prior
          · exact ⟨_,List.mem_singleton.mp last⟩
      obtain ⟨_,rfl⟩ := onlyFields cur a (by simpa using field)
      exact sx
  cases result with
  | proj_result_proof b _ cur _ => exact (process cur).1
  | proj_result_data b _ cur => exact (process cur).1

end VLean.Core.Recursive
