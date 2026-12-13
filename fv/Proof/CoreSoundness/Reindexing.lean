import Proof.CoreSoundness.ReindexTerm
import Proof.CoreSoundness.Scope

set_option autoImplicit false

namespace VLean.CoreSoundness
namespace Renaming

open VLean.Core
variable {s : Environment} {e t a b : Expr} {i d k : Nat} {xs : List Expr}
variable (r : Nat → Nat)

@[simp] theorem lbr (e : Expr) : (reindex r e).lbr = e.lbr := by
  induction e <;> simp_all [reindex, Expr.lbr]

@[simp] theorem arrayBound (xs : List Expr) : arrayLbr (xs.map (reindex r)) = arrayLbr xs := by
  induction xs <;> simp_all [arrayLbr]

theorem closed (e : Expr) (fv : e.fvb = 0) : reindex r e = e := by
  induction e <;> simp_all [reindex, Expr.fvb]

@[simp] theorem fvZero (e : Expr) : (reindex r e).fvb = 0 ↔ e.fvb = 0 := by
  induction e <;> simp_all [reindex, Expr.fvb]

theorem bound {P : Nat → Prop} (sc : Scoped P e) (h : ∀ i, P i → r i < d) :
    (reindex r e).fvb ≤ d := by
  induction e <;> simp_all [reindex, Expr.fvb, Scoped, Nat.max_le]
  case fvar i _ _ => exact h i sc.1

theorem under (w : World) (sc : Scoped w.available e) (fr : e.fvb ≤ d) :
    reindex (w.bind d).index e = reindex w.index e := by
  have within := scopedBound e sc fr
  clear fr sc
  induction e <;> simp_all [reindex, Scoped, World.bind, extend, Nat.ne_of_lt]

theorem get (h : Get xs i e) : Get (xs.map (reindex r)) i (reindex r e) := by
  induction h with
  | get_last p x idx len => simpa using Get.get_last (p.map (reindex r)) (reindex r x) idx (by simpa using len)
  | get_prev _ _ _ _ lt _ ih => simpa using Get.get_prev _ _ _ _ (by simpa using lt) ih

theorem inst {out : Expr} (h : Inst e xs k out) : Inst (reindex r e) (xs.map (reindex r)) k (reindex r out) := by
  induction h with
  | inst_var _ _ _ _ cl cut ins ent => exact .inst_var _ _ _ _ (by simpa using cl) cut (by simpa using ins) (get r ent)
  | inst_skip _ _ _ cl bd => exact .inst_skip _ _ _ (by simpa using cl) (by simpa using bd)
  | inst_app _ _ _ _ _ _ _ _ ih jh => exact .inst_app _ _ _ _ _ _ ih jh
  | inst_pi _ _ _ _ _ _ _ _ ih jh => exact .inst_pi _ _ _ _ _ _ ih jh
  | inst_lam _ _ _ _ _ _ _ _ ih jh => exact .inst_lam _ _ _ _ _ _ ih jh
  | inst_proj _ _ _ _ _ _ _ ih => exact .inst_proj _ _ _ _ _ _ ih
  | inst_let _ _ _ _ _ _ _ _ _ _ _ ih jh kh => exact .inst_let _ _ _ _ _ _ _ _ ih jh kh
  | inst_app_skip_fn _ _ _ _ _ bd _ ih => exact .inst_app_skip_fn _ _ _ _ _ (by simpa using bd) ih
  | inst_app_skip_arg _ _ _ _ _ _ bd ih => exact .inst_app_skip_arg _ _ _ _ _ ih (by simpa using bd)
  | inst_lam_skip_domain _ _ _ _ _ bd _ ih => exact .inst_lam_skip_domain _ _ _ _ _ (by simpa using bd) ih
  | inst_pi_skip_domain _ _ _ _ _ bd _ ih => exact .inst_pi_skip_domain _ _ _ _ _ (by simpa using bd) ih

theorem openInst (w : World) {o : Expr} (op : Inst b [.fvar d a] 0 o)
    (sb : Scoped w.available b) (sa : Scoped w.available a) (fb : b.fvb ≤ d) (fa : a.fvb ≤ d) :
    Inst (reindex w.index b) [.fvar w.depth (reindex w.index a)] 0 (reindex (w.bind d).index o) := by
  have h := inst (w.bind d).index op
  simp only [List.map_cons, List.map_nil, reindex, under w sb fb, under w sa fa] at h
  simpa [World.bind,extend] using h

theorem absUnder (w : World) {out : Expr} (h : Abs e [.fvar d a] d k out)
    (sc : Scoped (w.bind d).available e) :
    Abs (reindex (w.bind d).index e) [.fvar w.depth (reindex (w.bind d).index a)] w.depth k
      (reindex (w.bind d).index out) := by
  have ctx : AbstractionScope [.fvar w.depth (reindex (w.bind d).index a)] w.depth := .snoc [] _ _ (.nil _)
  generalize he : [Expr.fvar d a] = xs at h
  induction h with
  | abs_skip e _ d k _ bd =>
    apply Abs.abs_skip _ _ _ _ ctx
    have old := scopedBound e sc bd
    apply bound _ (P := fun i => (w.bind d).available i ∧ i < d)
    · clear ctx he
      induction e <;> simp_all [Scoped, Expr.fvb, Nat.max_le] <;> grind
    · rintro i ⟨av,lt⟩
      rcases av with ⟨av,_⟩ | rfl
      · simpa [World.bind,extend,Nat.ne_of_lt lt] using w.below i av
      · omega
  | abs_hit i j t xs d k _ ent =>
    rw [← he] at ent
    have got := get (w.bind d).index ent
    apply Abs.abs_hit _ _ _ _ _ _ ctx
    simpa [reindex, World.bind, extend] using got
  | abs_keep => exact .abs_keep _ _ _ _ _ ctx
  | abs_app _ _ _ _ _ _ _ _ _ _ ih jh => exact .abs_app _ _ _ _ _ _ _ ctx (ih sc.1 ctx he) (jh sc.2 ctx he)
  | abs_pi _ _ _ _ _ _ _ _ _ _ ih jh => exact .abs_pi _ _ _ _ _ _ _ ctx (ih sc.1 ctx he) (jh sc.2 ctx he)
  | abs_lam _ _ _ _ _ _ _ _ _ _ ih jh => exact .abs_lam _ _ _ _ _ _ _ ctx (ih sc.1 ctx he) (jh sc.2 ctx he)
  | abs_proj _ _ _ _ _ _ _ _ _ ih => exact .abs_proj _ _ _ _ _ _ _ ctx (ih sc ctx he)
  | abs_let _ _ _ _ _ _ _ _ _ _ _ _ _ ih jh kh =>
    exact .abs_let _ _ _ _ _ _ _ _ _ ctx (ih sc.1 ctx he) (jh sc.2.1 ctx he) (kh sc.2.2 ctx he)

theorem pair (h : closedPair e t) : closedPair (reindex r e) (reindex r t) := by
  simpa only [closedPair, lbr] using h

theorem output {strict mode : Bool} (h : DefEqOutput a b strict mode) :
    DefEqOutput (reindex r a) (reindex r b) strict mode := by
  simpa only [DefEqOutput, lbr] using h

private theorem readSteps {flags : Primitive.ReadFlags} {arg lit w : Expr}
    (h : ∀ b : Bool, flags.present b = true →
      Red s (reindex r (if b then lit else arg)) (reindex r w)) :
    flags.steps (Red s) (reindex r arg) (reindex r lit) (reindex r w) := by
  intro b on; cases b <;> exact h _ on

private theorem readSkips {flags : Primitive.ReadFlags} {arg lit w : Expr} (h : flags.skips arg lit w) :
    flags.skips (reindex r arg) (reindex r lit) (reindex r w) := by
  intro b off; cases b <;> exact congrArg (reindex r) (h _ off)

theorem spine (h : Spine e t xs) : Spine (reindex r e) (reindex r t) (xs.map (reindex r)) := by
  induction h with
  | spine_head e na =>
    apply Spine.spine_head
    cases e <;> simp_all [reindex]
  | spine_app _ _ _ _ _ ih => simpa [reindex] using Spine.spine_app _ _ _ _ ih

theorem shape (h : Shape s e) : Shape s (reindex r e) := by
  cases h with
  | shape_const c us args sp el bi un =>
    exact .shape_const _ _ _ _ (spine r sp) el (by simpa using bi) (by simpa using un)
  | shape_other head args sp ok =>
    apply Shape.shape_other _ _ _ (spine r sp)
    cases head <;> simp_all [reindex, otherHead]

mutual
theorem red (r : Nat → Nat) {e t : Expr} (h : Red s e t) : Red s (reindex r e) (reindex r t) := by
  match h with
  | .red_nat_add c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips sum cl =>
    exact .red_nat_add c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) sum (pair r cl)
  | .red_nat_sub c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips sum cl =>
    exact .red_nat_sub c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) sum (pair r cl)
  | .red_nat_sub_trunc c p t a b wa wb x y v gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero positive sum cl =>
    exact .red_nat_sub_trunc c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v gap bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) zero positive sum (pair r cl)
  | .red_nat_beq_true c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl same cl =>
    exact .red_nat_beq_true c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) resultSlot resultProvider resultTy boolAddress boolDecl same (pair r cl)
  | .red_nat_beq_less c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl =>
    exact .red_nat_beq_less c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum (pair r cl)
  | .red_nat_beq_greater c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl =>
    exact .red_nat_beq_greater c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum (pair r cl)
  | .red_nat_ble_true c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap sum cl =>
    exact .red_nat_ble_true c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) resultSlot resultProvider resultTy boolAddress boolDecl gap sum (pair r cl)
  | .red_nat_ble_false c p t a b wa wb x y address decl left right leftSteps leftSkips rightSteps rightSkips resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum cl =>
    exact .red_nat_ble_false c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) resultSlot resultProvider resultTy boolAddress boolDecl gap positive sum (pair r cl)
  | .red_nat_mul c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips product cl =>
    exact .red_nat_mul c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) product (pair r cl)
  | .red_nat_div_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl =>
    exact .red_nat_div_zero c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) zero result (pair r cl)
  | .red_nat_mod_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl =>
    exact .red_nat_mod_zero c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) zero result (pair r cl)
  | .red_nat_div c p t a b wa wb x y v q rem product gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips positive mul dividend divisor result cl =>
    exact .red_nat_div c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v q rem product gap bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) positive mul dividend divisor result (pair r cl)
  | .red_nat_mod c p t a b wa wb x y v q rem product gap bounded address decl left right leftSteps leftSkips rightSteps rightSkips positive mul dividend divisor result cl =>
    exact .red_nat_mod c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v q rem product gap bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) positive mul dividend divisor result (pair r cl)
  | .red_nat_gcd_left c p t a b wa wb x y v fx fy u w ua productB bounded address decl left right leftSteps leftSkips rightSteps rightSkips factorX factorY leftMultiple rightMultiple difference cl =>
    exact .red_nat_gcd_left c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v fx fy u w ua productB bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) factorX factorY leftMultiple rightMultiple difference (pair r cl)
  | .red_nat_gcd_right c p t a b wa wb x y v fx fy u w ua productB bounded address decl left right leftSteps leftSkips rightSteps rightSkips factorX factorY leftMultiple rightMultiple difference cl =>
    exact .red_nat_gcd_right c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v fx fy u w ua productB bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) factorX factorY leftMultiple rightMultiple difference (pair r cl)
  | .red_nat_land c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl =>
    exact .red_nat_land c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) logic (pair r cl)
  | .red_nat_lor c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl =>
    exact .red_nat_lor c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) logic (pair r cl)
  | .red_nat_xor c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips logic cl =>
    exact .red_nat_xor c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) logic (pair r cl)
  | .red_nat_pow c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips length high size power cl =>
    exact .red_nat_pow c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) length high size power (pair r cl)
  | .red_nat_pow_base c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips length high shortBase smallBase atZero atPositive cl =>
    exact .red_nat_pow_base c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) length high shortBase smallBase atZero atPositive (pair r cl)
  | .red_nat_shift_left_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips zero result cl =>
    exact .red_nat_shift_left_zero c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) zero result (pair r cl)
  | .red_nat_shift_right_zero c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips bl bh zero count high low cl =>
    exact .red_nat_shift_right_zero c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) bl bh zero count high low (pair r cl)
  | .red_nat_shift_left c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips q s length bits count words wordShift size fits shift cl =>
    exact .red_nat_shift_left c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) q s length bits count words wordShift size fits shift (pair r cl)
  | .red_nat_shift_right c p t a b wa wb x y v bounded address decl left right leftSteps leftSkips rightSteps rightSkips q s length bits count inside fits shift cl =>
    exact .red_nat_shift_right c p t (reindex r a) (reindex r b) (reindex r wa) (reindex r wb) x y v bounded address decl left right (readSteps r (fun b on => red r (leftSteps b on))) (readSkips r leftSkips) (readSteps r (fun b on => red r (rightSteps b on))) (readSkips r rightSkips) q s length bits count inside fits shift (pair r cl)
  | .red_delta_nat_left c p v t a b w neutral cls bin val decl op flag step same halt cl =>
    have fixed := closed r v (universeClosed op)
    exact (show Red s (Primitive.app₂ c (reindex r a) (reindex r b))
      (.app (.app (reindex r v) (reindex r a)) (reindex r b)) by
      rw [fixed]
      exact .red_delta_nat_left c p v t _ _ _ neutral cls bin val decl op flag
        (fun on => red r (step on)) (fun off => congrArg _ (same off)) (stuck r halt)
        (by simpa only [reindex,Primitive.app₂,fixed] using pair r cl))
  | .red_delta_nat_right c p v t a b w wa x neutral cls bin val decl op af aStep aSame lf lStep lSame
      bf bStep bSame halt cl =>
    have fixed := closed r v (universeClosed op)
    exact (show Red s (Primitive.app₂ c (reindex r a) (reindex r b))
      (.app (.app (reindex r v) (reindex r a)) (reindex r b)) by
      rw [fixed]
      exact .red_delta_nat_right c p v t _ _ _ (reindex r wa) x neutral cls bin val decl op
        af (fun on => red r (aStep on)) (fun off => congrArg _ (aSame off))
        lf (fun on => red r (lStep on)) (fun off => congrArg (reindex r) (lSame off))
        bf (fun on => red r (bStep on)) (fun off => congrArg _ (bSame off)) (stuck r halt)
        (by simpa only [reindex,Primitive.app₂,fixed] using pair r cl))
  | .red_nat_zero x c p t empty pin decl cl => exact .red_nat_zero x c p t empty pin decl cl
  | .red_nat_succ x pred one c p t bd len unit nz sum pin decl cl =>
    exact .red_nat_succ x pred one c p t bd len unit nz sum pin decl cl
  | .red_nat_succ_lit x pred one c p t a wa bd ap ha aeq lp hl leq len unit nz sum pin decl support cl =>
    exact .red_nat_succ_lit x pred one c p t _ (reindex r wa) bd ap (fun on => red r (ha on))
      (fun h => congrArg _ (aeq h)) lp (fun on => red r (hl on)) (fun h => congrArg (reindex r) (leq h))
      len unit nz sum pin decl support (pair r cl)
  | .red_beta _ _ _ _ op cl => exact .red_beta _ _ _ _ (inst r op) (pair r cl)
  | .red_zeta _ _ _ _ op cl => exact .red_zeta _ _ _ _ (inst r op) (pair r cl)
  | .red_delta _ _ _ _ _ _ _ len cls elim val typ op cl =>
    rw [closed r _ (universeClosed op)]
    exact .red_delta _ _ _ _ _ _ _ len cls elim val typ op cl
  | .red_app _ _ _ step cl => exact .red_app _ _ _ (red r step) (pair r cl)
  | .red_trans _ _ _ h₁ h₂ cl => exact .red_trans _ _ _ (red r h₁) (red r h₂) (pair r cl)

termination_by structural h

theorem stuck (r : Nat → Nat) {e : Expr} {v : Bool} (h : Stuck s e v) : Stuck s (reindex r e) v := by
  match h with
  | .stuck_succ c v w inner cl cls elim flag step same halt =>
    exact .stuck_succ _ _ _ _ (by simpa only [Expr.lbr,lbr] using cl) cls elim flag
      (fun on => red r (step on)) (fun off => congrArg _ (same off)) (stuck r halt)
  | .stuck_quot _ _ _ _ _ args pre tail _ _ cl sp kind len split flag step same st =>
    exact .stuck_quot _ _ _ _ _ _ (pre.map (reindex r)) (tail.map (reindex r)) _ _
      (by simpa using cl) (spine r sp) kind (by simpa using len) (by simp [split]) flag (fun on => red r (step on)) (fun off => congrArg _ (same off)) (stuck r st)
  | .stuck_proj _ _ _ _ _ _ cl sp flag step same st =>
    exact .stuck_proj _ _ _ _ _ _ (by simpa using cl) (spine r sp) flag (fun on => red r (step on)) (fun off => congrArg _ (same off)) (stuck r st)
  | .stuck_fvar _ _ _ _ cl sp => exact .stuck_fvar _ _ _ _ (by simpa using cl) (spine r sp)
  | .stuck_const _ _ _ _ cl sp ki => exact .stuck_const _ _ _ _ (by simpa using cl) (spine r sp) ki

termination_by structural h
end

theorem maybeRed (h : e = t ∨ Red s e t) : reindex r e = reindex r t ∨ Red s (reindex r e) (reindex r t) :=
  h.imp (congrArg _) (red r)

theorem normal {l : Nat} (h : Normal s e l) : Normal s (reindex r e) l := by
  induction h with
  | normal_partial_quot _ _ _ _ _ _ mode sp kind length =>
    exact .normal_partial_quot _ _ _ _ _ _ mode (spine r sp) kind (by simpa using length)
  | normal_partial_rec _ _ _ _ _ _ _ _ mode sp kind pub data bound =>
    exact .normal_partial_rec _ _ _ _ _ _ _ _ mode (spine r sp) kind pub data (by simpa using bound)
  | normal_proj _ _ xh _ _ _ _ head _ target allowed ih =>
    apply VLean.Core.Induction.Normal.normal_proj _ _ _ _ _ _ _ (spine r head) ih (spine r target)
    cases xh <;> simp_all [cheapProjHead, reindex]
  | normal_shape _ _ _ sh => exact .normal_shape _ _ ‹_› (shape r sh)
  | normal_stuck _ _ _ _ st => exact .normal_stuck _ _ _ ‹_› (stuck r st)

theorem natSafe (h : NatSafe s e t) : NatSafe s (reindex r e) (reindex r t) := by
  match h with
  | .nat_safe_red _ _ step cl => exact .nat_safe_red _ _ (red r step) (pair r cl)
  | .nat_safe_stuck _ _ st cl => exact .nat_safe_stuck _ _ (stuck r st) (pair r cl)

theorem safe {need : Prop} (h : safePremise (NatSafe s) e t need) :
    safePremise (NatSafe s) (reindex r e) (reindex r t) need := by
  rcases h with step | ⟨eq, off⟩
  · exact Or.inl (natSafe r step)
  · exact Or.inr ⟨congrArg _ eq, off⟩

@[simp] theorem primitive (env : Environment) (e : Expr) : primitiveClass env (reindex r e) = primitiveClass env e := by
  cases e <;> try rfl
  case app f x =>
    cases f <;> try rfl
    case const c us => cases us <;> rfl
    case app g a =>
      cases g <;> try rfl
      case const c us => cases us <;> rfl

@[simp] theorem positiveLit (e : Expr) : positiveLiteral (reindex r e) ↔ positiveLiteral e := by
  cases e <;> rfl

@[simp] theorem isLam (e : Expr) : (reindex r e).isLam = e.isLam := by cases e <;> rfl
@[simp] theorem isPi (e : Expr) : (reindex r e).isPi = e.isPi := by cases e <;> rfl

theorem eager (h : notEager s e) : notEager s (reindex r e) := by
  cases e <;> try exact h
  case app f x =>
    cases f <;> try exact h
    case app g y => cases g <;> exact h

theorem deltaHead (h : deltaFreeHead s e) : deltaFreeHead s (reindex r e) := by
  cases e <;> exact h

theorem sides {u v : Expr} {st : Bool} (h : congruenceSides s (NatSafe s) (Normal s) a b u v st) :
    congruenceSides s (NatSafe s) (Normal s) (reindex r a) (reindex r b) (reindex r u) (reindex r v) st := by
  simp only [congruenceSides, primitive, fvZero] at *
  exact ⟨safe r h.1, safe r h.2.1, fun p => normal r (h.2.2.1 p), fun p => normal r (h.2.2.2 p)⟩

end Renaming
end VLean.CoreSoundness
