import Proof.CoreSoundness.BaseInduction
import Spec.Rules.JudgmentRules
set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)
variable {s : Environment} {facts : Fact → Prop}
section
variable {conditions : Core.Recursive.BaseConditions}
variable (base : ∀ {f}, BaseRow s conditions facts f → facts f)

include base

theorem embedRed {e t : Expr} (h : Core.Induction.Red s (conditions.packing s) e t) : facts (.red e t) := by
  induction h using VLean.Core.Induction.Red.rec
    (motive_2 := fun a b _ => facts (.stuck a b)) with
  | red_beta => apply base; apply BaseRow.red_beta <;> assumption
  | red_zeta => apply base; apply BaseRow.red_zeta <;> assumption
  | red_delta => apply base; apply BaseRow.red_delta <;> assumption
  | red_app => apply base; apply BaseRow.red_app <;> assumption
  | red_trans => apply base; apply BaseRow.red_trans <;> assumption
  | red_nat_zero => apply base; apply BaseRow.red_nat_zero <;> assumption
  | red_nat_succ => apply base; apply BaseRow.red_nat_succ <;> assumption
  | red_nat_succ_lit => apply base; apply BaseRow.red_nat_succ_lit <;> assumption
  | red_nat_add => apply base; apply BaseRow.red_nat_add <;> assumption
  | red_nat_sub => apply base; apply BaseRow.red_nat_sub <;> assumption
  | red_nat_sub_trunc => apply base; apply BaseRow.red_nat_sub_trunc <;> assumption
  | red_nat_beq_true => apply base; apply BaseRow.red_nat_beq_true <;> assumption
  | red_nat_beq_less => apply base; apply BaseRow.red_nat_beq_less <;> assumption
  | red_nat_beq_greater => apply base; apply BaseRow.red_nat_beq_greater <;> assumption
  | red_nat_ble_true => apply base; apply BaseRow.red_nat_ble_true <;> assumption
  | red_nat_ble_false => apply base; apply BaseRow.red_nat_ble_false <;> assumption
  | red_nat_mul => apply base; apply BaseRow.red_nat_mul <;> assumption
  | red_nat_div_zero => apply base; apply BaseRow.red_nat_div_zero <;> assumption
  | red_nat_mod_zero => apply base; apply BaseRow.red_nat_mod_zero <;> assumption
  | red_nat_div => apply base; apply BaseRow.red_nat_div <;> assumption
  | red_nat_mod => apply base; apply BaseRow.red_nat_mod <;> assumption
  | red_nat_gcd_left => apply base; apply BaseRow.red_nat_gcd_left <;> assumption
  | red_nat_gcd_right => apply base; apply BaseRow.red_nat_gcd_right <;> assumption
  | red_nat_land => apply base; apply BaseRow.red_nat_land <;> assumption
  | red_nat_lor => apply base; apply BaseRow.red_nat_lor <;> assumption
  | red_nat_xor => apply base; apply BaseRow.red_nat_xor <;> assumption
  | red_nat_pow => apply base; apply BaseRow.red_nat_pow <;> assumption
  | red_nat_pow_base => apply base; apply BaseRow.red_nat_pow_base <;> assumption
  | red_nat_shift_left_zero => apply base; apply BaseRow.red_nat_shift_left_zero <;> assumption
  | red_nat_shift_right_zero => apply base; apply BaseRow.red_nat_shift_right_zero <;> assumption
  | red_nat_shift_left => apply base; apply BaseRow.red_nat_shift_left <;> assumption
  | red_nat_shift_right => apply base; apply BaseRow.red_nat_shift_right <;> assumption
  | red_delta_nat_left => apply base; apply BaseRow.red_delta_nat_left <;> assumption
  | red_delta_nat_right => apply base; apply BaseRow.red_delta_nat_right <;> assumption
  | stuck_fvar => apply base; apply BaseRow.stuck_fvar <;> assumption
  | stuck_const => apply base; apply BaseRow.stuck_const <;> assumption
  | stuck_proj => apply base; apply BaseRow.stuck_proj <;> assumption
  | stuck_quot => apply base; apply BaseRow.stuck_quot <;> assumption
  | stuck_succ => apply base; apply BaseRow.stuck_succ <;> assumption

theorem embedStuck {e : Expr} {i : Bool} (h : Core.Induction.Stuck s (conditions.packing s) e i) : facts (.stuck e i) := by
  induction h using VLean.Core.Induction.Stuck.rec (motive_1 := fun a b _ => facts (.red a b)) with
  | red_beta => apply base; apply BaseRow.red_beta <;> assumption
  | red_zeta => apply base; apply BaseRow.red_zeta <;> assumption
  | red_delta => apply base; apply BaseRow.red_delta <;> assumption
  | red_app => apply base; apply BaseRow.red_app <;> assumption
  | red_trans => apply base; apply BaseRow.red_trans <;> assumption
  | red_nat_zero => apply base; apply BaseRow.red_nat_zero <;> assumption
  | red_nat_succ => apply base; apply BaseRow.red_nat_succ <;> assumption
  | red_nat_succ_lit => apply base; apply BaseRow.red_nat_succ_lit <;> assumption
  | red_nat_add => apply base; apply BaseRow.red_nat_add <;> assumption
  | red_nat_sub => apply base; apply BaseRow.red_nat_sub <;> assumption
  | red_nat_sub_trunc => apply base; apply BaseRow.red_nat_sub_trunc <;> assumption
  | red_nat_beq_true => apply base; apply BaseRow.red_nat_beq_true <;> assumption
  | red_nat_beq_less => apply base; apply BaseRow.red_nat_beq_less <;> assumption
  | red_nat_beq_greater => apply base; apply BaseRow.red_nat_beq_greater <;> assumption
  | red_nat_ble_true => apply base; apply BaseRow.red_nat_ble_true <;> assumption
  | red_nat_ble_false => apply base; apply BaseRow.red_nat_ble_false <;> assumption
  | red_nat_mul => apply base; apply BaseRow.red_nat_mul <;> assumption
  | red_nat_div_zero => apply base; apply BaseRow.red_nat_div_zero <;> assumption
  | red_nat_mod_zero => apply base; apply BaseRow.red_nat_mod_zero <;> assumption
  | red_nat_div => apply base; apply BaseRow.red_nat_div <;> assumption
  | red_nat_mod => apply base; apply BaseRow.red_nat_mod <;> assumption
  | red_nat_gcd_left => apply base; apply BaseRow.red_nat_gcd_left <;> assumption
  | red_nat_gcd_right => apply base; apply BaseRow.red_nat_gcd_right <;> assumption
  | red_nat_land => apply base; apply BaseRow.red_nat_land <;> assumption
  | red_nat_lor => apply base; apply BaseRow.red_nat_lor <;> assumption
  | red_nat_xor => apply base; apply BaseRow.red_nat_xor <;> assumption
  | red_nat_pow => apply base; apply BaseRow.red_nat_pow <;> assumption
  | red_nat_pow_base => apply base; apply BaseRow.red_nat_pow_base <;> assumption
  | red_nat_shift_left_zero => apply base; apply BaseRow.red_nat_shift_left_zero <;> assumption
  | red_nat_shift_right_zero => apply base; apply BaseRow.red_nat_shift_right_zero <;> assumption
  | red_nat_shift_left => apply base; apply BaseRow.red_nat_shift_left <;> assumption
  | red_nat_shift_right => apply base; apply BaseRow.red_nat_shift_right <;> assumption
  | red_delta_nat_left => apply base; apply BaseRow.red_delta_nat_left <;> assumption
  | red_delta_nat_right => apply base; apply BaseRow.red_delta_nat_right <;> assumption
  | stuck_fvar => apply base; apply BaseRow.stuck_fvar <;> assumption
  | stuck_const => apply base; apply BaseRow.stuck_const <;> assumption
  | stuck_proj => apply base; apply BaseRow.stuck_proj <;> assumption
  | stuck_quot => apply base; apply BaseRow.stuck_quot <;> assumption
  | stuck_succ => apply base; apply BaseRow.stuck_succ <;> assumption

theorem embedNormal {e : Expr} {i : Nat} (h : Core.Induction.Normal s (conditions.packing s) e i) : facts (.normal e i) := by
  induction h with
  | normal_shape => apply base; apply BaseRow.normal_shape <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)
  | normal_stuck => apply base; apply BaseRow.normal_stuck <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)
  | normal_proj => apply base; apply BaseRow.normal_proj <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)
  | normal_partial_rec => apply base; apply BaseRow.normal_partial_rec <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)
  | normal_partial_quot => apply base; apply BaseRow.normal_partial_quot <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)

theorem embedNatSafe {e t : Expr} (h : Core.Induction.NatSafe s (conditions.packing s) e t) : facts (.natSafe e t) := by
  induction h with
  | nat_safe_red => apply base; apply BaseRow.nat_safe_red <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)
  | nat_safe_stuck => apply base; apply BaseRow.nat_safe_stuck <;> first | assumption | (apply embedStuck @base; assumption) | (apply embedRed @base; assumption)

end
variable (base : ∀ {f}, BaseRow s basePremises facts f → facts f)
include base

private theorem embedOptional {a b : Expr} (h : a = b ∨ VLean.CoreSoundness.Red s a b) :
    a = b ∨ facts (.red a b) := h.imp_right (embedRed @base)
private theorem embedSafety {a b : Expr} {need : Prop} (h : safePremise (VLean.CoreSoundness.NatSafe s) a b need) :
    safePremise (Core.Recursive.NatSafe facts) a b need := h.imp_left (embedNatSafe @base)
private theorem embedSides {a b x y : Expr} {strict : Bool}
    (h : congruenceSides s.observations (VLean.CoreSoundness.NatSafe s) (VLean.CoreSoundness.Normal s) a b x y strict) :
    congruenceSides s.observations (Core.Recursive.NatSafe facts) (Core.Recursive.Normal facts) a b x y strict :=
  ⟨embedSafety @base h.1,embedSafety @base h.2.1,fun k => embedNormal @base (h.2.2.1 k),
    fun k => embedNormal @base (h.2.2.2 k)⟩
omit base in
private theorem embedLambda {l r u v : Expr} {i m : Bool}
    (a : l ≠ r → facts (.check l u)) (b : l ≠ r → facts (.check r v))
    (c : l ≠ r → u ≠ v → facts (.defeq u v m)) : basePremises.lam facts l r i := ⟨u,v,m,a,b,c⟩
omit base in
private theorem embedEta {l b a u t : Expr} {d : Nat} {i m : Bool}
    (ht : facts (.check l u)) (op : Inst b [.fvar d a] 0 t)
    (eq : u ≠ t → facts (.defeq u t m)) : basePremises.eta facts l b a d i := ⟨u,t,m,ht,op,eq⟩

local macro "embedPremise" : tactic => `(tactic|
  first | assumption | (apply embedOptional @base; assumption) | (apply embedSafety @base; assumption) |
    (apply embedSides @base; assumption) | (apply embedRed @base; assumption) |
    (apply embedNormal @base; assumption) | (apply embedNatSafe @base; assumption) |
    (intros; apply embedNormal @base; solve_by_elim) |
    (apply embedLambda <;> assumption) | (apply embedEta <;> assumption))
local macro "embedTyping" : tactic => `(tactic| first
  | (intros; apply base; apply BaseRow.check_string <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_nat <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_fvar <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_sort <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_const <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_app <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_app_open <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_lam <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_pi <;> embedPremise)
  | (intros; apply base; apply BaseRow.check_let <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_string <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_nat <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_fvar <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_sort <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_const <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_app <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_lam <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_pi <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_let <;> embedPremise)
  | (intros; apply base; apply BaseRow.infer_check <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_delta_nat <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_proj <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_string <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_symm <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_red <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_red_ev <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_app <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_app_ev <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_lam <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_pi <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_sort <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_const <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_eta <;> embedPremise)
  | (intros; apply base; apply BaseRow.defeq_irrel <;> embedPremise)
  | (intros; apply base; apply BaseRow.string_expand <;> embedPremise))

theorem embedCheck {e t : Expr} (h : VLean.CoreSoundness.Check s e t) : facts (.check e t) := by
  apply VLean.CoreSoundness.Check.rec (motive_1 := fun e t _ => facts (.check e t))
    (motive_2 := fun e t _ => facts (.infer e t)) (motive_3 := fun e t m _ => facts (.defeq e t m))
    (motive_4 := fun str t _ => facts (.expansion str t)) (t := h) <;> embedTyping

theorem embedInfer {e t : Expr} (h : VLean.CoreSoundness.Infer s e t) : facts (.infer e t) := by
  apply VLean.CoreSoundness.Infer.rec (motive_1 := fun e t _ => facts (.check e t))
    (motive_2 := fun e t _ => facts (.infer e t)) (motive_3 := fun e t m _ => facts (.defeq e t m))
    (motive_4 := fun str t _ => facts (.expansion str t)) (t := h) <;> embedTyping

theorem embedDefEq {e t : Expr} {mode : Bool} (h : VLean.CoreSoundness.DefEq s e t mode) : facts (.defeq e t mode) := by
  apply VLean.CoreSoundness.DefEq.rec (motive_1 := fun e t _ => facts (.check e t))
    (motive_2 := fun e t _ => facts (.infer e t)) (motive_3 := fun e t m _ => facts (.defeq e t m))
    (motive_4 := fun str t _ => facts (.expansion str t)) (t := h) <;> embedTyping

theorem embedStringExpansion {str : String} {e : Expr} (h : VLean.CoreSoundness.StringExpansion s str e) : facts (.expansion str e) := by
  apply VLean.CoreSoundness.StringExpansion.rec (motive_1 := fun e t _ => facts (.check e t))
    (motive_2 := fun e t _ => facts (.infer e t)) (motive_3 := fun e t m _ => facts (.defeq e t m))
    (motive_4 := fun str t _ => facts (.expansion str t)) (t := h) <;> embedTyping

end VLean.Core.Recursive
