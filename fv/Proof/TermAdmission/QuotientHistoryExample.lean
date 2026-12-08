/- Admission of the four quotient members after reserved Eq at slots 0, 1 and 2.
Quot, Quot.mk, Quot.lift and Quot.ind occupy slots 3 to 6, and a definition at
slot 7 is checked through Quot.ind. The template typing below is the one in
QuotientTyping with Quot and Quot.mk read at slots 3 and 4. -/
import Proof.TermAdmission.PointStepLift
import Proof.CoreSoundness.FamilyEmbedding
import Spec.TermAdmission.QuotientDeclarations
import Proof.TermAdmission.ReservedEquality
import Proof.Families.ExampleTyping

set_option autoImplicit false
namespace VLean.Core.Admission.QuotientPackage.Shifted
open VLean.Core VLean.CoreSoundness
open VLean.Core.Admission.QuotientPackage (Part template)

-- Single-binder substitution on the Pi/application fragment used by the
-- quotient templates. The proof checks each use with Inst and a scope bound.
private def replace (x : Expr) (k : Nat) : Expr → Expr
  | .bvar i => if i = k then x else .bvar i
  | .app a b => .app (replace x k a) (replace x k b)
  | .pi a b => .pi (replace x k a) (replace x (k+1) b)
  | e => e

private def fragment : Expr → Bool
  | .app a b | .pi a b => fragment a && fragment b
  | .sort _ | .bvar _ | .const .. | .fvar .. => true
  | _ => false

private theorem replacement (x : Expr) (hx : x.lbr = 0) (e : Expr) (k : Nat)
    (fr : fragment e = true) (bound : e.lbr ≤ k+1) : Inst e [x] k (replace x k e) := by
  have scope : arrayLbr [x] = 0 := by simp [arrayLbr,hx]
  induction e generalizing k <;> simp only [replace] <;> try exact .inst_skip _ _ _ scope (Nat.zero_le _)
  case bvar i =>
    by_cases h : i = k
    · subst k
      simp only [ite_true]
      exact .inst_var _ _ _ _ scope (by omega) (by simp) (.get_last [] x _ (by simp))
    · rw [ite_eq_right h]
      change i + 1 ≤ k+1 at bound
      exact .inst_skip _ _ _ scope (by change i+1 ≤ k; omega)
  case app a b ia ib =>
    have h : fragment a = true ∧ fragment b = true := by simpa only [fragment,Bool.and_eq_true] using fr
    change max a.lbr b.lbr ≤ _ at bound
    exact .inst_app _ _ _ _ _ _ scope (ia _ h.1 (by omega))
      (ib _ h.2 (by omega))
  case pi a b ia ib =>
    have h : fragment a = true ∧ fragment b = true := by simpa only [fragment,Bool.and_eq_true] using fr
    change max a.lbr (b.lbr-1) ≤ _ at bound
    exact .inst_pi _ _ _ _ _ _ scope (ia _ h.1 (by omega)) (ib _ h.2 (by omega))
  all_goals contradiction

private theorem piCheck {E : Environment} {a b : Expr} {u v w : Level}
    (dom : CoreSoundness.Check E a (.sort u))
    (body : CoreSoundness.Check E (replace (.fvar (Expr.pi a b).fvb a) 0 b) (.sort v))
    (comb : LIMaxS u v w)
    (fr : fragment b = true) (closed : (Expr.pi a b).lbr = 0) :
    CoreSoundness.Check E (.pi a b) (.sort w) := by
  apply CoreSoundness.Check.check_pi _ _ _ _ _ (Expr.pi a b).fvb u v w (Nat.le_refl _)
    (replacement _ rfl _ _ fr (by change max a.lbr (b.lbr-1) = 0 at closed; omega))
    dom (Or.inl rfl) body (Or.inl rfl) comb ⟨closed,rfl⟩

private theorem appCheck {E : Environment} {f x a b : Expr}
    (fn : CoreSoundness.Check E f (.pi a b)) (arg : CoreSoundness.Check E x a)
    (fr : fragment b = true) (bound : b.lbr ≤ 1) (hx : x.lbr = 0)
    (cl : closedPair (.app f x) (replace x 0 b)) :
    CoreSoundness.Check E (.app f x) (replace x 0 b) :=
  .check_app _ _ _ _ _ _ _ fn (Or.inl rfl) arg (fun h => (h rfl).elim)
    (replacement _ hx _ _ fr bound) cl

-- The equality former's universe can be instantiated at either positional
-- parameter of Quot.lift; the other two predecessors have one level.
def eqTypeAt (u : Level) : Expr := .pi (.sort u) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))

private theorem eshiftedLevels (u : Level) : LInstS (eqTypeAt (.param 0)) [u] (eqTypeAt u) := by
  apply LInstS.linsts_pi
  · rfl
  · exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] u _ rfl))
  · exact .linsts_skip _ _ rfl rfl

-- Resolve the universe-free fragments immediately, then follow the stored
-- Pi domains and app children. Only these three shapes occur in the pins.
syntax "shiftedLevels" : tactic
macro_rules | `(tactic| shiftedLevels) => `(tactic|
  first | exact LInstS.linsts_skip _ _ rfl rfl
        | exact LInstS.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
        | apply LInstS.linsts_pi <;> first | rfl | shiftedLevels
        | apply LInstS.linsts_app <;> first | rfl | shiftedLevels
        | apply LInstS.linsts_const <;> first | rfl |
            exact .linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))

private theorem quotLevels : LInstS (template 0 3 4 .former) [.param 0] (template 0 3 4 .former) := by shiftedLevels
private theorem mkLevels : LInstS (template 0 3 4 .ctor) [.param 0] (template 0 3 4 .ctor) := by shiftedLevels

private def Dependencies (E : Environment) (k : Part) : Prop :=
  (k = .lift → ∃ q, E.constType 0 1 (eqTypeAt (.param 0)) q) ∧
  (k ≠ .former → ∃ q, E.constType 3 1 (template 0 3 4 .former) q) ∧
  (k = .ind → ∃ q, E.constType 4 1 (template 0 3 4 .ctor) q)

private theorem eqCheck {k : Part} {E : Environment} (dep : Dependencies E k) (h : k = .lift) :
    CoreSoundness.Check E (.const 0 [.param 1]) (eqTypeAt (.param 1)) := by
  obtain ⟨q,hq⟩ := dep.1 h
  exact .check_const _ _ q _ _ _ rfl hq (eshiftedLevels _) ⟨rfl,rfl⟩

private theorem quotCheck {k : Part} {E : Environment} (dep : Dependencies E k) (h : k ≠ .former) :
    CoreSoundness.Check E (.const 3 [.param 0]) (template 0 3 4 .former) := by
  obtain ⟨q,hq⟩ := dep.2.1 h
  exact .check_const _ _ q _ _ _ rfl hq quotLevels ⟨rfl,rfl⟩

private theorem mkCheck {k : Part} {E : Environment} (dep : Dependencies E k) (h : k = .ind) :
    CoreSoundness.Check E (.const 4 [.param 0]) (template 0 3 4 .ctor) := by
  obtain ⟨q,hq⟩ := dep.2.2 h
  exact .check_const _ _ q _ _ _ rfl hq mkLevels ⟨rfl,rfl⟩

private def peel : Level → Level × Nat
  | .succ u => ((peel u).1,(peel u).2+1)
  | u => (u,0)

private theorem peeled (u : Level) : LOffset u (peel u).1 (peel u).2 := by
  induction u <;> first | exact .loffset_succ _ _ _ (by assumption) | exact .loffset_base _ (by intro z h; cases h)

syntax "shiftedOrder" : tactic
macro_rules | `(tactic| shiftedOrder) => `(tactic|
  solve | refine LLt.llt_offset _ _ _ _ _ (peeled _) (peeled _) ?_; decide
        | refine LLt.llt_zero _ _ _ _ _ (peeled _) (peeled _) ?_; intro h; cases h
        | refine LLt.llt_max _ _ _ _ _ _ _ (peeled _) (peeled _) ?_; first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,_,rfl⟩
        | exact LLt.llt_imax _ _ _ _ _ _ _ (peeled _) (peeled _)
        | refine LLt.llt_param _ _ _ _ _ _ (peeled _) (peeled _) ?_; decide
        | refine LLt.llt_lhs _ _ _ _ false _ _ _ _ (peeled _) (peeled _) ?_; shiftedOrder
        | refine LLt.llt_lhs _ _ _ _ true _ _ _ _ (peeled _) (peeled _) ?_; shiftedOrder
        | refine LLt.llt_rhs _ _ _ _ false _ _ _ (peeled _) (peeled _) ?_; shiftedOrder
        | refine LLt.llt_rhs _ _ _ _ true _ _ _ (peeled _) (peeled _) ?_; shiftedOrder)

syntax "shiftedDistinct" : tactic
macro_rules | `(tactic| shiftedDistinct) => `(tactic| solve | left; shiftedOrder | right; shiftedOrder)

syntax "shiftedMax" : tactic
macro_rules | `(tactic| shiftedMax) => `(tactic|
  solve | apply LMaxS.lmax_same | apply LMaxS.lmax_zero_l | apply LMaxS.lmax_zero_r
        | apply LMaxS.lmax_absorb_l; first | exact Or.inl rfl | exact Or.inr rfl
        | apply LMaxS.lmax_absorb_r; first | exact Or.inl rfl | exact Or.inr rfl
        | exact LMaxS.lmax_offset _ _ _ _ _ (peeled _) (peeled _)
        | refine LMaxS.lmax_plain _ _ _ _ _ _ ?_ ?_ (peeled _) (peeled _) ?_ ?_ ?_ <;>
            first | intro h; cases h | shiftedDistinct | trivial | constructor <;> shiftedDistinct)

syntax "shiftedImax" : tactic
macro_rules | `(tactic| shiftedImax) => `(tactic|
  solve | apply LIMaxS.limax_same | apply LIMaxS.limax_zero_l | apply LIMaxS.limax_zero_r
        | apply LIMaxS.limax_one_l; rfl | apply LIMaxS.limax_pos <;> first | rfl | shiftedMax
        | apply LIMaxS.limax_plain <;> first | rfl | intro h; cases h | shiftedDistinct)

private theorem formerChecked {E : Environment} (_dep : Dependencies E .former) :
    CoreSoundness.Check E (template 0 3 4 .former) (.sort (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) := by
  let e0 : Expr := .sort (.param 0)
  let e1 : Expr := .bvar 0
  let e2 : Expr := .bvar 1
  let e3 : Expr := .sort .zero
  let e4 : Expr := .pi e2 e3
  let e5 : Expr := .pi e1 e4
  let e6 : Expr := .pi e5 e0
  let e7 : Expr := .pi e0 e6
  let e8 : Expr := .sort (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))
  let e9 : Expr := .sort (.succ (.param 0))
  have h0 : CoreSoundness.Check E e0 e9 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  let e10 : Expr := .fvar 0 e0
  let e11 : Expr := .pi e10 e3
  let e12 : Expr := .pi e10 e11
  let e13 : Expr := .pi e12 e0
  let e14 : Expr := .sort (.max (.param 0) (.succ .zero))
  have h1 : CoreSoundness.Check E e10 e0 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  let e15 : Expr := .sort (.succ .zero)
  have h2 : CoreSoundness.Check E e3 e15 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  have h3 : CoreSoundness.Check E e11 e14 := piCheck (a := e10) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by shiftedImax) rfl rfl
  have h4 : CoreSoundness.Check E e12 e14 := piCheck (a := e10) (b := e11) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by shiftedImax) rfl rfl
  have h5 : CoreSoundness.Check E e13 e8 := piCheck (a := e12) (b := e0) (u := (.max (.param 0) (.succ .zero))) (v := (.succ (.param 0))) (w := (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) h4 h0 (by shiftedImax) rfl rfl
  have h6 : CoreSoundness.Check E e7 e8 := piCheck (a := e0) (b := e6) (u := (.succ (.param 0))) (v := (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) (w := (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) h0 h5 (by shiftedImax) rfl rfl
  exact h6

private theorem ctorChecked {E : Environment} (dep : Dependencies E .ctor) :
    CoreSoundness.Check E (template 0 3 4 .ctor) (.sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))) := by
  let e0 : Expr := .sort (.param 0)
  let e1 : Expr := .bvar 0
  let e2 : Expr := .bvar 1
  let e3 : Expr := .sort .zero
  let e4 : Expr := .pi e2 e3
  let e5 : Expr := .pi e1 e4
  let e6 : Expr := .const 3 [(.param 0)]
  let e7 : Expr := .bvar 2
  let e8 : Expr := .app e6 e7
  let e9 : Expr := .app e8 e2
  let e10 : Expr := .pi e2 e9
  let e11 : Expr := .pi e5 e10
  let e12 : Expr := .pi e0 e11
  let e13 : Expr := .sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))
  let e14 : Expr := .sort (.succ (.param 0))
  have h0 : CoreSoundness.Check E e0 e14 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  let e15 : Expr := .fvar 0 e0
  let e16 : Expr := .pi e15 e3
  let e17 : Expr := .pi e15 e16
  let e18 : Expr := .app e6 e15
  let e19 : Expr := .app e18 e2
  let e20 : Expr := .pi e15 e19
  let e21 : Expr := .pi e17 e20
  let e22 : Expr := .sort (.imax (.max (.param 0) (.succ .zero)) (.param 0))
  let e23 : Expr := .sort (.max (.param 0) (.succ .zero))
  have h1 : CoreSoundness.Check E e15 e0 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  let e24 : Expr := .sort (.succ .zero)
  have h2 : CoreSoundness.Check E e3 e24 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  have h3 : CoreSoundness.Check E e16 e23 := piCheck (a := e15) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by shiftedImax) rfl rfl
  have h4 : CoreSoundness.Check E e17 e23 := piCheck (a := e15) (b := e16) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by shiftedImax) rfl rfl
  let e25 : Expr := .fvar 1 e17
  let e26 : Expr := .app e18 e25
  let e27 : Expr := .pi e15 e26
  let e28 : Expr := .pi e17 e0
  let e29 : Expr := .pi e5 e0
  let e30 : Expr := .pi e0 e29
  have h5 : CoreSoundness.Check E e6 e30 := quotCheck dep (by decide)
  have h6 : CoreSoundness.Check E e18 e28 := appCheck (a := e0) (b := e29) h5 h1 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h7 : CoreSoundness.Check E e25 e17 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h8 : CoreSoundness.Check E e26 e0 := appCheck (a := e17) (b := e0) h6 h7 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h9 : CoreSoundness.Check E e27 e0 := piCheck (a := e15) (b := e26) (u := (.param 0)) (v := (.param 0)) (w := (.param 0)) h1 h8 (by shiftedImax) rfl rfl
  have h10 : CoreSoundness.Check E e21 e22 := piCheck (a := e17) (b := e20) (u := (.max (.param 0) (.succ .zero))) (v := (.param 0)) (w := (.imax (.max (.param 0) (.succ .zero)) (.param 0))) h4 h9 (by shiftedImax) rfl rfl
  have h11 : CoreSoundness.Check E e12 e13 := piCheck (a := e0) (b := e11) (u := (.succ (.param 0))) (v := (.imax (.max (.param 0) (.succ .zero)) (.param 0))) (w := (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))) h0 h10 (by shiftedImax) rfl rfl
  exact h11

private theorem liftChecked {E : Environment} (dep : Dependencies E .lift) :
    CoreSoundness.Check E (template 0 3 4 .lift) (.sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))) := by
  let e0 : Expr := .sort (.param 0)
  let e1 : Expr := .bvar 0
  let e2 : Expr := .bvar 1
  let e3 : Expr := .sort .zero
  let e4 : Expr := .pi e2 e3
  let e5 : Expr := .pi e1 e4
  let e6 : Expr := .sort (.param 1)
  let e7 : Expr := .bvar 2
  let e8 : Expr := .pi e7 e2
  let e9 : Expr := .bvar 3
  let e10 : Expr := .bvar 4
  let e11 : Expr := .app e10 e2
  let e12 : Expr := .app e11 e1
  let e13 : Expr := .const 0 [(.param 1)]
  let e14 : Expr := .app e13 e10
  let e15 : Expr := .app e9 e7
  let e16 : Expr := .app e14 e15
  let e17 : Expr := .app e9 e2
  let e18 : Expr := .app e16 e17
  let e19 : Expr := .pi e12 e18
  let e20 : Expr := .pi e10 e19
  let e21 : Expr := .pi e9 e20
  let e22 : Expr := .const 3 [(.param 0)]
  let e23 : Expr := .app e22 e10
  let e24 : Expr := .app e23 e9
  let e25 : Expr := .pi e24 e9
  let e26 : Expr := .pi e21 e25
  let e27 : Expr := .pi e8 e26
  let e28 : Expr := .pi e6 e27
  let e29 : Expr := .pi e5 e28
  let e30 : Expr := .pi e0 e29
  let e31 : Expr := .sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))
  let e32 : Expr := .sort (.succ (.param 0))
  have h0 : CoreSoundness.Check E e0 e32 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  let e33 : Expr := .fvar 0 e0
  let e34 : Expr := .pi e33 e3
  let e35 : Expr := .pi e33 e34
  let e36 : Expr := .pi e33 e2
  let e37 : Expr := .pi e33 e19
  let e38 : Expr := .pi e33 e37
  let e39 : Expr := .app e22 e33
  let e40 : Expr := .app e39 e9
  let e41 : Expr := .pi e40 e9
  let e42 : Expr := .pi e38 e41
  let e43 : Expr := .pi e36 e42
  let e44 : Expr := .pi e6 e43
  let e45 : Expr := .pi e35 e44
  let e46 : Expr := .sort (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1))))
  let e47 : Expr := .sort (.max (.param 0) (.succ .zero))
  have h1 : CoreSoundness.Check E e33 e0 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  let e48 : Expr := .sort (.succ .zero)
  have h2 : CoreSoundness.Check E e3 e48 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  have h3 : CoreSoundness.Check E e34 e47 := piCheck (a := e33) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by shiftedImax) rfl rfl
  have h4 : CoreSoundness.Check E e35 e47 := piCheck (a := e33) (b := e34) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by shiftedImax) rfl rfl
  let e49 : Expr := .fvar 1 e35
  let e50 : Expr := .app e49 e2
  let e51 : Expr := .app e50 e1
  let e52 : Expr := .pi e51 e18
  let e53 : Expr := .pi e33 e52
  let e54 : Expr := .pi e33 e53
  let e55 : Expr := .app e39 e49
  let e56 : Expr := .pi e55 e9
  let e57 : Expr := .pi e54 e56
  let e58 : Expr := .pi e36 e57
  let e59 : Expr := .pi e6 e58
  let e60 : Expr := .sort (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))
  let e61 : Expr := .sort (.succ (.param 1))
  have h5 : CoreSoundness.Check E e6 e61 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  let e62 : Expr := .fvar 2 e6
  let e63 : Expr := .pi e33 e62
  let e64 : Expr := .app e13 e62
  let e65 : Expr := .app e64 e15
  let e66 : Expr := .app e65 e17
  let e67 : Expr := .pi e51 e66
  let e68 : Expr := .pi e33 e67
  let e69 : Expr := .pi e33 e68
  let e70 : Expr := .pi e55 e62
  let e71 : Expr := .pi e69 e70
  let e72 : Expr := .pi e63 e71
  let e73 : Expr := .sort (.imax (.param 0) (.param 1))
  have h6 : CoreSoundness.Check E e62 e6 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h7 : CoreSoundness.Check E e63 e73 := piCheck (a := e33) (b := e62) (u := (.param 0)) (v := (.param 1)) (w := (.imax (.param 0) (.param 1))) h1 h6 (by shiftedImax) rfl rfl
  let e74 : Expr := .fvar 3 e63
  let e75 : Expr := .app e74 e7
  let e76 : Expr := .app e64 e75
  let e77 : Expr := .app e74 e2
  let e78 : Expr := .app e76 e77
  let e79 : Expr := .pi e51 e78
  let e80 : Expr := .pi e33 e79
  let e81 : Expr := .pi e33 e80
  let e82 : Expr := .pi e81 e70
  let e83 : Expr := .fvar 4 e33
  let e84 : Expr := .app e49 e83
  let e85 : Expr := .app e84 e1
  let e86 : Expr := .app e74 e83
  let e87 : Expr := .app e64 e86
  let e88 : Expr := .app e87 e77
  let e89 : Expr := .pi e85 e88
  let e90 : Expr := .pi e33 e89
  let e91 : Expr := .fvar 5 e33
  let e92 : Expr := .app e84 e91
  let e93 : Expr := .app e74 e91
  let e94 : Expr := .app e87 e93
  let e95 : Expr := .pi e92 e94
  have h8 : CoreSoundness.Check E e49 e35 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h9 : CoreSoundness.Check E e83 e33 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h10 : CoreSoundness.Check E e84 e34 := appCheck (a := e33) (b := e34) h8 h9 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h11 : CoreSoundness.Check E e91 e33 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h12 : CoreSoundness.Check E e92 e3 := appCheck (a := e33) (b := e3) h10 h11 rfl (by decide) rfl ⟨rfl,rfl⟩
  let e96 : Expr := .pi e62 e3
  let e97 : Expr := .pi e62 e96
  let e98 : Expr := .pi e6 e5
  have h13 : CoreSoundness.Check E e13 e98 := eqCheck dep rfl
  have h14 : CoreSoundness.Check E e64 e97 := appCheck (a := e6) (b := e5) h13 h6 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h15 : CoreSoundness.Check E e74 e63 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h16 : CoreSoundness.Check E e86 e62 := appCheck (a := e33) (b := e62) h15 h9 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h17 : CoreSoundness.Check E e87 e96 := appCheck (a := e62) (b := e96) h14 h16 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h18 : CoreSoundness.Check E e93 e62 := appCheck (a := e33) (b := e62) h15 h11 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h19 : CoreSoundness.Check E e94 e3 := appCheck (a := e62) (b := e3) h17 h18 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h20 : CoreSoundness.Check E e95 e3 := piCheck (a := e92) (b := e94) (u := .zero) (v := .zero) (w := .zero) h12 h19 (by shiftedImax) rfl rfl
  have h21 : CoreSoundness.Check E e90 e3 := piCheck (a := e33) (b := e89) (u := (.param 0)) (v := .zero) (w := .zero) h1 h20 (by shiftedImax) rfl rfl
  have h22 : CoreSoundness.Check E e81 e3 := piCheck (a := e33) (b := e80) (u := (.param 0)) (v := .zero) (w := .zero) h1 h21 (by shiftedImax) rfl rfl
  let e99 : Expr := .pi e35 e0
  let e100 : Expr := .pi e5 e0
  let e101 : Expr := .pi e0 e100
  have h23 : CoreSoundness.Check E e22 e101 := quotCheck dep (by decide)
  have h24 : CoreSoundness.Check E e39 e99 := appCheck (a := e0) (b := e100) h23 h1 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h25 : CoreSoundness.Check E e55 e0 := appCheck (a := e35) (b := e0) h24 h8 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h26 : CoreSoundness.Check E e70 e73 := piCheck (a := e55) (b := e62) (u := (.param 0)) (v := (.param 1)) (w := (.imax (.param 0) (.param 1))) h25 h6 (by shiftedImax) rfl rfl
  have h27 : CoreSoundness.Check E e82 e73 := piCheck (a := e81) (b := e70) (u := .zero) (v := (.imax (.param 0) (.param 1))) (w := (.imax (.param 0) (.param 1))) h22 h26 (by shiftedImax) rfl rfl
  have h28 : CoreSoundness.Check E e72 e73 := piCheck (a := e63) (b := e71) (u := (.imax (.param 0) (.param 1))) (v := (.imax (.param 0) (.param 1))) (w := (.imax (.param 0) (.param 1))) h7 h27 (by shiftedImax) rfl rfl
  have h29 : CoreSoundness.Check E e59 e60 := piCheck (a := e6) (b := e58) (u := (.succ (.param 1))) (v := (.imax (.param 0) (.param 1))) (w := (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))) h5 h28 (by shiftedImax) rfl rfl
  have h30 : CoreSoundness.Check E e45 e46 := piCheck (a := e35) (b := e44) (u := (.max (.param 0) (.succ .zero))) (v := (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))) (w := (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1))))) h4 h29 (by shiftedImax) rfl rfl
  have h31 : CoreSoundness.Check E e30 e31 := piCheck (a := e0) (b := e29) (u := (.succ (.param 0))) (v := (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1))))) (w := (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))) h0 h30 (by shiftedImax) rfl rfl
  exact h31

private theorem indChecked {E : Environment} (dep : Dependencies E .ind) :
    CoreSoundness.Check E (template 0 3 4 .ind) (.sort .zero) := by
  let e0 : Expr := .sort (.param 0)
  let e1 : Expr := .bvar 0
  let e2 : Expr := .bvar 1
  let e3 : Expr := .sort .zero
  let e4 : Expr := .pi e2 e3
  let e5 : Expr := .pi e1 e4
  let e6 : Expr := .const 3 [(.param 0)]
  let e7 : Expr := .app e6 e2
  let e8 : Expr := .app e7 e1
  let e9 : Expr := .pi e8 e3
  let e10 : Expr := .bvar 2
  let e11 : Expr := .const 4 [(.param 0)]
  let e12 : Expr := .bvar 3
  let e13 : Expr := .app e11 e12
  let e14 : Expr := .app e13 e10
  let e15 : Expr := .app e14 e1
  let e16 : Expr := .app e2 e15
  let e17 : Expr := .pi e10 e16
  let e18 : Expr := .app e6 e12
  let e19 : Expr := .app e18 e10
  let e20 : Expr := .app e10 e1
  let e21 : Expr := .pi e19 e20
  let e22 : Expr := .pi e17 e21
  let e23 : Expr := .pi e9 e22
  let e24 : Expr := .pi e5 e23
  let e25 : Expr := .pi e0 e24
  let e26 : Expr := .sort (.succ (.param 0))
  have h0 : CoreSoundness.Check E e0 e26 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  let e27 : Expr := .fvar 0 e0
  let e28 : Expr := .pi e27 e3
  let e29 : Expr := .pi e27 e28
  let e30 : Expr := .app e6 e27
  let e31 : Expr := .app e30 e1
  let e32 : Expr := .pi e31 e3
  let e33 : Expr := .app e11 e27
  let e34 : Expr := .app e33 e10
  let e35 : Expr := .app e34 e1
  let e36 : Expr := .app e2 e35
  let e37 : Expr := .pi e27 e36
  let e38 : Expr := .app e30 e10
  let e39 : Expr := .pi e38 e20
  let e40 : Expr := .pi e37 e39
  let e41 : Expr := .pi e32 e40
  let e42 : Expr := .pi e29 e41
  let e43 : Expr := .sort (.max (.param 0) (.succ .zero))
  have h1 : CoreSoundness.Check E e27 e0 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  let e44 : Expr := .sort (.succ .zero)
  have h2 : CoreSoundness.Check E e3 e44 := CoreSoundness.Check.check_sort _ ⟨rfl,rfl⟩
  have h3 : CoreSoundness.Check E e28 e43 := piCheck (a := e27) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by shiftedImax) rfl rfl
  have h4 : CoreSoundness.Check E e29 e43 := piCheck (a := e27) (b := e28) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by shiftedImax) rfl rfl
  let e45 : Expr := .fvar 1 e29
  let e46 : Expr := .app e30 e45
  let e47 : Expr := .pi e46 e3
  let e48 : Expr := .app e33 e45
  let e49 : Expr := .app e48 e1
  let e50 : Expr := .app e2 e49
  let e51 : Expr := .pi e27 e50
  let e52 : Expr := .pi e46 e20
  let e53 : Expr := .pi e51 e52
  let e54 : Expr := .pi e47 e53
  let e55 : Expr := .pi e29 e0
  let e56 : Expr := .pi e5 e0
  let e57 : Expr := .pi e0 e56
  have h5 : CoreSoundness.Check E e6 e57 := quotCheck dep (by decide)
  have h6 : CoreSoundness.Check E e30 e55 := appCheck (a := e0) (b := e56) h5 h1 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h7 : CoreSoundness.Check E e45 e29 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h8 : CoreSoundness.Check E e46 e0 := appCheck (a := e29) (b := e0) h6 h7 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h9 : CoreSoundness.Check E e47 e43 := piCheck (a := e46) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h8 h2 (by shiftedImax) rfl rfl
  let e58 : Expr := .fvar 2 e47
  let e59 : Expr := .app e58 e49
  let e60 : Expr := .pi e27 e59
  let e61 : Expr := .app e58 e1
  let e62 : Expr := .pi e46 e61
  let e63 : Expr := .pi e60 e62
  let e64 : Expr := .fvar 3 e27
  let e65 : Expr := .app e48 e64
  let e66 : Expr := .app e58 e65
  have h10 : CoreSoundness.Check E e58 e47 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  let e67 : Expr := .pi e27 e46
  let e68 : Expr := .app e30 e2
  let e69 : Expr := .pi e27 e68
  let e70 : Expr := .pi e29 e69
  let e71 : Expr := .app e6 e10
  let e72 : Expr := .app e71 e2
  let e73 : Expr := .pi e2 e72
  let e74 : Expr := .pi e5 e73
  let e75 : Expr := .pi e0 e74
  have h11 : CoreSoundness.Check E e11 e75 := mkCheck dep rfl
  have h12 : CoreSoundness.Check E e33 e70 := appCheck (a := e0) (b := e74) h11 h1 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h13 : CoreSoundness.Check E e48 e67 := appCheck (a := e29) (b := e69) h12 h7 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h14 : CoreSoundness.Check E e64 e27 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h15 : CoreSoundness.Check E e65 e46 := appCheck (a := e27) (b := e46) h13 h14 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h16 : CoreSoundness.Check E e66 e3 := appCheck (a := e46) (b := e3) h10 h15 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h17 : CoreSoundness.Check E e60 e3 := piCheck (a := e27) (b := e59) (u := (.param 0)) (v := .zero) (w := .zero) h1 h16 (by shiftedImax) rfl rfl
  let e76 : Expr := .fvar 3 e46
  let e77 : Expr := .app e58 e76
  have h18 : CoreSoundness.Check E e76 e46 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h19 : CoreSoundness.Check E e77 e3 := appCheck (a := e46) (b := e3) h10 h18 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h20 : CoreSoundness.Check E e62 e3 := piCheck (a := e46) (b := e61) (u := (.param 0)) (v := .zero) (w := .zero) h8 h19 (by shiftedImax) rfl rfl
  have h21 : CoreSoundness.Check E e63 e3 := piCheck (a := e60) (b := e62) (u := .zero) (v := .zero) (w := .zero) h17 h20 (by shiftedImax) rfl rfl
  have h22 : CoreSoundness.Check E e54 e3 := piCheck (a := e47) (b := e53) (u := (.max (.param 0) (.succ .zero))) (v := .zero) (w := .zero) h9 h21 (by shiftedImax) rfl rfl
  have h23 : CoreSoundness.Check E e42 e3 := piCheck (a := e29) (b := e41) (u := (.max (.param 0) (.succ .zero))) (v := .zero) (w := .zero) h4 h22 (by shiftedImax) rfl rfl
  have h24 : CoreSoundness.Check E e25 e3 := piCheck (a := e0) (b := e24) (u := (.succ (.param 0))) (v := .zero) (w := .zero) h0 h23 (by shiftedImax) rfl rfl
  exact h24

def templateType : Part → Expr
  | .former => .sort (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))
  | .ctor => .sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))
  | .lift => .sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))
  | .ind => .sort .zero

theorem checkable (k : Part) (E : Environment) {ds : RecursorRows.Declarations}
    (eq : k = .lift → ∃ q, E.constType 0 1 (eqTypeAt (.param 0)) q)
    (quot : k ≠ .former → ∃ q, E.constType 3 1 (template 0 3 4 .former) q)
    (mk : k = .ind → ∃ q, E.constType 4 1 (template 0 3 4 .ctor) q) :
    Core.Check E ds (template 0 3 4 k) (templateType k) := by
  apply Core.Recursive.fullLegacy (f := .check _ _)
  change CoreSoundness.Check E _ _
  have dep : Dependencies E k := ⟨eq,quot,mk⟩
  cases k with
  | former => exact formerChecked dep
  | ctor => exact ctorChecked dep
  | lift => exact liftChecked dep
  | ind => exact indChecked dep

end VLean.Core.Admission.QuotientPackage.Shifted

namespace VLean.TermAdmission.QuotientHistoryExample
open Core Core.Admission Core.Families CoreSoundness
open Core.Admission.QuotientPackage (Part template memberName)
open Core.Families.Example.Equality (block)

/-- Quot, Quot.mk, Quot.lift and Quot.ind read Eq, Quot and Quot.mk at slots 0, 3 and 4. -/
def decl (i : Nat) (k : Part) : QuotientEntry := ⟨i,k,0,3,4⟩

abbrev h0 : List Declaration := [.family block]
abbrev h1 : List Declaration := .quotient (decl 3 .former) :: h0
abbrev h2 : List Declaration := .quotient (decl 4 .ctor) :: h1
abbrev h3 : List Declaration := .quotient (decl 5 .lift) :: h2
abbrev h4 : List Declaration := .quotient (decl 6 .ind) :: h3

abbrev c0 : Context := published (Reserved.roles (canonical [])) empty block
abbrev c1 : Context := publishQuotient c0 (decl 3 .former)
abbrev c2 : Context := publishQuotient c1 (decl 4 .ctor)
abbrev c3 : Context := publishQuotient c2 (decl 5 .lift)
abbrev c4 : Context := publishQuotient c3 (decl 6 .ind)

private theorem eqEntryType : c0.1.constType 0 1 QuotientPackage.eqType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩

/-- Only slots 0, 1 and 2 carry types after Eq. -/
private theorem freshAfterEq (i : Nat) (high : 2 < i) : Fresh c0 i := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> (subst eq; exact absurd high (by decide))

private theorem former : QuotientStep (canonical h0) c0 (decl 3 .former) c1 := by
  apply QuotientStep.admit
  · exact freshAfterEq 3 (by decide)
  · rfl
  · decide
  · exact ⟨_,eqEntryType⟩
  · exact fun h => (h rfl).elim
  · intro h; cases h
  · exact ⟨_,QuotientPackage.Shifted.checkable .former _ (by intro h; cases h) (by intro h; exact (h rfl).elim)
      (by intro h; cases h)⟩
  · intro h; cases h

private theorem ctor : QuotientStep (canonical h1) c1 (decl 4 .ctor) c2 := by
  apply QuotientStep.admit
  · rintro n t q (old | ⟨h,_⟩)
    · exact freshAfterEq 4 (by decide) _ _ _ old
    · cases h
  · rfl
  · decide
  · exact ⟨_,.inl eqEntryType⟩
  · intro; decide
  · intro h; cases h
  · exact ⟨_,QuotientPackage.Shifted.checkable .ctor _ (by intro h; cases h) (fun _ => ⟨0,.inr ⟨rfl,rfl,rfl⟩⟩)
      (by intro h; cases h)⟩
  · intro h; cases h

private theorem lift : QuotientStep (canonical h2) c2 (decl 5 .lift) c3 := by
  apply QuotientStep.admit
  · rintro n t q ((old | ⟨h,_⟩) | ⟨h,_⟩)
    · exact freshAfterEq 5 (by decide) _ _ _ old
    all_goals cases h
  · rfl
  · decide
  · exact ⟨_,.inl (.inl eqEntryType)⟩
  · intro; decide
  · intro h; cases h
  · exact ⟨_,QuotientPackage.Shifted.checkable .lift _ (fun _ => ⟨0,.inl (.inl eqEntryType)⟩)
      (fun _ => ⟨0,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩) (by intro h; cases h)⟩
  · exact fun _ => ⟨by decide,rfl,0,.inr ⟨rfl,rfl,rfl⟩⟩

private theorem ind : QuotientStep (canonical h3) c3 (decl 6 .ind) c4 := by
  apply QuotientStep.admit
  · rintro n t q (((old | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩)
    · exact freshAfterEq 6 (by decide) _ _ _ old
    all_goals cases h
  · rfl
  · decide
  · exact ⟨_,.inl (.inl (.inl eqEntryType))⟩
  · intro; decide
  · intro; decide
  · exact ⟨_,QuotientPackage.Shifted.checkable .ind _ (by intro h; cases h)
      (fun _ => ⟨0,.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))⟩)
      (fun _ => ⟨0,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩)⟩
  · intro h; cases h

theorem quotientHistory : Admits h4 c4 :=
  .quotient (.quotient (.quotient (.quotient ReservedEquality.reaches (by unfold NewNames; decide) former)
    (by unfold NewNames; decide) ctor) (by unfold NewNames; decide) lift) (by unfold NewNames; decide) ind


/-! A definition at slot 7 proves `Quot.mk r Prop = Quot.mk r Prop` through
Quot.ind, with carrier `Sort 1`, relation `Eq.{2} (Sort 1)` and motive
`fun q => q = q`. Its type is the motive applied to the representative after beta. -/

open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck atIndex)
open CoreSoundness.IotaWitness (spine)

def two : Level := .succ (.succ .zero)
def carrier : Expr := .sort (.succ .zero)
def relation : Expr := .app (.const 0 [two]) carrier
def quotient : Expr := .app (.app (.const 3 [two]) carrier) relation
def mkHead : Expr := .app (.app (.const 4 [two]) carrier) relation
def representative : Expr := .app mkHead (.sort .zero)
def eqOn (x y : Expr) : Expr := .app (.app (.app (.const 0 [two]) quotient) x) y
def motive : Expr := .lam quotient (eqOn (.bvar 0) (.bvar 0))
def minor : Expr := .lam carrier (.app (.app (.const 1 [two]) quotient) (.app mkHead (.bvar 0)))
def body : Expr := .app (.app (.app (.app (.app (.const 6 [two]) carrier) relation) motive) minor) representative
def statement : Expr := eqOn representative representative
def reflexivity : Expr := .app (.app (.const 1 [two]) quotient) representative
def byInd : Point := ⟨7,.str .anonymous "quotIndRefl",0,statement,.definition body⟩

abbrev h5 : List Declaration := .point byInd :: h4
abbrev c5 : Context := publishPoint c4 byInd

-- Replace universe parameter 0 in the template fragment.
def instTwo : Expr → Expr
  | .sort (.param 0) => .sort two
  | .const c [.param 0] => .const c [two]
  | .app a b => .app (instTwo a) (instTwo b)
  | .pi a b => .pi (instTwo a) (instTwo b)
  | e => e

private theorem eqHit : c4.1.constType 0 1 QuotientPackage.eqType 0 := .inl (.inl (.inl (.inl eqEntryType)))
private theorem reflHit : c4.1.constType 1 1 Core.Families.Example.Equality.constructorType 0 :=
  .inl (.inl (.inl (.inl (.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩))))
private theorem quotHit : c4.1.constType 3 1 (template 0 3 4 .former) 0 := .inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩)))
private theorem mkHit : c4.1.constType 4 1 (template 0 3 4 .ctor) 0 := .inl (.inl (.inr ⟨rfl,rfl,rfl⟩))
private theorem indHit : c4.1.constType 6 1 (template 0 3 4 .ind) 0 := .inr ⟨rfl,rfl,rfl⟩

private theorem eqInst : LInstS QuotientPackage.eqType [two] (instTwo QuotientPackage.eqType) := by shiftedLevels
private theorem reflInst : LInstS Core.Families.Example.Equality.constructorType [two]
    (instTwo Core.Families.Example.Equality.constructorType) := by shiftedLevels
private theorem quotInst : LInstS (template 0 3 4 .former) [two] (instTwo (template 0 3 4 .former)) := by shiftedLevels
private theorem mkInst : LInstS (template 0 3 4 .ctor) [two] (instTwo (template 0 3 4 .ctor)) := by shiftedLevels
private theorem indInst : LInstS (template 0 3 4 .ind) [two] (instTwo (template 0 3 4 .ind)) := by shiftedLevels

private theorem constAt {i : Nat} {t out : Expr} (hit : c4.1.constType i 1 t 0) (inst : LInstS t [two] out)
    (lc : out.lbr = 0) : Core.Check c4.1 c4.2 (.const i [two]) out :=
  baseFull (.check_const i 1 0 [two] t out rfl hit inst ⟨rfl,lc⟩)

private theorem checkCarrier : Core.Check c4.1 c4.2 carrier (.sort two) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
private theorem checkProp : Core.Check c4.1 c4.2 (.sort .zero) carrier := baseFull (.check_sort _ ⟨rfl,rfl⟩)

private theorem checkRelation : Core.Check c4.1 c4.2 relation (.pi carrier (.pi carrier (.sort .zero))) :=
  appCheck (Γ := c4) (B := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (constAt eqHit eqInst rfl) checkCarrier
    rfl (by decide) ⟨rfl,rfl⟩

private theorem checkQuotient : Core.Check c4.1 c4.2 quotient (.sort two) := by
  have f := appCheck (Γ := c4) (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.sort two))
    (constAt quotHit quotInst rfl) checkCarrier rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c4) (B := .sort two) f checkRelation rfl (by decide) ⟨rfl,rfl⟩

private theorem checkMk : Core.Check c4.1 c4.2 mkHead (.pi carrier quotient) := by
  have f := appCheck (Γ := c4) (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
      (.pi (.bvar 1) (.app (.app (.const 3 [two]) (.bvar 2)) (.bvar 1))))
    (constAt mkHit mkInst rfl) checkCarrier rfl (by decide) ⟨rfl,rfl⟩
  exact appCheck (Γ := c4) (B := .pi carrier (.app (.app (.const 3 [two]) carrier) (.bvar 1)))
    f checkRelation rfl (by decide) ⟨rfl,rfl⟩

private theorem checkMkAt {x : Expr} (hx : Core.Check c4.1 c4.2 x carrier) (lx : x.lbr = 0) :
    Core.Check c4.1 c4.2 (.app mkHead x) quotient :=
  appCheck (Γ := c4) (B := quotient) checkMk hx lx (by decide)
    ⟨by simp [Expr.lbr,mkHead,relation,carrier,lx],rfl⟩

private theorem checkRepresentative : Core.Check c4.1 c4.2 representative quotient :=
  checkMkAt checkProp rfl

private theorem checkEqOn {x y : Expr} (hx : Core.Check c4.1 c4.2 x quotient) (hy : Core.Check c4.1 c4.2 y quotient)
    (lx : x.lbr = 0) (ly : y.lbr = 0) : Core.Check c4.1 c4.2 (eqOn x y) (.sort .zero) := by
  have f := appCheck (Γ := c4) (B := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))
    (constAt eqHit eqInst rfl) checkQuotient rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := c4) (B := .pi quotient (.sort .zero)) f hx lx (by decide)
    ⟨by simp [Expr.lbr,quotient,relation,carrier,lx],rfl⟩
  exact appCheck (Γ := c4) (B := .sort .zero) g hy ly (by decide)
    ⟨by simp [Expr.lbr,quotient,relation,carrier,lx,ly],rfl⟩

private theorem checkStatement : Core.Check c4.1 c4.2 statement (.sort .zero) :=
  checkEqOn checkRepresentative checkRepresentative rfl rfl

private theorem scope (a : Expr) : AbstractionScope [.fvar 0 a] 0 := .snoc [] 0 a (.nil 1)

private theorem checkMotive : Core.Check c4.1 c4.2 motive (.pi quotient (.sort .zero)) :=
  baseFull (.check_lam _ _ (eqOn (.fvar 0 quotient) (.fvar 0 quotient)) (.sort .zero) (.sort .zero) _ 0 two
    (by decide) (plugCorrect _ rfl _ _ (by decide)) checkQuotient (.inl rfl)
    (checkEqOn (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl rfl)
    (.abs_skip _ _ _ _ (scope _) (by decide)) (by decide) ⟨rfl,rfl⟩)

private def minorType : Expr := .pi carrier (eqOn (.app mkHead (.bvar 0)) (.app mkHead (.bvar 0)))
private def minorExpected : Expr := .pi carrier (.app motive (.app mkHead (.bvar 0)))

private theorem checkMinor : Core.Check c4.1 c4.2 minor minorType := by
  let x : Expr := .fvar 0 carrier
  have refl := appCheck (Γ := c4)
    (B := .pi (.bvar 0) (.app (.app (.app (.const 0 [two]) (.bvar 1)) (.bvar 0)) (.bvar 0)))
    (constAt reflHit reflInst rfl) checkQuotient rfl (by decide) ⟨rfl,rfl⟩
  have opened : Core.Check c4.1 c4.2 (.app (.app (.const 1 [two]) quotient) (.app mkHead x))
      (eqOn (.app mkHead x) (.app mkHead x)) :=
    appCheck (Γ := c4) (B := eqOn (.bvar 0) (.bvar 0)) refl
      (checkMkAt (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl) rfl (by decide) ⟨rfl,rfl⟩
  have hit : Abs x [x] 0 0 (.bvar 0) := .abs_hit 0 0 carrier [x] 0 0 (scope _) (.get_last [] _ _ rfl)
  have mk : Abs (.app mkHead x) [x] 0 0 (.app mkHead (.bvar 0)) :=
    .abs_app _ _ _ _ _ _ _ (scope _) (.abs_skip _ _ _ _ (scope _) (by decide)) hit
  have closing : Abs (eqOn (.app mkHead x) (.app mkHead x)) [x] 0 0 (eqOn (.app mkHead (.bvar 0)) (.app mkHead (.bvar 0))) :=
    .abs_app _ _ _ _ _ _ _ (scope _) (.abs_app _ _ _ _ _ _ _ (scope _)
      (.abs_skip _ _ _ _ (scope _) (by decide)) mk) mk
  exact baseFull (.check_lam _ _ _ _ _ _ 0 two (by decide) (plugCorrect _ rfl _ _ (by decide))
    checkCarrier (.inl rfl) opened closing (by decide) ⟨rfl,rfl⟩)

private theorem eqShape (x y : Expr) : Shape c4.1 (eqOn x y) :=
  .shape_const _ 0 [two] [quotient,x,y] (spine 0 [two] [quotient,x,y]) rfl
    (fun h => (h (by decide)).elim) (fun h => absurd h (by decide))

private theorem appClosed {x : Expr} (lx : x.lbr = 0) : (Expr.app motive x).lbr = 0 := by
  simp only [Expr.lbr,lx] <;> decide

private theorem eqOnClosed {x : Expr} (lx : x.lbr = 0) : (eqOn x x).lbr = 0 := by
  simp only [eqOn,Expr.lbr,lx] <;> decide

private theorem motiveBeta {x : Expr} (lx : x.lbr = 0) (strict mode : Bool) (output : mode = false ∨ strict = true) :
    Core.DefEq c4.1 c4.2 (.app motive x) (eqOn x x) mode := by
  have red : Core.Red c4.1 c4.2 (.app motive x) (eqOn x x) :=
    Core.Recursive.beta lx (by decide) ⟨appClosed lx,eqOnClosed lx⟩
  exact baseFull (.defeq_red _ _ _ strict mode false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => eqShape x x) ⟨appClosed lx,eqOnClosed lx,output⟩)

private theorem minorConversion : Core.DefEq c4.1 c4.2 minorType minorExpected true := by
  let x : Expr := .fvar 0 carrier
  have bodies : Core.DefEq c4.1 c4.2 (eqOn (.app mkHead x) (.app mkHead x)) (.app motive (.app mkHead x)) true :=
    baseFull (.defeq_symm _ _ true true (motiveBeta rfl true true (.inr rfl)) ⟨rfl,rfl,.inr rfl⟩)
  exact baseFull (.defeq_pi _ _ _ _ _ _ 0 true true (fun h => (h rfl).elim) (by decide) (by decide)
    (plugCorrect _ rfl _ _ (by decide)) (plugCorrect _ rfl _ _ (by decide)) (fun _ => bodies) ⟨rfl,rfl,.inr rfl⟩)

theorem checkBody : Core.Check c4.1 c4.2 body (.app motive representative) := by
  have f := appCheck (Γ := c4)
    (B := .pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.pi (.pi (.app (.app (.const 3 [two]) (.bvar 1)) (.bvar 0)) (.sort .zero))
      (.pi (.pi (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const 4 [two]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
        (.pi (.app (.app (.const 3 [two]) (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))
    (constAt indHit indInst rfl) checkCarrier rfl (by decide) ⟨rfl,rfl⟩
  have g := appCheck (Γ := c4)
    (B := .pi (.pi (.app (.app (.const 3 [two]) carrier) (.bvar 0)) (.sort .zero))
      (.pi (.pi carrier (.app (.bvar 1) (.app (.app (.app (.const 4 [two]) carrier) (.bvar 2)) (.bvar 0))))
        (.pi (.app (.app (.const 3 [two]) carrier) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))
    f checkRelation rfl (by decide) ⟨rfl,rfl⟩
  have j := appCheck (Γ := c4)
    (B := .pi (.pi carrier (.app (.bvar 1) (.app mkHead (.bvar 0)))) (.pi quotient (.app (.bvar 2) (.bvar 0))))
    g checkMotive rfl (by decide) ⟨rfl,rfl⟩
  have k : Core.Check c4.1 c4.2 (.app (.app (.app (.app (.const 6 [two]) carrier) relation) motive) minor)
      (.pi quotient (.app motive (.bvar 0))) :=
    baseFull (.check_app _ _ _ minorExpected _ _ _ j (.inl rfl) checkMinor (fun _ => minorConversion)
      (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)
  exact appCheck (Γ := c4) (B := .app motive (.bvar 0)) k checkRepresentative rfl (by decide) ⟨rfl,rfl⟩

theorem bodyConverts : Converts c4 (.app motive representative) statement :=
  .inr (motiveBeta rfl false false (.inl rfl))

private theorem byIndStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical h4) p = true)
    c4 byInd c5 := by
  refine .admit ?_ (fun p => (of_decide_eq_false (by decide) p).elim) ⟨rfl,rfl,by decide⟩ .zero
    ⟨_,checkStatement,.inl rfl⟩ ?_ ?_
  · rintro n t q ((((old | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩) | ⟨h,_⟩)
    · exact freshAfterEq 7 (by decide) _ _ _ old
    all_goals cases h
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,bodyConverts⟩
  · intro v bad; cases bad

theorem history : Admits h5 c5 := .point quotientHistory (by unfold NewNames; decide) byIndStep.dispatch

/-- Quot.ind fires on the constructor and beta yields Eq.refl at the representative. -/
theorem reduces : Core.Red c5.1 c5.2 body reflexivity := by
  let w : QuotientRows.Row := {
    elim := 6, ctor := 4, recProvider := 0, ctorProvider := 0, first := [two], ctorLevels := [two]
    args := [carrier,relation,motive,minor,representative], «prefix» := [carrier,relation,motive,minor]
    tail := [], ctorArgs := [carrier,relation,.sort .zero], major := representative
    constructorApp := representative, fn := minor, x := .sort .zero }
  have fire : Core.Red c5.1 c5.2 body (.app minor (.sort .zero)) := by
    apply Core.Recursive.deriveFull
    apply Core.Recursive.FullRow.ind
    apply QuotientRows.Induction.red_quot_ind w
    · exact ⟨rfl,rfl,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨rfl,rfl,.inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩)))⟩
    · rfl
    · exact .inl rfl
    · exact ⟨carrier,carrier,relation,relation,atIndex rfl,atIndex rfl,fun ne => (ne rfl).elim,
        atIndex rfl,atIndex rfl,fun ne => (ne rfl).elim⟩
    · exact ⟨spine 6 [two] w.args,rfl,rfl,atIndex rfl,.inl rfl,spine 4 [two] w.ctorArgs,rfl,atIndex rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact baseFull (.red_trans _ _ _ fire (Core.Recursive.beta rfl (by decide) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩)

theorem witness :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      h.declarations = [.point byInd,.quotient (decl 6 .ind),.quotient (decl 5 .lift),
        .quotient (decl 4 .ctor),.quotient (decl 3 .former),.family block] ∧
      canonical h.declarations 3 = some ConLeche.quotName ∧
      canonical h.declarations 4 = some ConLeche.quotMkName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      canonical h.declarations 6 = some ConLeche.quotIndName ∧
      Core.Red Γ.1 Γ.2 body reflexivity ∧ ∃ q, Γ.1.constValue 7 body q :=
  ⟨c5,⟨h5,history⟩,rfl,by decide,by decide,by decide,by decide,reduces,0,.inr ⟨rfl,rfl⟩⟩

end VLean.TermAdmission.QuotientHistoryExample
