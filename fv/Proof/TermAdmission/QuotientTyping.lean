import Proof.CoreSoundness.FamilyEmbedding
import Spec.Rules.QuotientDeclarations

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.Core VLean.CoreSoundness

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

private theorem eqLevels (u : Level) : LInstS (eqTypeAt (.param 0)) [u] (eqTypeAt u) := by
  apply LInstS.linsts_pi
  · rfl
  · exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] u _ rfl))
  · exact .linsts_skip _ _ rfl rfl

-- Resolve the universe-free fragments immediately, then follow the stored
-- Pi domains and app children. Only these three shapes occur in the pins.
syntax "qLevels" : tactic
macro_rules | `(tactic| qLevels) => `(tactic|
  first | exact LInstS.linsts_skip _ _ rfl rfl
        | exact LInstS.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
        | apply LInstS.linsts_pi <;> first | rfl | qLevels
        | apply LInstS.linsts_app <;> first | rfl | qLevels
        | apply LInstS.linsts_const <;> first | rfl |
            exact .linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))

private theorem quotLevels : LInstS (template 0 1 2 .former) [.param 0] (template 0 1 2 .former) := by qLevels
private theorem mkLevels : LInstS (template 0 1 2 .ctor) [.param 0] (template 0 1 2 .ctor) := by qLevels

private def Dependencies (E : Environment) (k : Part) : Prop :=
  (k = .lift → ∃ q, E.constType 0 1 (eqTypeAt (.param 0)) q) ∧
  (k ≠ .former → ∃ q, E.constType 1 1 (template 0 1 2 .former) q) ∧
  (k = .ind → ∃ q, E.constType 2 1 (template 0 1 2 .ctor) q)

private theorem eqCheck {k : Part} {E : Environment} (dep : Dependencies E k) (h : k = .lift) :
    CoreSoundness.Check E (.const 0 [.param 1]) (eqTypeAt (.param 1)) := by
  obtain ⟨q,hq⟩ := dep.1 h
  exact .check_const _ _ q _ _ _ rfl hq (eqLevels _) ⟨rfl,rfl⟩

private theorem quotCheck {k : Part} {E : Environment} (dep : Dependencies E k) (h : k ≠ .former) :
    CoreSoundness.Check E (.const 1 [.param 0]) (template 0 1 2 .former) := by
  obtain ⟨q,hq⟩ := dep.2.1 h
  exact .check_const _ _ q _ _ _ rfl hq quotLevels ⟨rfl,rfl⟩

private theorem mkCheck {k : Part} {E : Environment} (dep : Dependencies E k) (h : k = .ind) :
    CoreSoundness.Check E (.const 2 [.param 0]) (template 0 1 2 .ctor) := by
  obtain ⟨q,hq⟩ := dep.2.2 h
  exact .check_const _ _ q _ _ _ rfl hq mkLevels ⟨rfl,rfl⟩

private def peel : Level → Level × Nat
  | .succ u => ((peel u).1,(peel u).2+1)
  | u => (u,0)

private theorem peeled (u : Level) : LOffset u (peel u).1 (peel u).2 := by
  induction u <;> first | exact .loffset_succ _ _ _ (by assumption) | exact .loffset_base _ (by intro z h; cases h)

syntax "orderFact" : tactic
macro_rules | `(tactic| orderFact) => `(tactic|
  solve | refine LLt.llt_offset _ _ _ _ _ (peeled _) (peeled _) ?_; decide
        | refine LLt.llt_zero _ _ _ _ _ (peeled _) (peeled _) ?_; intro h; cases h
        | refine LLt.llt_max _ _ _ _ _ _ _ (peeled _) (peeled _) ?_; first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,_,rfl⟩
        | exact LLt.llt_imax _ _ _ _ _ _ _ (peeled _) (peeled _)
        | refine LLt.llt_param _ _ _ _ _ _ (peeled _) (peeled _) ?_; decide
        | refine LLt.llt_lhs _ _ _ _ false _ _ _ _ (peeled _) (peeled _) ?_; orderFact
        | refine LLt.llt_lhs _ _ _ _ true _ _ _ _ (peeled _) (peeled _) ?_; orderFact
        | refine LLt.llt_rhs _ _ _ _ false _ _ _ (peeled _) (peeled _) ?_; orderFact
        | refine LLt.llt_rhs _ _ _ _ true _ _ _ (peeled _) (peeled _) ?_; orderFact)

syntax "distinctFact" : tactic
macro_rules | `(tactic| distinctFact) => `(tactic| solve | left; orderFact | right; orderFact)

syntax "maxFact" : tactic
macro_rules | `(tactic| maxFact) => `(tactic|
  solve | apply LMaxS.lmax_same | apply LMaxS.lmax_zero_l | apply LMaxS.lmax_zero_r
        | apply LMaxS.lmax_absorb_l; first | exact Or.inl rfl | exact Or.inr rfl
        | apply LMaxS.lmax_absorb_r; first | exact Or.inl rfl | exact Or.inr rfl
        | exact LMaxS.lmax_offset _ _ _ _ _ (peeled _) (peeled _)
        | refine LMaxS.lmax_plain _ _ _ _ _ _ ?_ ?_ (peeled _) (peeled _) ?_ ?_ ?_ <;>
            first | intro h; cases h | distinctFact | trivial | constructor <;> distinctFact)

syntax "imaxFact" : tactic
macro_rules | `(tactic| imaxFact) => `(tactic|
  solve | apply LIMaxS.limax_same | apply LIMaxS.limax_zero_l | apply LIMaxS.limax_zero_r
        | apply LIMaxS.limax_one_l; rfl | apply LIMaxS.limax_pos <;> first | rfl | maxFact
        | apply LIMaxS.limax_plain <;> first | rfl | intro h; cases h | distinctFact)

private theorem formerChecked {E : Environment} (dep : Dependencies E .former) :
    CoreSoundness.Check E (template 0 1 2 .former) (.sort (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) := by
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
  have h3 : CoreSoundness.Check E e11 e14 := piCheck (a := e10) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by imaxFact) rfl rfl
  have h4 : CoreSoundness.Check E e12 e14 := piCheck (a := e10) (b := e11) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by imaxFact) rfl rfl
  have h5 : CoreSoundness.Check E e13 e8 := piCheck (a := e12) (b := e0) (u := (.max (.param 0) (.succ .zero))) (v := (.succ (.param 0))) (w := (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) h4 h0 (by imaxFact) rfl rfl
  have h6 : CoreSoundness.Check E e7 e8 := piCheck (a := e0) (b := e6) (u := (.succ (.param 0))) (v := (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) (w := (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))) h0 h5 (by imaxFact) rfl rfl
  exact h6

private theorem ctorChecked {E : Environment} (dep : Dependencies E .ctor) :
    CoreSoundness.Check E (template 0 1 2 .ctor) (.sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))) := by
  let e0 : Expr := .sort (.param 0)
  let e1 : Expr := .bvar 0
  let e2 : Expr := .bvar 1
  let e3 : Expr := .sort .zero
  let e4 : Expr := .pi e2 e3
  let e5 : Expr := .pi e1 e4
  let e6 : Expr := .const 1 [(.param 0)]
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
  have h3 : CoreSoundness.Check E e16 e23 := piCheck (a := e15) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by imaxFact) rfl rfl
  have h4 : CoreSoundness.Check E e17 e23 := piCheck (a := e15) (b := e16) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by imaxFact) rfl rfl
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
  have h9 : CoreSoundness.Check E e27 e0 := piCheck (a := e15) (b := e26) (u := (.param 0)) (v := (.param 0)) (w := (.param 0)) h1 h8 (by imaxFact) rfl rfl
  have h10 : CoreSoundness.Check E e21 e22 := piCheck (a := e17) (b := e20) (u := (.max (.param 0) (.succ .zero))) (v := (.param 0)) (w := (.imax (.max (.param 0) (.succ .zero)) (.param 0))) h4 h9 (by imaxFact) rfl rfl
  have h11 : CoreSoundness.Check E e12 e13 := piCheck (a := e0) (b := e11) (u := (.succ (.param 0))) (v := (.imax (.max (.param 0) (.succ .zero)) (.param 0))) (w := (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))) h0 h10 (by imaxFact) rfl rfl
  exact h11

private theorem liftChecked {E : Environment} (dep : Dependencies E .lift) :
    CoreSoundness.Check E (template 0 1 2 .lift) (.sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))) := by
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
  let e22 : Expr := .const 1 [(.param 0)]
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
  have h3 : CoreSoundness.Check E e34 e47 := piCheck (a := e33) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by imaxFact) rfl rfl
  have h4 : CoreSoundness.Check E e35 e47 := piCheck (a := e33) (b := e34) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by imaxFact) rfl rfl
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
  have h7 : CoreSoundness.Check E e63 e73 := piCheck (a := e33) (b := e62) (u := (.param 0)) (v := (.param 1)) (w := (.imax (.param 0) (.param 1))) h1 h6 (by imaxFact) rfl rfl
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
  have h20 : CoreSoundness.Check E e95 e3 := piCheck (a := e92) (b := e94) (u := .zero) (v := .zero) (w := .zero) h12 h19 (by imaxFact) rfl rfl
  have h21 : CoreSoundness.Check E e90 e3 := piCheck (a := e33) (b := e89) (u := (.param 0)) (v := .zero) (w := .zero) h1 h20 (by imaxFact) rfl rfl
  have h22 : CoreSoundness.Check E e81 e3 := piCheck (a := e33) (b := e80) (u := (.param 0)) (v := .zero) (w := .zero) h1 h21 (by imaxFact) rfl rfl
  let e99 : Expr := .pi e35 e0
  let e100 : Expr := .pi e5 e0
  let e101 : Expr := .pi e0 e100
  have h23 : CoreSoundness.Check E e22 e101 := quotCheck dep (by decide)
  have h24 : CoreSoundness.Check E e39 e99 := appCheck (a := e0) (b := e100) h23 h1 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h25 : CoreSoundness.Check E e55 e0 := appCheck (a := e35) (b := e0) h24 h8 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h26 : CoreSoundness.Check E e70 e73 := piCheck (a := e55) (b := e62) (u := (.param 0)) (v := (.param 1)) (w := (.imax (.param 0) (.param 1))) h25 h6 (by imaxFact) rfl rfl
  have h27 : CoreSoundness.Check E e82 e73 := piCheck (a := e81) (b := e70) (u := .zero) (v := (.imax (.param 0) (.param 1))) (w := (.imax (.param 0) (.param 1))) h22 h26 (by imaxFact) rfl rfl
  have h28 : CoreSoundness.Check E e72 e73 := piCheck (a := e63) (b := e71) (u := (.imax (.param 0) (.param 1))) (v := (.imax (.param 0) (.param 1))) (w := (.imax (.param 0) (.param 1))) h7 h27 (by imaxFact) rfl rfl
  have h29 : CoreSoundness.Check E e59 e60 := piCheck (a := e6) (b := e58) (u := (.succ (.param 1))) (v := (.imax (.param 0) (.param 1))) (w := (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))) h5 h28 (by imaxFact) rfl rfl
  have h30 : CoreSoundness.Check E e45 e46 := piCheck (a := e35) (b := e44) (u := (.max (.param 0) (.succ .zero))) (v := (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))) (w := (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1))))) h4 h29 (by imaxFact) rfl rfl
  have h31 : CoreSoundness.Check E e30 e31 := piCheck (a := e0) (b := e29) (u := (.succ (.param 0))) (v := (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1))))) (w := (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))) h0 h30 (by imaxFact) rfl rfl
  exact h31

private theorem indChecked {E : Environment} (dep : Dependencies E .ind) :
    CoreSoundness.Check E (template 0 1 2 .ind) (.sort .zero) := by
  let e0 : Expr := .sort (.param 0)
  let e1 : Expr := .bvar 0
  let e2 : Expr := .bvar 1
  let e3 : Expr := .sort .zero
  let e4 : Expr := .pi e2 e3
  let e5 : Expr := .pi e1 e4
  let e6 : Expr := .const 1 [(.param 0)]
  let e7 : Expr := .app e6 e2
  let e8 : Expr := .app e7 e1
  let e9 : Expr := .pi e8 e3
  let e10 : Expr := .bvar 2
  let e11 : Expr := .const 2 [(.param 0)]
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
  have h3 : CoreSoundness.Check E e28 e43 := piCheck (a := e27) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h1 h2 (by imaxFact) rfl rfl
  have h4 : CoreSoundness.Check E e29 e43 := piCheck (a := e27) (b := e28) (u := (.param 0)) (v := (.max (.param 0) (.succ .zero))) (w := (.max (.param 0) (.succ .zero))) h1 h3 (by imaxFact) rfl rfl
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
  have h9 : CoreSoundness.Check E e47 e43 := piCheck (a := e46) (b := e3) (u := (.param 0)) (v := (.succ .zero)) (w := (.max (.param 0) (.succ .zero))) h8 h2 (by imaxFact) rfl rfl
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
  have h17 : CoreSoundness.Check E e60 e3 := piCheck (a := e27) (b := e59) (u := (.param 0)) (v := .zero) (w := .zero) h1 h16 (by imaxFact) rfl rfl
  let e76 : Expr := .fvar 3 e46
  let e77 : Expr := .app e58 e76
  have h18 : CoreSoundness.Check E e76 e46 := CoreSoundness.Check.check_fvar _ _ ⟨rfl,rfl⟩
  have h19 : CoreSoundness.Check E e77 e3 := appCheck (a := e46) (b := e3) h10 h18 rfl (by decide) rfl ⟨rfl,rfl⟩
  have h20 : CoreSoundness.Check E e62 e3 := piCheck (a := e46) (b := e61) (u := (.param 0)) (v := .zero) (w := .zero) h8 h19 (by imaxFact) rfl rfl
  have h21 : CoreSoundness.Check E e63 e3 := piCheck (a := e60) (b := e62) (u := .zero) (v := .zero) (w := .zero) h17 h20 (by imaxFact) rfl rfl
  have h22 : CoreSoundness.Check E e54 e3 := piCheck (a := e47) (b := e53) (u := (.max (.param 0) (.succ .zero))) (v := .zero) (w := .zero) h9 h21 (by imaxFact) rfl rfl
  have h23 : CoreSoundness.Check E e42 e3 := piCheck (a := e29) (b := e41) (u := (.max (.param 0) (.succ .zero))) (v := .zero) (w := .zero) h4 h22 (by imaxFact) rfl rfl
  have h24 : CoreSoundness.Check E e25 e3 := piCheck (a := e0) (b := e24) (u := (.succ (.param 0))) (v := .zero) (w := .zero) h0 h23 (by imaxFact) rfl rfl
  exact h24

def templateType : Part → Expr
  | .former => .sort (.max (.max (.param 0) (.succ .zero)) (.succ (.param 0)))
  | .ctor => .sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.param 0)))
  | .lift => .sort (.imax (.succ (.param 0)) (.imax (.max (.param 0) (.succ .zero)) (.imax (.succ (.param 1)) (.imax (.param 0) (.param 1)))))
  | .ind => .sort .zero

theorem templateCheckable (k : Part) (E : Environment) {ds : RecursorRows.Declarations}
    (eq : k = .lift → ∃ q, E.constType 0 1 (eqTypeAt (.param 0)) q)
    (quot : k ≠ .former → ∃ q, E.constType 1 1 (template 0 1 2 .former) q)
    (mk : k = .ind → ∃ q, E.constType 2 1 (template 0 1 2 .ctor) q) :
    Checked.Check E ds (template 0 1 2 k) (templateType k) := by
  apply CoreSoundness.Recursive.fullLegacy (f := .check _ _)
  change CoreSoundness.Check E _ _
  have dep : Dependencies E k := ⟨eq,quot,mk⟩
  cases k with
  | former => exact formerChecked dep
  | ctor => exact ctorChecked dep
  | lift => exact liftChecked dep
  | ind => exact indChecked dep

end VLean.AdmissionSoundness.QuotientPackage
