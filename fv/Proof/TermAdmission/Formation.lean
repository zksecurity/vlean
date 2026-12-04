import Proof.CoreSoundness.Solution

set_option autoImplicit false

namespace VLean.AdmissionSoundness

open VLean.Core VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory ConLeche.SetModel

variable {tables : RecursorRows.Declarations}

structure Typing (env : Environment) (tables : RecursorRows.Declarations) (ty v : Expr) (hasBody : Prop) : Prop where
  formation : ∃ T u, Checked.Check env tables ty T ∧ (T = .sort u ∨ Checked.Red env tables T (.sort u))
  body : hasBody → ∃ T, Checked.Check env tables v T ∧ (T = ty ∨ Checked.DefEq env tables T ty false)

variable {V : Type _} [ConLeche.SetTheory V] {env : Environment} {n : Names} {E : ConLeche.Env}
variable {ty v : Expr} {nonax : Prop}

theorem checkedScope (m : EnvModel V E) (φ : ConLeche.Name → Nat)
    (ag : CoreSoundness.Recursive.Agreements env tables n E) {e t : Expr}
    (h : Checked.Check env tables e t) : ∀ P, Scoped P e → Scoped P t :=
  (CoreSoundness.Recursive.fullSound (φ := φ) m ag.environment ag.projection
    ag.projectionBodies ag.structureEta ag.recursor ag.recursorDomain ag.recursorK
    ag.quotientLift ag.quotientInd (f := .check e t) h).1

theorem formedInUniverse (m : EnvModel V E) (ag : CoreSoundness.Recursive.Agreements env tables n E)
    {T : Expr} {u : Level} (ct : Checked.Check env tables ty T)
    (rt : T = .sort u ∨ Checked.Red env tables T (.sort u))
    (tyFv : ty.fvb = 0) (tyLb : ty.lbr = 0) (φ : ConLeche.Name → Nat) :
    WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id ty) ∧
      evalS m.M φ (term n id ty) ∈ˢ univ ((level n u).eval φ) := by
  obtain ⟨red, _, check, _⟩ := soundnessAtDepth V env tables n E m φ ag 0
  have sc := closedScope (P := fun i => i < 0) ty tyFv
  obtain ⟨fr,leaves⟩ := closedFrame n id 0 ty tyFv tyLb
  have placed : FvarsOk m.M φ ConLeche.σ₀ (term n id ty) := by
    intro l hl; have := leaves (.sort .zero) l hl; simp [ConLeche.Expr.fvarLeaves] at this
  obtain ⟨ft,sub,sem⟩ := check _ _ ct sc fr
  obtain ⟨wt,wT,mem⟩ := sem _ placed
  have pp : FvarsOk m.M φ ConLeche.σ₀ (term n id T) := fun l hl => placed l (sub l hl)
  have st : eval m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id T) = univ ((level n u).eval φ) := by
    rcases rt with rfl | hr
    · rfl
    · exact ((red _ _ hr (checkedScope m φ ag ct _ sc) ft).2.2 _ pp wT.1 wT.2.ne_pt).2
  rw [st] at mem
  exact ⟨wt,mem⟩

theorem pointSemantics (m : EnvModel V E) (ag : CoreSoundness.Recursive.Agreements env tables n E)
    (typed : Typing env tables ty v nonax) (tyFv : ty.fvb = 0) (tyLb : ty.lbr = 0)
    (bodyClosed : nonax → v.fvb = 0 ∧ v.lbr = 0) (φ : ConLeche.Name → Nat) :
    WellDenotedTy m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id ty) ∧
    (nonax → WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id v) ∧
      eval m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id v) ∈ˢ eval m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id ty)) := by
  obtain ⟨_, eq, check, _⟩ := soundnessAtDepth V env tables n E m φ ag 0
  obtain ⟨T,u,ct,rt⟩ := typed.formation
  obtain ⟨wt,mem⟩ := formedInUniverse m ag ct rt tyFv tyLb φ
  have sc := closedScope (P := fun i => i < 0) ty tyFv
  obtain ⟨fr,leaves⟩ := closedFrame n id 0 ty tyFv tyLb
  have placed : FvarsOk m.M φ ConLeche.σ₀ (term n id ty) := by
    intro l hl; have := leaves (.sort .zero) l hl; simp [ConLeche.Expr.fvarLeaves] at this
  have wty := IsTy_of_mem_univ mem
  refine ⟨⟨wt,wty⟩, ?_⟩
  intro h
  obtain ⟨U,cv,conv⟩ := typed.body h
  have sv := closedScope (P := fun i => i < 0) v (bodyClosed h).1
  obtain ⟨fv,lv⟩ := closedFrame n id 0 v (bodyClosed h).1 (bodyClosed h).2
  have pv : FvarsOk m.M φ ConLeche.σ₀ (term n id v) := by
    intro l hl; have := lv (.sort .zero) l hl; simp [ConLeche.Expr.fvarLeaves] at this
  obtain ⟨fU,sU,semV⟩ := check _ _ cv sv fv
  obtain ⟨wv,wU,mv⟩ := semV _ pv
  refine ⟨wv, ?_⟩
  rcases conv with rfl | he
  · exact mv
  · exact (eq _ _ _ he (checkedScope m φ ag cv _ sv) sc fU fr _ (fun l hl => pv l (sU l hl)) placed
      wU.1 wt wU.2.ne_pt wty.ne_pt) ▸ mv


theorem proofBodyAtZero (m : EnvModel V E) (ag : CoreSoundness.Recursive.Agreements env tables n E)
    {T : Expr} {u : Level} (ct : Checked.Check env tables ty T)
    (rt : T = .sort u ∨ Checked.Red env tables T (.sort u)) (hz : u.isZero = true)
    (typed : Typing env tables ty v True) (tyFv : ty.fvb = 0) (tyLb : ty.lbr = 0)
    (vFv : v.fvb = 0) (vLb : v.lbr = 0) (φ : ConLeche.Name → Nat) :
    evalS m.M φ (term n id v) = pt := by
  have zero {l : Level} (h : l.isZero = true) : (level n l).eval φ = 0 := by
    induction l with
    | zero => rfl
    | param | succ => contradiction
    | max a b ha hb =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      simp only [level, ConLeche.Level.eval, ha hl, hb hr, Nat.max_self]
    | imax a b ha hb =>
      simp only [level, ConLeche.Level.eval, hb h, ↓reduceIte]
  have hm := (formedInUniverse m ag ct rt tyFv tyLb φ).2
  rw [zero hz] at hm
  exact mem_univ_zero hm (((pointSemantics m ag typed tyFv tyLb (fun _ => ⟨vFv,vLb⟩) φ).2 trivial).2)

end VLean.AdmissionSoundness
