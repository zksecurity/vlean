import Proof.CoreSoundness.Natural
import Proof.CoreSoundness.Scope
import Proof.CoreSoundness.UniverseSubstitution
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Rules.InferSound

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche (ρ₀)

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
variable {φ : ConLeche.Name → Nat}

private theorem numberEval (φ : ConLeche.Name → Nat) (k : Nat) :
    (numberLevel k).eval φ = k := by
  induction k <;> simp_all [numberLevel, ConLeche.Level.eval]

private theorem evalView (e : ConLeche.Expr) (σ ρ : Nat → V) :
    (atAssignment φ e).eval M φ σ ρ = e.eval M φ σ ρ := by
  induction e generalizing ρ <;> simp_all [atAssignment, ConLeche.Expr.eval, numberEval,
    List.map_map, Function.comp_def]

private theorem wdView (e : ConLeche.Expr) (σ ρ : Nat → V) :
    WellDenoted M φ σ ρ (atAssignment φ e) ↔ WellDenoted M φ σ ρ e := by
  induction e generalizing ρ <;> simp_all [atAssignment, WellDenoted, evalView]

private theorem instanceSem {e out : Expr} {us : List Level} (n : Names) (r : Nat → Nat)
    (ps : List ConLeche.Name) (nd : ps.Nodup) (len : us.length = ps.length) (h : LInstS e us out)
    (σ ρ : Nat → V) :
    let lhs := term n r out
    let rhs := (term (declarationNames n ps) id e).instantiateLevelParams ps (us.map (level n))
    eval M φ σ ρ lhs = eval M φ σ ρ rhs ∧ (WellDenoted M φ σ ρ lhs ↔ WellDenoted M φ σ ρ rhs) := by
  dsimp only
  have eq := universeView n φ ps us nd len h r
  exact ⟨(evalView _ σ ρ).symm.trans ((congrArg (fun x => x.eval M φ σ ρ) eq).trans (evalView _ σ ρ)),
    (wdView _ σ ρ).symm.trans (eq ▸ wdView _ σ ρ)⟩

private theorem noFree (n : Names) (r : Nat → Nat) (e : Expr) (h : e.fvb = 0) :
    (term n r e).hasFvar = false := by
  induction e <;> simp_all [Expr.fvb, term, ConLeche.Expr.hasFvar]

theorem closedFrame (n : Names) (r : Nat → Nat) (d : Nat) (e : Expr) (fv : e.fvb = 0)
    (lb : e.lbr = 0) : Frame d (term n r e) ∧ ∀ x, LeavesSub (term n r e) x := by
  have h := noFree n r e fv
  apply frame_atom (ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar h)
    (ConLeche.Expr.WScoped.of_not_hasFvar h)
  rw [ConLeche.Expr.looseBVarsBounded_iff, boundedTerm, lb]
  exact Nat.le_refl 0

theorem storedType {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) (d : Nat) {c k p : Nat}
    {us : List Level} {t out : Expr} (len : us.length = k) (decl : s.constType c k t p)
    (h : LInstS t us out) (lb : out.lbr = 0) :
    InferSemFull m.M φ d (term n r (.const c us)) (term n r out) := by
  obtain ⟨ci, found, ar, nd, ty⟩ := ag.typeLookup _ _ _ _ decl
  have size := len.trans ar.symm
  have closed := closedFrame n r d out (universeClosed h) lb
  refine fun _ => ⟨closed.1, closed.2 _, fun σ _ => ?_⟩
  have sem := m.const_at found (us := us.map (level n)) (by simpa using size) φ σ ρ₀
  rw [ty] at sem
  obtain ⟨eq, wd⟩ := instanceSem (M := m.M) (φ := φ) n r _ nd size h σ ρ₀
  exact ⟨by trivial, ⟨wd.mpr sem.1.1, eq.symm ▸ sem.1.2⟩, eq.symm ▸ sem.2⟩

theorem redSound {s : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) (d : Nat) {a b : Expr} (h : Red s a b) :
    RedSem m.M φ d (term n r a) (term n r b) := by
  induction h with
  | red_nat_zero x c p t empty pin decl _ =>
    have name := (ag.natCtorLookup c p t false pin decl).1
    have zero := List.length_eq_zero_iff.mp empty
    simpa [Primitive.Literal.expr,term,zero,Arithmetic.decode,name,ConLeche.natLitToConstructor]
      using (Red.natLit_soundU (M := m.M) (φ := φ) (d := d) (n := 0)).cond
  | red_nat_succ x pred one c p t _ len unit nz sum pin decl _ =>
    have name := (ag.natCtorLookup c p t true pin decl).1
    have value := Natural.sumOne len unit nz sum
    simpa [Primitive.Literal.expr,term,value,name,ConLeche.natLitToConstructor]
      using (Red.natLit_soundU (M := m.M) (φ := φ) (d := d) (n := Arithmetic.decode pred.digits + 1)).cond
  | red_nat_succ_lit x pred one c p t a wa _ ap _ ae lp _ le len unit nz sum pin decl _ ia il =>
    obtain ⟨name,stored⟩ := ag.natCtorLookup c p t true pin decl
    have support := ConLeche.natLitSupported_of_stored m.wf m.laws.basis_pinned.natKinds (stored rfl)
    have packed := Natural.succPacked m support (Natural.optional ap ia (fun h => congrArg _ (ae h)))
      (Natural.optional lp il (fun h => congrArg (term n r) (le h)))
    simpa [Primitive.Literal.expr,term,Natural.sumOne len unit nz sum,name] using packed
  | red_beta _ _ _ _ op _ => rw [instOne op]; exact Red.beta_sound
  | red_zeta _ _ _ _ op _ => rw [instOne op]; exact Red.zeta_sound
  | red_app _ _ _ _ _ ih => exact Red.appFn_sound ih
  | red_trans _ _ _ _ _ _ ih jh => exact Red.trans_sound ih jh
  | red_delta c k p us v t out ar cls elim val tyy op lb =>
    obtain ⟨ci, hf, len, nd, _⟩ := ag.typeLookup _ _ _ _ tyy
    obtain ⟨cv,hint,hd⟩ := ag.definitionLookup _ _ _ _ _ tyy val cls elim
    rw [hd] at hf
    cases hf
    have size : us.length = cv.levelParams.length := ar.trans len.symm
    have closed := closedFrame n r d out (universeClosed op) lb.2
    refine fun _ => ⟨closed.1, closed.2 _, fun σ _ _ _ => ?_⟩
    have sem := m.defn_at hd (us := us.map (level n)) (by simpa using size) φ σ ρ₀
    obtain ⟨eq, wd⟩ := instanceSem (M := m.M) (φ := φ) n r _ nd size op σ ρ₀
    exact ⟨wd.mpr sem.2, sem.1.trans eq.symm⟩

end VLean.CoreSoundness
