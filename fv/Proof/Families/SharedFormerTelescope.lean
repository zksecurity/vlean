import Proof.Families.SharedBinders

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {Γ : Context} {n : Names}
variable {ann : Nat → Option Nat} {raw : Bool} {shared : Nat} {t z : Expr} {xs ds : List Expr}

private def reindex (w : World) : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩

-- One opened binder: the carried annotation is formed, either by stripping
-- a fresh domain or from the shared locals, and the rest of the shared
-- locals continue under every fitting value.
private theorem openedBinder {t A X B body : Expr} {d shared : Nat} {xs : List Expr}
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    {φ : ConLeche.Name → Nat} {w : World} {σ : Nat → V}
    (head : t = .pi A B ∨ (raw = false ∧ Red Γ.1 Γ.2 t (.pi A B)))
    (strip : shared = 0 → Strips ann A X) (cv : Converts Γ A X)
    (typed : A = X ∨ ∃ u, HasSort Γ X u) (fresh : (Expr.pi A B).fvb ≤ d) (bound : X.fvb ≤ d)
    (inst : Inst B [.fvar d X] 0 body)
    (formed : FormedAt m.M φ n w σ t)
    (params : SharedLocals m.M φ n w σ ((Expr.fvar d X :: xs).take shared)) :
    FormedAt m.M φ n w σ (.pi A B) ∧ FormedAt m.M φ n w σ X ∧
      eval m.M φ σ ConLeche.ρ₀ (term n w.index t) =
        eval m.M φ σ ConLeche.ρ₀ (term n w.index (.pi A B)) ∧
      eval m.M φ σ ConLeche.ρ₀ (term n w.index A) = eval m.M φ σ ConLeche.ρ₀ (term n w.index X) ∧
      term n (w.bind d).index body = (term n w.index B).instantiate1 (.fvar w.depth (term n w.index X)) ∧
      ∀ v, v ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) →
        FormedAt m.M φ n (w.bind d) (setF σ w.depth v) body ∧
        SharedLocals m.M φ n (w.bind d) (setF σ w.depth v) (xs.take (shared-1)) := by
  have reduce : Reduces Γ t (.pi A B) := head.imp_right And.right
  have et := (reduce.readType (r := reindex w) m ag formed.scope formed.frame formed.leaves formed.type).2.2.2
  have pi := formed.reduce m ag reduce
  have x : FormedAt m.M φ n w σ X ∧ ∀ v, v ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) →
      SharedLocals m.M φ n (w.bind d) (setF σ w.depth v) (xs.take (shared-1)) := by
    cases shared with
    | zero => exact ⟨pi.domain.stripped m ag (strip rfl) cv typed,fun _ _ => by simp [SharedLocals]⟩
    | succ k => simpa [SharedLocals] using params
  have push := pi.openBody m ag x.1 cv fresh bound inst
  have bodyEq := (openAt w n inst pi.scope.2 x.1.scope (Nat.max_le.mp fresh).2 bound).1
  exact ⟨pi,x.1,et,push.1,bodyEq,fun v hv => ⟨push.2 v hv,x.2 v hv⟩⟩

/-- `OpensWith.readTelescope` for an opening whose first `shared` binders reuse
variables already formed by an earlier opening. Those carried annotations
come from `SharedLocals`; the remaining ones from stripping the domain. -/
theorem OpensWith.readSharedTelescope (h : Opens ann Γ raw shared t xs ds z)
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (φ : ConLeche.Name → Nat) (w : World) (σ : Nat → V)
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (xs.take shared)) :
    ∀ (B : World → (Nat → V) → V) (P : World → (Nat → V) → Prop),
      (∀ w σ, Scoped w.available z → Frame w.depth (term n w.index z) →
        FvarsOk m.M φ σ (term n w.index z) →
        WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n w.index z) →
        eval m.M φ σ ConLeche.ρ₀ (term n w.index z) = B w σ ∧ P w σ) →
      let T := openTele m.M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs)
      TeleTy T ∧
        eval m.M φ σ ConLeche.ρ₀ (term n w.index t) =
          piTele T (fun vs => B (openedWorld w xs) (openedValues σ w.depth vs)) ∧
        ∀ vs, FitsS T vs → P (openedWorld w xs) (openedValues σ w.depth vs) := by
  induction h generalizing w σ with
  | nil =>
    intro B P tail
    have e := tail w σ formed.scope formed.frame formed.leaves formed.type
    refine ⟨trivial,e.1,?_⟩
    rintro (_|⟨v,vs⟩) fits
    · exact e.2
    · exact False.elim (Nat.noConfusion (FitsS.length fits))
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope _ inst _ ih =>
    intro C P tail
    obtain ⟨pi,x,et,domEq,bodyEq,push⟩ :=
      openedBinder m ag head strip cv typed fresh.2 scope.2.2.1 inst formed params
    obtain ⟨_,wb,_⟩ := Frame.binder (Or.inr rfl) pi.frame
    have next (val : V) (fit : val ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X)) :=
      ih (w.bind d) (setF σ w.depth val) (push val fit).1 (push val fit).2 C P tail
    refine ⟨⟨x.type.2,fun val fit => (next val fit).1⟩,?_,?_⟩
    · rw [et]
      simp only [term,ConLeche.Sem.eval_forallE,binderDomains,openTele,piTele_cons]
      rw [domEq]
      apply piV_congr
      intro val fit
      have ev := eval_open (M := m.M) (φ := φ) (σ := σ) (ty := term n w.index X) wb.fvarsBelow val ConLeche.ρ₀
      rw [← ev,← bodyEq]
      exact (next val fit).2.1
    · rintro (_|⟨v,vs⟩) fit
      · exact False.elim (Nat.noConfusion (FitsS.length fit))
      · exact (next v (FitsS_cons.mp fit).1).2.2 vs (FitsS_cons.mp fit).2

/-- `OpensWith.readActualTelescope` with a shared prefix: the actual Pi domains
read the same telescope semantics. -/
theorem OpensWith.readSharedActualTelescope (h : Opens ann Γ raw shared t xs ds z)
    (m : EnvModel V env) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (φ : ConLeche.Name → Nat) (w : World) (σ : Nat → V)
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (xs.take shared)) :
    ∀ (B : World → (Nat → V) → V) (P : World → (Nat → V) → Prop),
      (∀ w σ, Scoped w.available z → Frame w.depth (term n w.index z) →
        FvarsOk m.M φ σ (term n w.index z) →
        WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n w.index z) →
        eval m.M φ σ ConLeche.ρ₀ (term n w.index z) = B w σ ∧ P w σ) →
      let T := openTele m.M φ ConLeche.ρ₀ σ w.depth (actualDomains n w xs ds)
      TeleTy T ∧
        eval m.M φ σ ConLeche.ρ₀ (term n w.index t) =
          piTele T (fun vs => B (openedWorld w xs) (openedValues σ w.depth vs)) ∧
        ∀ vs, FitsS T vs → P (openedWorld w xs) (openedValues σ w.depth vs) := by
  induction h generalizing w σ with
  | nil =>
    intro B P tail
    have e := tail w σ formed.scope formed.frame formed.leaves formed.type
    refine ⟨trivial,e.1,?_⟩
    rintro (_|⟨v,vs⟩) fits
    · exact e.2
    · exact False.elim (Nat.noConfusion (FitsS.length fits))
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope _ inst _ ih =>
    intro C P tail
    obtain ⟨pi,x,et,domEq,bodyEq,push⟩ :=
      openedBinder m ag head strip cv typed fresh.2 scope.2.2.1 inst formed params
    obtain ⟨_,wb,_⟩ := Frame.binder (Or.inr rfl) pi.frame
    have next (val : V) (fit : val ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X)) :=
      ih (w.bind d) (setF σ w.depth val) (push val fit).1 (push val fit).2 C P tail
    refine ⟨⟨pi.domain.type.2,fun val fit => (next val (domEq ▸ fit)).1⟩,?_,?_⟩
    · rw [et]
      simp only [term,ConLeche.Sem.eval_forallE,actualDomains,openTele,piTele_cons]
      apply piV_congr
      intro val fit
      have ev := eval_open (M := m.M) (φ := φ) (σ := σ) (ty := term n w.index X) wb.fvarsBelow val ConLeche.ρ₀
      rw [← ev,← bodyEq]
      exact (next val (domEq ▸ fit)).2.1
    · rintro (_|⟨v,vs⟩) fit
      · exact False.elim (Nat.noConfusion (FitsS.length fit))
      · exact (next v (domEq ▸ (FitsS_cons.mp fit).1)).2.2 vs (FitsS_cons.mp fit).2

end VLean.Core.Families
