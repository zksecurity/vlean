import Proof.Families.TelescopeModel

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {Γ : Context}
variable {n : Names} {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
variable {w : World} {σ : Nat → V}

-- Local type formation at one particular fitting prefix. A domain can
-- be empty, so only fitting values are used to extend this context.
structure FormedAt (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (n : Names) (w : World) (σ : Nat → V) (t : Expr) : Prop where
  scope : Scoped w.available t
  frame : Frame w.depth (term n w.index t)
  leaves : FvarsOk M φ σ (term n w.index t)
  type : WellDenotedTy M φ σ ConLeche.ρ₀ (term n w.index t)

private def reindex (w : World) : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩

theorem FormedAt.reduce {a b : Expr} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (red : Reduces Γ a b)
    (h : FormedAt m.M φ n w σ a) : FormedAt m.M φ n w σ b := by
  obtain ⟨fr,fit,wd,_⟩ := red.readType (r := reindex w) m ag h.scope h.frame h.leaves h.type
  refine ⟨?_,fr,fit,wd⟩
  rcases red with rfl | step
  · exact h.scope
  · exact (CoreSoundness.Recursive.fullSound (φ := φ) m ag.environment ag.projection
      ag.projectionBodies ag.structureEta ag.recursor ag.recursorDomain ag.recursorK
      ag.quotientLift ag.quotientInd step).scope w.available h.scope

theorem FormedAt.domain {A B : Expr} (h : FormedAt M φ n w σ (.pi A B)) :
    FormedAt M φ n w σ A := by
  obtain ⟨f,_,_,_,leaves,_⟩ := Frame.binder (Or.inr rfl) h.frame
  have wd := (WD_forallE M φ σ ConLeche.ρ₀ _ _).mp h.type.1
  exact ⟨h.scope.1,f,h.leaves.of_subset leaves,wd.1,wd.2.1⟩

theorem FormedAt.stripped {ann : Nat → Option Nat} {A X : Expr} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (h : FormedAt m.M φ n w σ A)
    (strip : Strips ann A X) (cv : Converts Γ A X) (typed : A = X ∨ ∃ u, HasSort Γ X u) :
    FormedAt m.M φ n w σ X := by
  obtain ⟨sx,fx,sub⟩ := strip.context w n h.scope h.frame
  have ox := h.leaves.of_subset sub
  exact ⟨sx,fx,ox,(typedAnnotation (r := reindex w) cv typed m ag h.scope sx h.frame fx h.leaves ox h.type).1⟩

theorem FormedAt.openBody {A B X body : Expr} {d : Nat} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (h : FormedAt m.M φ n w σ (.pi A B))
    (x : FormedAt m.M φ n w σ X) (cv : Converts Γ A X)
    (fresh : (Expr.pi A B).fvb ≤ d) (bound : X.fvb ≤ d) (inst : Inst B [.fvar d X] 0 body) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index A) = eval m.M φ σ ConLeche.ρ₀ (term n w.index X) ∧
    ∀ v, v ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) →
      FormedAt m.M φ n (w.bind d) (setF σ w.depth v) body := by
  have a := h.domain
  have eq := cv.sameDomain (r := reindex w) m ag a.scope x.scope a.frame x.frame a.leaves x.leaves a.type x.type
  refine ⟨eq,?_⟩
  intro v hv
  obtain ⟨bod,sc⟩ := openAt w n inst h.scope.2 x.scope (Nat.max_le.mp fresh).2 bound
  obtain ⟨_,wb,bb,lb,_,leaves⟩ := Frame.binder (Or.inr rfl) h.frame
  refine ⟨sc,?_,?_,?_⟩ <;> rw [bod]
  · exact Frame.open x.frame wb bb lb
  · exact FvarsOk.open x.leaves (h.leaves.of_subset leaves) x.frame.1 wb hv x.type
  · obtain ⟨_,_,wd,ty⟩ := (WD_forallE m.M φ σ ConLeche.ρ₀ _ _).mp h.type.1
    have mem := eq.symm ▸ hv
    have ev := eval_open (M := m.M) (φ := φ) (σ := σ) (ty := term n w.index X) wb.fvarsBelow v ConLeche.ρ₀
    exact ⟨(WD_open (M := m.M) (φ := φ) (σ := σ) (ty := term n w.index X) wb.fvarsBelow v ConLeche.ρ₀).mpr (wd v mem),
      ev.symm ▸ ty v mem⟩

-- The former establishes these facts about its parameter variables. A
-- constructor may reuse each variable with a convertible domain. Both
-- judgments can be interpreted in the model containing the new former.
def SharedLocals (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (n : Names) :
    World → (Nat → V) → List Expr → Prop
  | _, _, [] => True
  | w, σ, .fvar d X :: xs => FormedAt M φ n w σ X ∧
      ∀ v, v ∈ˢ eval M φ σ ConLeche.ρ₀ (term n w.index X) →
        SharedLocals M φ n (w.bind d) (setF σ w.depth v) xs
  | _, _, _ :: _ => False

theorem Opens.sharedLocals {ann : Nat → Option Nat} {raw : Bool} {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ raw 0 t xs ds z) (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (formed : FormedAt m.M φ n w σ t) :
    SharedLocals m.M φ n w σ xs := by
  generalize hs : 0 = shared at h
  induction h generalizing w σ with
  | nil => trivial
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope _ inst tail ih =>
    subst shared
    have pi := formed.reduce m ag (head.imp_right And.right)
    have x := pi.domain.stripped m ag (strip rfl) cv typed
    have push := pi.openBody m ag x cv fresh.2 scope.2.2.1 inst
    exact ⟨x,fun v hv => ih (push.2 v hv) rfl⟩

theorem Opens.rawSpine {ann : Nat → Option Nat} {shared : Nat} {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ true shared t xs ds z) (n : Names) (index : Nat → Nat) :
    ((term n index t).stripPis xs.length).isSome = true := by
  induction h with
  | nil => rfl
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst _ ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · simp only [List.length_cons,term,ConLeche.Expr.stripPis,Option.isSome_map]
      rw [instOne inst n index] at ih
      exact stripPis_isSome_of_inst_fvar _ _ _ ih
    · contradiction

theorem teleOpened {B X body : Expr} {d : Nat} (op : Inst B [.fvar d X] 0 body)
    (sB : Scoped w.available B) (sX : Scoped w.available X) (bB : B.fvb ≤ d) (bX : X.fvb ≤ d)
    (v : V) (k : Nat) (fr : (term n w.index B).fvarsBelow w.depth)
    (strip : ((term n (w.bind d).index body).stripPis k).isSome = true) :
    evalTele M φ (setF σ w.depth v) k ConLeche.ρ₀ (term n (w.bind d).index body) =
      evalTele M φ σ k (ConLeche.push v ConLeche.ρ₀) (term n w.index B) := by
  rw [(openAt w n op sB sX bB bX).1] at strip ⊢
  rw [← instE_zero]
  exact (evalTele_open v (dom := term n w.index X) k 0 ConLeche.ρ₀ fr
    (stripPis_isSome_of_inst_fvar k _ _ strip)).1

-- The first shared binders are parameters. Every remaining binder must
-- lie in the result universe, for all fitting choices of earlier values.
def BoundedFields (u : Nat) : {k : Nat} → Nat → TeleS V k → Prop
  | _, 0, t => TeleIn u t
  | _, _+1, .nil => False
  | _, p+1, .cons A rest => ∀ x, x ∈ˢ A → BoundedFields u p (rest x)

theorem Opens.fieldUniverse {ann : Nat → Option Nat} {t z : Expr} {vars ds : List Expr}
    {p : Nat} (h : Opens ann Γ true p t vars ds z) (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (u : Nat)
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (vars.take p))
    (bounds : ∀ a ∈ ds.drop p, ∃ l, HasSort Γ a l ∧ (level n l).eval φ ≤ u) :
    BoundedFields u p (evalTele m.M φ σ vars.length ConLeche.ρ₀ (term n w.index t)) := by
  induction h generalizing w σ with
  | nil => trivial
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope _ inst tail ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · have a := formed.domain
      have fr := (Frame.binder (Or.inr rfl) formed.frame).2.1.fvarsBelow
      have tel (x : FormedAt m.M φ n w σ X) (v : V) :=
        teleOpened (M := m.M) (φ := φ) (σ := σ) inst formed.scope.2 x.scope
          (Nat.max_le.mp fresh.2).2 scope.2.2.1 v xs.length fr (tail.rawSpine n (w.bind d).index)
      cases shared with
      | zero =>
        have x := a.stripped m ag (strip rfl) cv typed
        obtain ⟨eq,next⟩ := formed.openBody m ag x cv fresh.2 scope.2.2.1 inst
        obtain ⟨l,sort,bound⟩ := bounds A List.mem_cons_self
        constructor
        · exact univ_mono bound _ (sort.denotation m ag (reindex w) φ σ a.scope a.frame a.leaves).2
        · intro v hv
          change TeleIn _ (evalTele _ _ _ xs.length (ConLeche.push v ConLeche.ρ₀) (term n w.index B))
          rw [← tel x v]
          exact ih (next v (eq ▸ hv)) trivial (fun t ht => bounds t (List.mem_cons_of_mem _ ht))
      | succ p =>
        obtain ⟨x,rest⟩ := params
        obtain ⟨eq,next⟩ := formed.openBody m ag x cv fresh.2 scope.2.2.1 inst
        intro v hv
        change BoundedFields _ p (evalTele _ _ _ xs.length (ConLeche.push v ConLeche.ρ₀) (term n w.index B))
        rw [← tel x v]
        exact ih (next v (eq ▸ hv)) (rest v (eq ▸ hv)) bounds
    · contradiction

theorem Opens.fieldBounds {ann : Nat → Option Nat} {t z : Expr} {vars ds : List Expr}
    {p : Nat} (h : Opens ann Γ true p t vars ds z) (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (result : Level)
    (nonprop : ∃ ψ, (level n result).eval ψ ≠ 0)
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (vars.take p))
    (bounds : ∀ a ∈ ds.drop p, ∃ l, HasSort Γ a l ∧ (Zero result ∨ Leq l result)) :
    BoundedFields ((level n result).eval φ) p (evalTele m.M φ σ vars.length ConLeche.ρ₀ (term n w.index t)) := by
  apply h.fieldUniverse m ag _ formed params
  intro a ha
  obtain ⟨l,sort,hz | le⟩ := bounds a ha
  · obtain ⟨ψ,hψ⟩ := nonprop
    have eq : (level n result).eval ψ = 0 := zeroEval _ _ hz
    exact (hψ eq).elim
  · exact ⟨l,sort,levelComparison n φ l result le⟩

-- Read the annotated variables shared by the two declarations. Each
-- following type sees exactly the variables before it.
noncomputable def parameterTele (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (n : Names) :
    (w : World) → (Nat → V) → (xs : List Expr) → TeleS V xs.length
  | _, _, [] => .nil
  | w, σ, .fvar d X :: xs => .cons (eval M φ σ ConLeche.ρ₀ (term n w.index X))
      fun v => parameterTele M φ n (w.bind d) (setF σ w.depth v) xs
  | w, σ, _ :: xs => .cons empty fun _ => parameterTele M φ n w σ xs

theorem SharedLocals.teleTy {xs : List Expr} (locals : SharedLocals M φ n w σ xs) :
    TeleTy (parameterTele M φ n w σ xs) := by
  induction xs generalizing w σ with
  | nil => trivial
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d A =>
      exact ⟨locals.1.type.2,fun v hv => ih (locals.2 v hv)⟩

theorem sharedTele {p : Nat} {ann : Nat → Option Nat} {params fields ds : List Expr} {t z : Expr}
    (h : Opens ann Γ true p t (params ++ fields) ds z) (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (formed : FormedAt m.M φ n w σ t)
    (locals : SharedLocals m.M φ n w σ params) :
    TeleEq (evalTele m.M φ σ params.length ConLeche.ρ₀ (term n w.index t)) (parameterTele m.M φ n w σ params) := by
  induction params generalizing p t ds σ w with
  | nil => trivial
  | cons x ps ih =>
    cases h with
    | @pi _ A X B body _ d _ _ ds head _ cv _ fresh scope _ inst tail =>
      obtain rfl | ⟨bad,_⟩ := head
      · obtain ⟨x,rests⟩ := locals
        obtain ⟨eq,next⟩ := formed.openBody m ag x cv fresh.2 scope.2.2.1 inst
        apply TeleEq_cons.mpr
        refine ⟨eq,fun v hv => ?_⟩
        have strip := Rules.stripPis_mono (tail.rawSpine n (w.bind d).index)
          (show ps.length ≤ (ps ++ fields).length by simp)
        have tel := teleOpened (M := m.M) (σ := σ) (φ := φ) inst formed.scope.2 x.scope
          (Nat.max_le.mp fresh.2).2 scope.2.2.1 v ps.length
          (Frame.binder (Or.inr rfl) formed.frame).2.1.fvarsBelow strip
        change TeleEq (evalTele _ _ _ _ (ConLeche.push v ConLeche.ρ₀) (term n w.index B)) _
        rw [← tel]
        exact ih tail (next v (eq ▸ hv)) (rests v (eq ▸ hv))
      · contradiction

theorem sharedAtFormer {ann : Nat → Option Nat} {raw : Bool} {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ raw 0 t xs ds z) :
    HEq (parameterTele M φ n w σ xs) (openTele M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs)) := by
  generalize hs : 0 = shared at h
  induction h generalizing w σ with
  | nil => rfl
  | @pi t A X B body z d shared xs ds _ _ _ _ _ _ _ _ tail ih =>
    subst shared
    apply heq_cons (tail.binderCount n (w.bind d)).symm
    exact fun v => ih (w := w.bind d) (σ := setF σ w.depth v) rfl

-- Read the checked bound on the fields after instantiating the actual
-- parameters of a constructor. Its fields may depend on earlier fields.
theorem BoundedFields.afterParams (np nf : Nat) (T : ConLeche.Expr) (ρ : Nat → V)
    (ps : List V) (u : Nat) (strip : (T.stripPis np).isSome = true)
    (fit : FitsS (evalTele M φ σ np ρ T) ps)
    (bounded : BoundedFields u np (evalTele M φ σ (np+nf) ρ T)) :
    TeleIn u (evalTele M φ σ nf (pushList ps ρ) (piBody np T)) := by
  induction np generalizing T ρ ps with
  | zero =>
    have nil := fit.length_eq
    obtain rfl : ps = [] := List.length_eq_zero_iff.mp nil
    rw [Nat.zero_add] at bounded
    exact bounded
  | succ k ih =>
    cases T <;> try contradiction
    case forallE A B =>
      cases ps with
      | nil => cases fit
      | cons x xs =>
        rw [Nat.succ_add] at bounded
        exact ih B (ConLeche.push x ρ) xs (by simpa [ConLeche.Expr.stripPis] using strip)
          fit.2 (bounded x fit.1)

end VLean.Core.Families
