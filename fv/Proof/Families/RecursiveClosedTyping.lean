import Proof.Families.RecursiveMinorRead
import Proof.Families.StoredEquation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-! Closed Pi and lambda telescopes read with their well-denotedness.
The readings follow the closing bounds of `ClosePi` and `CloseLam`, so
they need no scope bound on the closed terms themselves. -/

theorem closedTermBelow (ns : Names) {k : Nat} : ∀ e : Expr, e.fvb ≤ k → (term ns id e).fvarsBelow k := by
  intro e
  induction e <;> intro h <;> simp_all [term,Expr.fvb,ConLeche.Expr.fvarsBelow,Nat.max_le] <;> omega

private theorem abstractionFvb {e out : Expr} {d k : Nat} {a : Expr} (h : Abs e [.fvar d a] d k out)
    (bound : out.fvb ≤ d) : e.fvb ≤ d+1 := by
  generalize hs : [Expr.fvar d a] = xs at h
  induction h with
  | abs_skip _ _ _ _ _ b => omega
  | abs_hit i j t xs d k _ lookup =>
    rw [← hs] at lookup
    have eq := lookupExpr lookup
    cases j with
    | zero => simp at eq; obtain ⟨rfl,rfl⟩ := eq; simp [Expr.fvb]
    | succ j => simp at eq
  | abs_keep => exact Nat.le_succ_of_le bound
  | _ => simp_all [Expr.fvb,Nat.max_le] <;> omega

variable {V : Type _} [ConLeche.SetTheory V]

private theorem readAbstraction (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {e out ty : Expr} {d : Nat} (h : Abs e [.fvar d ty] d 0 out) (bound : out.fvb ≤ d) (closed : e.lbr = 0)
    (τ : Nat → V) (x : V) :
    eval M φ τ (ConLeche.push x ConLeche.ρ₀) (term ns id out) = eval M φ (setF τ d x) ConLeche.ρ₀ (term ns id e) := by
  rw [singletonAbstraction ns d 0 e ty out h bound,← instE_zero]
  apply eval_abstract1F
  · rw [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm,closed]; exact Nat.le_refl _
  · exact closedTermBelow ns e (abstractionFvb h bound)

private theorem denoteAbstraction (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {e out ty : Expr} {d : Nat} (h : Abs e [.fvar d ty] d 0 out) (bound : out.fvb ≤ d) (closed : e.lbr = 0)
    (τ : Nat → V) (x : V) :
    WellDenoted M φ τ (ConLeche.push x ConLeche.ρ₀) (term ns id out) ↔
      WellDenoted M φ (setF τ d x) ConLeche.ρ₀ (term ns id e) := by
  rw [singletonAbstraction ns d 0 e ty out h bound,← instE_zero]
  apply WD_abstract1F
  · rw [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm,closed]; exact Nat.le_refl _
  · exact closedTermBelow ns e (abstractionFvb h bound)

/-- The body of a nonempty closed lambda is scoped by the closed locals. -/
theorem CloseLam.bodyFvb {e out : Expr} {xs : List Expr} (h : CloseLam Abs e xs out) (nonempty : xs ≠ []) :
    e.fvb ≤ arrayFvb xs := by
  cases h with
  | close_lam_nil => exact absurd rfl nonempty
  | close_lam_snoc _ ty _ _ d p bound abs _ _ _ =>
    have last := memberFvbBound (List.mem_append_right p (List.mem_singleton_self (Expr.fvar d ty)))
    have := abstractionFvb abs bound
    simp only [Expr.fvb] at last
    omega

theorem appsFvbMember : ∀ (args : List Expr) (h : Expr),
    h.fvb ≤ (apps h args).fvb ∧ ∀ x ∈ args, x.fvb ≤ (apps h args).fvb
  | [], h => ⟨Nat.le_refl _,by simp⟩
  | a :: args, h => by
    obtain ⟨head,rest⟩ := appsFvbMember args (.app h a)
    change h.fvb ≤ (apps (.app h a) args).fvb ∧ ∀ x ∈ a :: args, x.fvb ≤ (apps (.app h a) args).fvb
    simp only [Expr.fvb,Nat.max_le] at head
    refine ⟨by omega,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | later
    · omega
    · exact rest x later

/-- Valuations reached by assigning the given values to the closed
locals in order, each a member of its annotation where it is assigned. -/
inductive ValueReach (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ns : Names) (σ : Nat → V) :
    List Expr → List V → (Nat → V) → Prop
  | nil : ValueReach M φ ns σ [] [] σ
  | snoc {p : List Expr} {vs : List V} {τ : Nat → V} {d : Nat} {A : Expr} {x : V}
      (prev : ValueReach M φ ns σ p vs τ) (mem : x ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id A)) :
      ValueReach M φ ns σ (p ++ [.fvar d A]) (vs ++ [x]) (setF τ d x)

theorem ValueReach.length {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {ns : Names}
    {σ : Nat → V} {xs : List Expr} {vs : List V} {τ : Nat → V} (h : ValueReach M φ ns σ xs vs τ) :
    vs.length = xs.length := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp [ih]

/-- A reached valuation keeps a level whose assignments all repeat its
old value. -/
theorem ValueReach.keeps {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {ns : Names}
    {σ : Nat → V} {xs : List Expr} {vs : List V} {τ : Nat → V} (h : ValueReach M φ ns σ xs vs τ) (l : Nat)
    (same : ∀ (j d : Nat) (A : Expr), xs[j]? = some (.fvar d A) → d = l → vs[j]? = some (σ l)) : τ l = σ l := by
  induction h with
  | nil => rfl
  | @snoc p vs τ d A x prev _ ih =>
    have len : vs.length = p.length := prev.length
    by_cases hd : d = l
    · subst hd
      have at' := same p.length d A (by simp) rfl
      rw [List.getElem?_append_right (by omega),len,Nat.sub_self] at at'
      simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
      simp [setF,at']
    · rw [show setF τ d x l = τ l by simp [setF,Ne.symm hd]]
      apply ih
      intro j d' A' hit eq
      have lt : j < p.length := (List.getElem?_eq_some_iff.mp hit).1
      have := same j d' A' (by rw [List.getElem?_append_left lt]; exact hit) eq
      rwa [List.getElem?_append_left (by omega)] at this

private theorem splitLast {α : Type _} (vs : List α) (n : Nat) (len : vs.length = n+1) (dflt : α) :
    vs = vs.take n ++ [vs.getD n dflt] := by
  apply List.ext_getElem (by simp [len])
  intro i h1 h2
  by_cases lt : i < n
  · rw [List.getElem_append_left (by simp; omega)]; simp
  · have : i = n := by omega
    subst this
    rw [List.getElem_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1]

/-- A member of a well-denoted closed Pi applies along values chosen in
order, each a member of its annotation at the valuation reached so far.
The choice may also certify a side condition at each slot. -/
theorem closedPiSpine (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ : Nat → V) (Q : Nat → Prop) {e out : Expr} {xs : List Expr} (pi : ClosePi Abs e xs out) :
    ∀ (f : V) (vs : List V), vs.length = xs.length →
      WellDenoted M φ σ ConLeche.ρ₀ (term ns id out) → f ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id out) →
      (∀ i d A τ, xs[i]? = some (.fvar d A) → ValueReach M φ ns σ (xs.take i) (vs.take i) τ →
        WellDenotedTy M φ τ ConLeche.ρ₀ (term ns id A) →
        vs.getD i empty ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id A) ∧ Q i) →
      SpineOk f vs ∧ (∀ i, i < xs.length → Q i) ∧ ∃ τ, ValueReach M φ ns σ xs vs τ ∧
        WellDenoted M φ τ ConLeche.ρ₀ (term ns id e) ∧ appList f vs ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id e) := by
  induction pi with
  | close_pi_nil e _ =>
    intro f vs len wd mem _
    have : vs = [] := List.eq_nil_of_length_eq_zero len
    subst this
    exact ⟨trivial,by simp,σ,.nil,wd,mem⟩
  | close_pi_snoc e ty body out d p bound abs _ src _ ih =>
    intro f vs len wd mem choose
    rw [List.length_append,List.length_singleton] at len
    let v := vs.getD p.length empty
    have vsEq : vs = vs.take p.length ++ [v] := splitLast vs p.length len empty
    have front := ih f (vs.take p.length) (by simp; omega) wd mem (by
      intro i d' A τ hit reach typed
      have lt : i < p.length := (List.getElem?_eq_some_iff.mp hit).1
      have got := choose i d' A τ (by rw [List.getElem?_append_left lt]; exact hit)
        (by
          rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
          rwa [List.take_take,Nat.min_eq_left (Nat.le_of_lt lt)] at reach) typed
      refine ⟨?_,got.2⟩
      have : (vs.take p.length).getD i empty = vs.getD i empty := by
        simp [List.getD_eq_getElem?_getD,lt]
      rw [this]; exact got.1)
    obtain ⟨spine,sides,τ,reach,wdPi,memPi⟩ := front
    simp only [term,eval_forallE] at wdPi memPi
    obtain ⟨wdA,tyA,wdB,_⟩ := (WD_forallE M φ τ ConLeche.ρ₀ _ _).mp wdPi
    have got := choose p.length d ty τ (by simp)
      (by rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length]; exact reach) ⟨wdA,tyA⟩
    have vmem : v ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id ty) := got.1
    refine ⟨?_,?_,setF τ d v,?_,?_,?_⟩
    · rw [vsEq,SpineOk_append]
      exact ⟨spine,appliesTo_of_mem_piV memPi tyA vmem,trivial⟩
    · intro i lt
      rw [List.length_append,List.length_singleton] at lt
      by_cases h : i < p.length
      · exact sides i h
      · have : i = p.length := by omega
        subst this; exact got.2
    · rw [vsEq]; exact .snoc reach vmem
    · exact (denoteAbstraction ns abs bound src τ v).mp (wdB v vmem)
    · rw [vsEq,appList_append,appList_cons,appList_nil,← readAbstraction ns abs bound src τ v]
      exact app_mem_piV memPi vmem

/-- A closed lambda and a closed Pi over the same locals: the lambda is
well-denoted and lies in the Pi when its body does at every reached
valuation where the Pi's body is a well-denoted type. -/
theorem closedLambdaTyped (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {ePi outPi : Expr} {xs : List Expr} (pi : ClosePi Abs ePi xs outPi) :
    ∀ {eLam outLam : Expr}, CloseLam Abs eLam xs outLam → ∀ σ : Nat → V,
      WellDenotedTy M φ σ ConLeche.ρ₀ (term ns id outPi) →
      (∀ τ, ArgumentReach M φ ns σ xs τ → WellDenotedTy M φ τ ConLeche.ρ₀ (term ns id ePi) →
        WellDenoted M φ τ ConLeche.ρ₀ (term ns id eLam) ∧
          eval M φ τ ConLeche.ρ₀ (term ns id eLam) ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id ePi)) →
      WellDenoted M φ σ ConLeche.ρ₀ (term ns id outLam) ∧
        eval M φ σ ConLeche.ρ₀ (term ns id outLam) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id outPi) := by
  induction pi with
  | close_pi_nil e _ =>
    intro eLam outLam lam σ _ reading
    generalize hxs : ([] : List Expr) = xs at lam
    cases lam with
    | close_lam_nil => exact reading σ .nil (by assumption)
    | close_lam_snoc => simp at hxs
  | close_pi_snoc e ty bPi outPi d p boundPi absPi prevPi srcPi _ ih =>
    intro eLam outLam lam σ typed reading
    generalize hxs : p ++ [Expr.fvar d ty] = xs at lam
    cases lam with
    | close_lam_nil => simp at hxs
    | close_lam_snoc _ ty' bLam _ d' p' boundLam absLam prevLam srcLam _ =>
      obtain ⟨rfl,last⟩ := List.append_inj' hxs rfl
      simp only [List.cons.injEq,Expr.fvar.injEq,and_true] at last
      obtain ⟨rfl,rfl⟩ := last
      apply ih prevLam σ typed
      intro τ reached piTyped
      simp only [term] at piTyped ⊢
      obtain ⟨wdA,tyA,wdB,tyB⟩ := (WD_forallE M φ τ ConLeche.ρ₀ _ _).mp piTyped.1
      have inner (x : V) (mem : x ∈ˢ eval M φ τ ConLeche.ρ₀ (term ns id ty)) :=
        reading _ (.snoc reached mem) ⟨(denoteAbstraction ns absPi boundPi srcPi τ x).mp (wdB x mem),
          by rw [← readAbstraction ns absPi boundPi srcPi τ x]; exact tyB x mem⟩
      refine ⟨(WD_lam M φ τ ConLeche.ρ₀ _ _).mpr ⟨wdA,tyA,fun x mem =>
        (denoteAbstraction ns absLam boundLam srcLam τ x).mpr (inner x mem).1⟩,?_⟩
      simp only [eval_lam,eval_forallE]
      apply lamV_mem
      · intro x mem
        rw [readAbstraction ns absLam boundLam srcLam,readAbstraction ns absPi boundPi srcPi]
        exact (inner x mem).2
      · exact tyB

theorem ArgumentReach.agreesBelow {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {ns : Names}
    {σ : Nat → V} {xs : List Expr} {τ : Nat → V} (h : ArgumentReach M φ ns σ xs τ) {lo : Nat}
    (after : ∀ d A, Expr.fvar d A ∈ xs → lo ≤ d) : ∀ l, l < lo → τ l = σ l := by
  induction h with
  | nil => intro _ _; rfl
  | @snoc p τ d A x _ _ ih =>
    intro l lt
    have hd := after d A (List.mem_append_right _ (List.mem_singleton_self _))
    rw [show setF τ d x l = τ l by simp [setF,show l ≠ d by omega]]
    exact ih (fun d' A' h => after d' A' (List.mem_append_left _ h)) l lt

/-- A well-denoted spine splits into its head, arguments and application
clauses. -/
theorem WD_mkAppN_parts {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {σ ρ : Nat → V} :
    ∀ (as : List ConLeche.Expr) {f : ConLeche.Expr}, WellDenoted M φ σ ρ (ConLeche.Expr.mkAppN f as) →
      WellDenoted M φ σ ρ f ∧ (∀ x ∈ as, WellDenoted M φ σ ρ x) ∧
        SpineOk (eval M φ σ ρ f) (as.map (eval M φ σ ρ))
  | [], _, h => ⟨h,by simp,trivial⟩
  | a :: as, f, h => by
    obtain ⟨head,args,spine⟩ := WD_mkAppN_parts as (f := .app f a) h
    rw [WD_app] at head
    refine ⟨head.1,?_,head.2.2,spine⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact head.2.1
    · exact args x later

/-- A spine of a member of an opened Pi telescope that is not the point
places each opened local in its annotation. -/
theorem OpensAs.membersOfSpine {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {xs : List ConLeche.Expr} {t u : ConLeche.Expr} (h : OpensAs xs t u) (σ ρ : Nat → V) (f : V)
    (mem : f ∈ˢ eval M φ σ ρ t) (spine : SpineOk f (xs.map (eval M φ σ ρ)))
    (proper : appList f (xs.map (eval M φ σ ρ)) ≠ pt) :
    BinderMembers (M := M) (φ := φ) σ ρ xs := by
  induction h generalizing f with
  | nil => intro _ _ impossible; contradiction
  | @cons xs B z A d _ ih =>
    simp only [List.map_cons,appList_cons] at spine proper
    have notPt : f ≠ pt := fun same => proper (by rw [same,app_pt,appList_pt])
    simp only [eval_forallE] at mem
    have inDom : σ d ∈ˢ eval M φ σ ρ A := spine.1.mem (mem_piSet_of_mem_piV mem notPt)
    have next : app f (σ d) ∈ˢ eval M φ σ ρ (B.instantiate1 (.fvar d A)) := by
      rw [eval_inst0 (v := .fvar d A) rfl]; exact app_mem_piV mem inDom
    have rest := ih (app f (σ d)) next spine.2 proper
    intro i X hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq; exact inDom
    · exact rest i X later

end VLean.Core.Families
