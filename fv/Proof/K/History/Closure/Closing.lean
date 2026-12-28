import Proof.Families.GeneratedScope

/-! Closing a telescope abstracts exact opened locals. So the references of a
closed term bound the references of its body and of every binder annotation.
These are the converses of `absKept` and `closePiKept`. -/

set_option autoImplicit false
namespace VLean.K.History.Closure
open VLean.Core VLean.Core.Families VLean.CoreSoundness.Locality

variable {K : Nat → Prop}

theorem keptMono {A B : Nat → Prop} (sub : ∀ i, A i → B i) {t : Expr} (h : Kept A t) : Kept B t := by
  induction t <;> simp_all [Kept]

theorem beforeAbs {e t : Expr} {xs : List Expr} {d k : Nat} (h : Abs e xs d k t)
    (kept : Kept K t) (binders : All K xs) : Kept K e := by
  induction h with
  | abs_hit _ _ _ _ _ _ _ entry =>
    exact binders _ (List.mem_of_getElem? (CoreSoundness.lookupExpr entry))
  | _ => (try simp only [Kept] at *) <;> grind

theorem beforeClosePi {e out : Expr} {xs : List Expr} (close : ClosePi Abs e xs out)
    (kept : Kept K out) : Kept K e ∧ ∀ x ∈ xs, Kept K x := by
  induction close with
  | close_pi_nil => exact ⟨kept,by simp⟩
  | close_pi_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    obtain ⟨⟨annotation,body⟩,before⟩ := ih kept
    have last : Kept K (.fvar d ty) := annotation
    refine ⟨beforeAbs ab body (by simpa [All] using last),?_⟩
    intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact before x old
    · obtain rfl := List.mem_singleton.mp new; exact last

theorem closeLamKept {e out : Expr} {xs : List Expr} (close : CloseLam Abs e xs out)
    (body : Kept K e) (binders : ∀ x ∈ xs, Kept K x) : Kept K out := by
  induction close with
  | close_lam_nil => exact body
  | close_lam_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    exact ih ⟨binders (.fvar d ty) (List.mem_append_right _ List.mem_cons_self),absKept ab body⟩
      (fun x mem => binders x (List.mem_append_left _ mem))

theorem beforeApps {e : Expr} {xs : List Expr} (kept : Kept K (apps e xs)) :
    Kept K e ∧ ∀ x ∈ xs, Kept K x := (foldKept e xs).mp kept

/-- An equation prefix copies its domains from the recursor type. -/
theorem lamPrefixKept {t e tail : Expr} {n : Nat} (shape : LamPrefix t e n tail)
    (type : Kept K t) (body : Kept K tail) : Kept K e := by
  induction shape with
  | lam_prefix_nil => exact body
  | lam_prefix_step _ _ _ _ _ _ ih => exact ⟨type.1,ih type.2 body⟩

theorem beforeFoldPi {ds : List Expr} {e : Expr} (kept : Kept K (ds.foldr Expr.pi e)) :
    ∀ d ∈ ds, Kept K d := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kept.1
    · exact ih kept.2 x mem

/-- A call closes the arguments and indices of the matching hypothesis,
with the recursor in place of the motive. -/
theorem callKept {motive recApplied x hypType call : Expr} {indices args : List Expr}
    (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
    (recur : CloseLam Abs (.app (apps recApplied indices) (apps x args)) args call)
    (type : Kept K hypType) (head : Kept K recApplied) : Kept K call := by
  obtain ⟨⟨motiveApp,field⟩,binders⟩ := beforeClosePi hyp type
  exact closeLamKept recur ⟨appsKept head (beforeApps motiveApp).2,field⟩ binders

/-- A stored equation mentions only its prefix, its minor and its calls. -/
theorem ruleKept {pre fields hyps calls : List Expr} {result minorType rhs : Expr} {depth : Nat}
    (binders : ∀ x ∈ pre, Kept K x) (member : .fvar depth minorType ∈ pre)
    (type : ClosePi Abs result (fields ++ hyps) minorType)
    (recursion : (∀ h ∈ hyps, Kept K h) → ∀ c ∈ calls, Kept K c)
    (body : CloseLam Abs (apps (apps (.fvar depth minorType) fields) calls) (pre ++ fields) rhs) :
    Kept K rhs := by
  have minor := binders _ member
  have vars := (beforeClosePi type minor).2
  have fieldsKept := fun x mem => vars x (List.mem_append_left _ mem)
  exact closeLamKept body
    (appsKept (appsKept minor fieldsKept) (recursion fun h mem => vars h (List.mem_append_right _ mem)))
    fun x mem => (List.mem_append.mp mem).elim (binders x) (fieldsKept x)

end VLean.K.History.Closure
