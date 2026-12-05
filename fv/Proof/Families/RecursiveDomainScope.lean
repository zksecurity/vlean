import Proof.Families.Opening
import ConLeche.Verify.Leaves
import ConLeche.Verify.Inductives.ReplaceApps

set_option autoImplicit false
namespace VLean.Core.Families

/-- A raw constructor telescope can introduce into a domain only the
locals supplied for preceding binders. This ignores annotations just as
the accessibility dependency test does. -/
theorem targetDomainsSupport :
    ∀ {xs : List ConLeche.Expr} {t : ConLeche.Expr} {domains : List ConLeche.Expr},
      ConLeche.targetPiDomsWith xs t = some domains →
      ∀ (j : Nat) (D : ConLeche.Expr), domains[j]? = some D → ∀ leaf ∈ D.fvarLeaves,
        leaf ∈ t.fvarLeaves ∨ ∃ (i : Nat) (x : ConLeche.Expr), i < j ∧ xs[i]? = some x ∧ leaf ∈ x.fvarLeaves := by
  intro xs
  induction xs with
  | nil =>
    intro t domains op j D hit leaf mem
    simp only [ConLeche.targetPiDomsWith,Option.some.injEq] at op
    subst domains
    simp at hit
  | cons x xs ih =>
    intro t domains op
    cases t with
    | forallE A B =>
      simp only [ConLeche.targetPiDomsWith] at op
      obtain ⟨ds,rest,rfl⟩ := Option.map_eq_some_iff.mp op
      intro j D hit leaf mem
      cases j with
      | zero =>
        obtain rfl := Option.some.inj hit
        exact Or.inl (by simp [ConLeche.Expr.fvarLeaves,mem])
      | succ j =>
        rcases ih rest j D hit leaf mem with earlier | ⟨i,y,lt,atVar,inVar⟩
        · rcases ConLeche.Expr.fvarLeaves_instantiate1 B 0 earlier with old | fromX
          · exact Or.inl (by simp [ConLeche.Expr.fvarLeaves,old])
          · exact Or.inr ⟨0,x,Nat.zero_lt_succ _,rfl,fromX⟩
        · exact Or.inr ⟨i+1,y,by omega,atVar,inVar⟩
    | _ => simp [ConLeche.targetPiDomsWith] at op

/-- The source term of a declared constructor is closed. Every local of
an opened domain therefore comes from its earlier supplied binders. -/
theorem closedTargetDomainsSupport {xs : List ConLeche.Expr} {t : ConLeche.Expr}
    {domains : List ConLeche.Expr} (op : ConLeche.targetPiDomsWith xs t = some domains)
    (closed : t.hasFvar = false) {j : Nat} {D : ConLeche.Expr} (hit : domains[j]? = some D) :
    ∀ leaf ∈ D.fvarLeaves, ∃ (i : Nat) (x : ConLeche.Expr), i < j ∧ xs[i]? = some x ∧ leaf ∈ x.fvarLeaves := by
  intro leaf mem
  rcases targetDomainsSupport op j D hit leaf mem with old | fromBinder
  · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar closed] at old
    contradiction
  · exact fromBinder

/-- Parameter instantiation and field opening preserve the same support
ordering: a field domain reads parameters and earlier fields only. -/
theorem instantiatedTargetDomainsSupport {params fields : List ConLeche.Expr}
    {t body : ConLeche.Expr} {domains : List ConLeche.Expr}
    (opened : ConLeche.instPisWith params t = some body)
    (op : ConLeche.targetPiDomsWith fields body = some domains)
    (closed : t.hasFvar = false) {j : Nat} {D : ConLeche.Expr} (hit : domains[j]? = some D) :
    ∀ leaf ∈ D.fvarLeaves,
      (∃ p ∈ params, leaf ∈ p.fvarLeaves) ∨
        ∃ (i : Nat) (x : ConLeche.Expr), i < j ∧ fields[i]? = some x ∧ leaf ∈ x.fvarLeaves := by
  intro leaf mem
  rcases targetDomainsSupport op j D hit leaf mem with old | fromField
  · rcases ConLeche.fvarLeaves_instPisWith opened leaf old with old | fromParam
    · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar closed] at old
      contradiction
    · exact Or.inl fromParam
  · exact Or.inr fromField

end VLean.Core.Families
