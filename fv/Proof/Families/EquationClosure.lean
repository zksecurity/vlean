import Spec.Rules.Families
import Proof.Families.MutualFrame

/- The `bodies` premise of every family step follows from the family
certificate: the right-hand side is closed over the prefix and fields, and its
universe instantiation at the recursor's formals reads only those formals. -/
set_option autoImplicit false
namespace VLean.Core.Families
open VLean.Core

private theorem lgetLt {us : List Level} {i : Nat} {u : Level} (h : LGet us i u) : i < us.length := by
  cases h with
  | lget_last p x i len => omega
  | lget_prev p x tail i before entry => omega

private theorem levelBound {l v : Level} {us : List Level} (h : LInstLS l us v) : lpb l ≤ us.length := by
  induction h with
  | linstls_skip l us closed => omega
  | linstls_param i us u lookup => have := lgetLt lookup; simp only [lpb]; omega
  | linstls_succ a a' us child ih => exact ih
  | linstls_max a b a' b' out us params left right combine ihl ihr =>
    simp only [lpb] at *; omega
  | linstls_imax a b a' b' out us params left right combine ihl ihr =>
    simp only [lpb] at *; omega

private theorem levelsBound {vs ws us : List Level} (h : LInstAS vs us ws) :
    vs.foldr (fun u b => max (lpb u) b) 0 ≤ us.length := by
  induction h with
  | linstas_nil us => simp
  | linstas_snoc p q us u v prefixFact entry ih =>
    have := levelBound entry
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
    have key : ∀ (xs : List Level) (n : Nat), n ≤ us.length →
        xs.foldr (fun u b => max (lpb u) b) 0 ≤ us.length → ∀ k, k = n →
        List.foldr (fun u b => max (lpb u) b) n xs ≤ us.length := by
      intro xs n hn hx k hk
      subst hk
      induction xs with
      | nil => simpa using hn
      | cons x xs ihx =>
        simp only [List.foldr_cons] at hx ⊢
        have := Nat.max_le.mp hx
        exact Nat.max_le.mpr ⟨this.1, ihx this.2⟩
    exact key p _ (by omega) ih _ rfl

private theorem instBound {e e' : Expr} {us : List Level} (h : LInstS e us e') :
    e.fvb = 0 ∧ exprLpb e ≤ us.length := by
  induction h with
  | linsts_skip e us scope params => exact ⟨scope,by omega⟩
  | linsts_sort u v us scope subst => exact ⟨scope,levelBound subst⟩
  | linsts_const c vs ws us scope subst => exact ⟨scope,levelsBound subst⟩
  | linsts_proj c i x out us scope target ih => exact ⟨scope,ih.2⟩
  | linsts_app a b a' b' us scope aChild bChild ihA ihB =>
    exact ⟨scope,Nat.max_le.mpr ⟨ihA.2,ihB.2⟩⟩
  | linsts_lam a b a' b' us scope aChild bChild ihA ihB =>
    exact ⟨scope,Nat.max_le.mpr ⟨ihA.2,ihB.2⟩⟩
  | linsts_pi a b a' b' us scope aChild bChild ihA ihB =>
    exact ⟨scope,Nat.max_le.mpr ⟨ihA.2,ihB.2⟩⟩
  | linsts_let a v b a' v' b' us scope aChild vChild bChild ihA ihV ihB =>
    exact ⟨scope,Nat.max_le.mpr ⟨ihA.2,Nat.max_le.mpr ⟨ihV.2,ihB.2⟩⟩⟩

private theorem closeLamLbr {abs : Expr → List Expr → Nat → Nat → Expr → Prop} {e out : Expr}
    {xs : List Expr} (h : CloseLam abs e xs out) : out.lbr = 0 := by
  cases h with
  | close_lam_nil e closed => exact closed
  | close_lam_snoc e ty body out d p bound abstracted prev src dst => exact dst

/-- The shape of one equation row's premises. -/
theorem equationClosed {abs : Expr → List Expr → Nat → Nat → Expr → Prop} {arity : Nat}
    {e rhs shifted : Expr} {xs : List Expr}
    (close : CloseLam abs e xs rhs) (inst : LInstS rhs (universes arity 0) shifted) :
    Closed arity rhs := by
  have := instBound inst
  simp only [universes, List.length_map, List.length_range] at this
  exact ⟨this.1,closeLamLbr close,this.2⟩

private theorem indexedConstructorClosed {ann ΓF ΓR b m c params prefixVars motive minor blockLevel erasable}
    (h : IndexedConstructor ann ΓF ΓR b m c params prefixVars motive minor blockLevel erasable) :
    Closed (b.numUniverses + b.large.toNat) c.rhs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,minor,equation⟩ := h.shape
  obtain ⟨_,_,_,_,_,inst,_⟩ := equation.check
  exact equationClosed minor.equationBody inst


private theorem recursiveConstructorClosed {ann ΓF ΓR b m c params prefixVars motive minor blockLevel erasable recursive}
    (h : RecursiveConstructor ann ΓF ΓR b m c params prefixVars motive minor blockLevel erasable recursive) :
    Closed (b.numUniverses + b.large.toNat) c.rhs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,minor,equation⟩ := h.shape
  obtain ⟨_,_,_,_,_,inst,_⟩ := equation.check
  exact equationClosed minor.equationBody inst

private theorem mutualConstructorClosed {ann ΓF ΓR b L m motive c cl}
    (h : MutualConstructor ann ΓF ΓR b L m motive c cl) :
    Closed (b.numUniverses + b.large.toNat) c.rhs := by
  obtain ⟨_,_,_,_,_,inst,_⟩ := h.equation.check
  exact equationClosed h.minor.equationBody inst

/-- The `bodies` premise of the nonrecursive step. -/
theorem IndexedMember.bodies {roles ann Γ b m} (h : IndexedMember roles ann Γ b m) :
    ∀ c ∈ m.ctors, Closed (b.numUniverses + b.large.toNat) c.rhs := by
  intro c mem
  obtain ⟨_,_,_,_,_,_,minors,_,_,_,_,_,erasure,_,_,nm,ne,ctors,_⟩ := h.shape
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have hl : i < m.ctors.length := (List.getElem?_eq_some_iff.mp hi).1
  exact indexedConstructorClosed (ctors i c _ _ hi (List.getElem?_eq_getElem (by rw [nm]; exact hl))
    (List.getElem?_eq_getElem (by rw [ne]; exact hl)))

/-- The `bodies` premise of the recursive step. -/
theorem RecursiveMember.bodies {roles ann Γ b m} (h : RecursiveMember roles ann Γ b m) :
    ∀ c ∈ m.ctors, Closed (b.numUniverses + b.large.toNat) c.rhs := by
  intro c mem
  obtain ⟨_,_,_,_,_,_,minors,_,_,_,_,_,erasure,recursion,_,_,nm,ne,nr,_,ctors,_⟩ := h.shape
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have hl : i < m.ctors.length := (List.getElem?_eq_some_iff.mp hi).1
  exact recursiveConstructorClosed (ctors i c _ _ _ hi (List.getElem?_eq_getElem (by rw [nm]; exact hl))
    (List.getElem?_eq_getElem (by rw [ne]; exact hl)) (List.getElem?_eq_getElem (by rw [nr]; exact hl)))

/-- The `bodies` premise of the mutual step. -/
theorem MutualFamily.bodies {roles ann Γ b L} (h : MutualFamily roles ann Γ b L) :
    ∀ m ∈ b.members, ∀ c ∈ m.ctors, Closed (b.numUniverses + b.large.toNat) c.rhs := by
  intro m mem c cmem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp cmem
  exact mutualConstructorClosed (h.constructorAt ⟨i,hi⟩ ⟨j,hj⟩)

end VLean.Core.Families
