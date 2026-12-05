import Proof.Families.RecursiveWalkValue

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- The compact valuation after an opened prefix agrees with any raw
valuation carrying the same values at those binder depths. -/
theorem openedValuesSame {V : Type _} [ConLeche.SetTheory V]
    (vars : List Expr) (values : List V) (w : World) (σ source : Nat → V)
    (count : values.length = vars.length)
    (positions : ∀ (i : Nat) (x : Expr) (v : V), vars[i]? = some x → values[i]? = some v →
      ∃ d A, x = .fvar d A ∧ source d = v)
    (same : ∀ i, w.available i → σ (w.index i) = source i) :
    ∀ i, (openedWorld w vars).available i →
      openedValues σ w.depth values ((openedWorld w vars).index i) = source i := by
  induction vars generalizing values w σ with
  | nil =>
    have empty : values = [] := List.length_eq_zero_iff.mp count
    subst values
    exact same
  | cons x vars ih =>
    cases values with
    | nil => simp at count
    | cons value values =>
      obtain ⟨d,A,rfl,atDepth⟩ := positions 0 x value rfl rfl
      have next : ∀ i, (w.bind d).available i → setF σ w.depth value ((w.bind d).index i) = source i := by
        intro i hi
        rcases hi with ⟨old,lt⟩ | rfl
        · simp [World.bind,extend,Nat.ne_of_lt lt,setF,Nat.ne_of_lt (w.below i old),same i old]
        · simp [World.bind,extend,setF,← atDepth]
      exact ih values (w.bind d) (setF σ w.depth value) (Nat.succ.inj count)
        (fun i x v hx hv => positions (i+1) x v hx hv) next

/-- Pulling a canonical frame back past the member-hole slots gives the
ordinary parameter-and-field valuation. -/
theorem recursiveFramePullback {V : Type _} [ConLeche.SetTheory V]
    (numParams holes : Nat) (params hs prior : List V) (count : params.length = numParams)
    (idx : Nat → Nat) (d : Nat) :
    blockFrame numParams holes params hs prior (recursiveDepth numParams holes idx d) =
      (params ++ prior).getD (idx d) empty := by
  subst numParams
  unfold recursiveDepth
  split
  · rename_i before
    simp only [blockFrame,before,ite_true,List.getD_eq_getElem?_getD,
      List.getElem?_append_left before]
  · rename_i later
    have noParam : ¬ idx d+holes < params.length := by omega
    have noHole : ¬ idx d+holes < params.length+holes := by omega
    simp only [blockFrame,noParam,noHole,ite_false,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : params.length ≤ idx d)]
    congr 2
    omega

/-- Inserting holes into a frame is exactly the corresponding renaming
of local depths; it changes no term value. -/
theorem evalRecursiveShift {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (numParams holes : Nat) (params hs prior : List V) (count : params.length = numParams)
    (e : Expr) (ρ : Nat → V) :
    eval M φ (blockFrame numParams holes params hs prior) ρ
      (term n (recursiveDepth numParams holes idx) e) =
      eval M φ (fun i => (params ++ prior).getD i empty) ρ (term n idx e) := by
  rw [termReindexValue n (recursiveDepth numParams holes idx) M φ
    (blockFrame numParams holes params hs prior) e ρ,
    termReindexValue n idx M φ (fun i => (params ++ prior).getD i empty) e ρ]
  apply congrArg (fun σ => eval M φ σ ρ (term n id e))
  funext d
  exact recursiveFramePullback numParams holes params hs prior count idx d

/-- A semantic reading only needs agreement on the term's available
locals, rather than on every local that may occur in an annotation. -/
theorem readAvailable {V : Type _} [ConLeche.SetTheory V]
    (w : World) (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (σ source : Nat → V) (e : Expr) (ρ : Nat → V)
    (same : ∀ i, w.available i → σ (w.index i) = source i)
    (available : ∀ i, usesLocal i e = true → w.available i) :
    eval M φ σ ρ (term n w.index e) = eval M φ source ρ (term n id e) := by
  rw [termReindexValue]
  apply evalUsesLocal n id M φ e _ source _ ρ
  intro i used
  exact same i (available i used)

end VLean.Core.Families
