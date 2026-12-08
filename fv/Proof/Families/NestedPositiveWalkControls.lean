import Spec.Rules.Families.NestedPublicPositiveWalk

/-!
The positive public walk cannot discover a nested container through beta,
let or a stored definition, including in a copied container's fields.
These are component rejection theorems, not complete toy-history certificates.
The matching kernel experiments are in KernelParityPilot.lean.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPositiveWalkControls
open ConLeche VLean.Core.Families.Nested.PublicCheck

def Visible (ctx : NestCtx) : PosJR → Prop
  | .field _ _ _ _ e (.nested _) _ => (∃ a b, e = .forallE a b) ∨
      ∃ c us nPc cs, e.getAppFn = .const c us ∧ nestContainer ctx c = some (nPc, cs)
  | _ => True

theorem walk_visible {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx}
    {n : Nat} {J : PosJR} (h : WalkAt source stage ps view P ctx n J) : Visible ctx J := by
  cases h with
  | const => trivial
  | @pi n m act prog dep kb e a b k nb literal hw hocc ha hm hb =>
    cases k <;> first | trivial | exact Or.inl ⟨a, b, literal⟩
  | @hole n act prog dep kb e w i ty hw hocc hfn hlo hhi hlen hfree =>
    by_cases hk : kb = 0 <;> simp [Visible, hk]
  | frameHole => trivial
  | cont literal hw hocc hfn hnm hC => exact Or.inr ⟨_, _, _, _, literal, hC⟩
  | frame => trivial
  | ctorsNil => trivial
  | ctorsCons => trivial
  | teleNil => trivial
  | teleCons => trivial

theorem beta_no_nested {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx}
    {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
    {A B x w : ConLeche.Expr} {flag : Bool} :
    ¬WalkAt source stage ps view P ctx n
      (.field act prog dep kb (.app (.lam A B) x) (.nested flag) w) := by
  intro h
  have := walk_visible h
  simp [Visible, ConLeche.Expr.getAppFn] at this

theorem zeta_no_nested {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx}
    {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
    {A v B w : ConLeche.Expr} {flag : Bool} :
    ¬WalkAt source stage ps view P ctx n
      (.field act prog dep kb (.letE A v B) (.nested flag) w) := by
  intro h
  have := walk_visible h
  simp [Visible, ConLeche.Expr.getAppFn] at this

theorem definition_no_nested {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view : ConLeche.Env} {P : NestCtorNf → Prop} {ctx : NestCtx}
    {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat}
    {e w : ConLeche.Expr} {flag : Bool} {c : ConLeche.Name} {us : List ConLeche.Level}
    {cv : ConstantVal} {value : ConLeche.Expr} {hint : ReducibilityHint}
    (head : e.getAppFn = .const c us) (found : ctx.find? c = some (.defnInfo cv value hint)) :
    ¬WalkAt source stage ps view P ctx n (.field act prog dep kb e (.nested flag) w) := by
  intro h
  rcases walk_visible h with ⟨a, b, eq⟩ | ⟨c', us', np, cs, he, hc⟩
  · rw [eq] at head
    cases head
  · rw [head] at he
    obtain ⟨rfl, rfl⟩ := ConLeche.Expr.const.inj he
    simp [nestContainer, found] at hc

end VLean.FamilySoundness.NestedPositiveWalkControls
