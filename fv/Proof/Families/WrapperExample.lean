import Proof.Families.ExampleTyping

set_option autoImplicit false
namespace VLean.Core.Families.Example.Wrapper
open CoreSoundness
open CoreSoundness.Recursive (baseFull)

-- outParam.{1} Prop strips to Prop. The same variable can be shared
-- when the constructor gives the unwrapped type for that parameter.
private def wrapper := Expr.const 0 [.succ .zero]
private def prop := Expr.sort .zero
private def wrapped := Expr.app wrapper prop
private def body := Expr.lam (.sort (.param 0)) (.bvar 0)
private def ty := Expr.pi (.sort (.param 0)) (.sort (.param 0))
private def annotations (c : Nat) : Option Nat := if c = 0 then some 1 else none

private def context (Γ : Context) : Context :=
  ({Γ.1 with
    natOpClass := fun _ => 0
    eliminator := fun _ => false
    constValue := fun c t q => c = 0 ∧ t = body ∧ q = 0
    constType := fun c a t q => c = 0 ∧ a = 1 ∧ t = ty ∧ q = 0},Γ.2)

private theorem inner : Strips annotations wrapped prop :=
  .wrapper (.spine_app wrapper prop wrapper [] (.spine_head _ (fun _ _ h => nomatch h)))
    rfl (.keep (.spine_head _ (fun _ _ h => nomatch h)) (fun _ _ h => nomatch h))

private theorem converts (Γ : Context) : Converts (context Γ) wrapped prop := by
  let C := context Γ
  let lam := Expr.lam (.sort (.succ .zero)) (.bvar 0)
  have delta : Checked.Red C.1 C.2 wrapper lam := baseFull <| .red_delta 0 1 0 _ body ty lam rfl rfl rfl
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ (.linsts_lam _ _ _ _ _ rfl
      (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))
      (.linsts_skip _ _ rfl rfl)) ⟨rfl,rfl⟩
  have unfoldApp : Checked.Red C.1 C.2 wrapped (.app lam prop) :=
    baseFull (.red_app _ _ _ delta ⟨rfl,rfl⟩)
  have beta : Checked.Red C.1 C.2 (.app lam prop) prop :=
    baseFull (.red_beta _ _ _ _ (plugCorrect [prop] rfl (.bvar 0) 0 (by decide)) ⟨rfl,rfl⟩)
  exact Or.inr <| baseFull (.defeq_red _ _ _ false false false
    (baseFull (.red_trans _ _ _ unfoldApp beta ⟨rfl,rfl⟩)) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial)
    ⟨rfl,rfl,Or.inl rfl⟩)

theorem openWrapper (Γ : Context) :
    Opens annotations (context Γ) false 0 (.pi wrapped prop) [.fvar 0 prop] [wrapped] prop ∧
    Opens annotations (context Γ) true 1 (.pi prop prop) [.fvar 0 prop] [prop] prop :=
  ⟨.pi (.inl rfl) (fun _ => inner) (converts Γ)
      (.inr ⟨_,_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩) ⟨by decide,by decide⟩
      ⟨trivial,rfl,by decide,trivial⟩ rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl),
   .pi (.inl rfl) (fun h => nomatch h) (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      ⟨trivial,rfl,by decide,trivial⟩ rfl (.inst_skip _ _ _ rfl (by decide)) (.nil _ rfl)⟩

end VLean.Core.Families.Example.Wrapper
