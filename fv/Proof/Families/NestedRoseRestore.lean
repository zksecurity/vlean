import Proof.Families.NestedRoseCompilerProof

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested CoreSoundness
open CoreSoundness.IotaWitness (spine)

def mapBack : Restoration := restoration compiler block shadow [copies]

theorem recipeValue : RecipeInstance mapBack copies [] children :=
  ⟨_,_,.linst_skip _ _ rfl rfl,.lam_tail_nil _,.inst_skip _ _ _ rfl (by decide)⟩

theorem restoreChildren : Restore mapBack [] shadowChildren children :=
  .former _ _ copies [] [] (.head _) (spine 9 [] []) recipeValue

theorem restoreNil : Restore mapBack [] shadowNil nilValue :=
  .ctor _ _ copies 0 (sChildren.ctors.headD (sChildren.ctors.getD 0 (sRose.ctors.getD 0
    ⟨⟨0,.anonymous,.sort .zero⟩,0,.sort .zero⟩))) (listMember.ctors.getD 0 ⟨0,.anonymous,.sort .zero⟩)
    [] [.zero] [rose] [] (.head _) rfl rfl (spine 11 [] []) recipeValue (spine 0 [.zero] [rose])

theorem restoreCons : Restore mapBack [] (apps shadowCons [.bvar 3,.bvar 2])
    (apps consHead [.bvar 3,.bvar 2]) :=
  .ctor _ _ copies 1 _ _ [] [.zero] [rose] [.bvar 3,.bvar 2] (.head _)
    rfl rfl (spine 12 [] [.bvar 3,.bvar 2]) recipeValue (spine 0 [.zero] [rose])

def spineParts : Expr → Expr × List Expr
  | .app f x => let (head,args) := spineParts f; (head,args ++ [x])
  | e => (e,[])

theorem termSpine (e : Expr) : Spine e (spineParts e).1 (spineParts e).2 := by
  induction e <;> try exact .spine_head _ (by intro a b h; cases h)
  case app f a ih _ => exact .spine_app _ _ _ _ ih

theorem structuralApp {a b a' b' : Expr}
    (ordinary : ∀ (i : Nat) (us : List Level), (spineParts (.app a b)).1 = .const i us → i ∉ mapBack.auxSlots)
    (left : Restore mapBack [] a a') (right : Restore mapBack [] b b') :
    Restore mapBack [] (.app a b) (.app a' b') :=
  .app _ _ _ _ _ _ (termSpine _) ordinary left right

local macro "restoreRows" : tactic => `(tactic|
  repeat' first
  | exact restoreChildren
  | exact restoreNil
  | exact restoreCons
  | exact .plain _ (.occurs_leaf _ _ rfl)
  | (apply Restore.alias; decide)
  | apply Restore.pi
  | apply Restore.lam
  | (apply structuralApp; · intro i us hit; cases hit <;> decide))

theorem mainType : RestoredType mapBack shadowRecType recType :=
  ⟨[],_,_,rfl,.locals_after_nil _,.close_pi_nil _ rfl,by restoreRows,.close_pi_nil _ rfl⟩

theorem listType : RestoredType mapBack shadowAuxType auxType :=
  ⟨[],_,_,rfl,.locals_after_nil _,.close_pi_nil _ rfl,by restoreRows,.close_pi_nil _ rfl⟩

theorem nodeRule : RestoredRule mapBack shadowNodeRhs nodeRhs :=
  ⟨[],_,_,rfl,.locals_after_nil _,.close_lam_nil _ rfl,by restoreRows,.close_lam_nil _ rfl⟩

theorem nilRule : RestoredRule mapBack shadowNilRhs nilRhs :=
  ⟨[],_,_,rfl,.locals_after_nil _,.close_lam_nil _ rfl,by restoreRows,.close_lam_nil _ rfl⟩

theorem consRule : RestoredRule mapBack shadowConsRhs consRhs :=
  ⟨[],_,_,rfl,.locals_after_nil _,.close_lam_nil _ rfl,by restoreRows,.close_lam_nil _ rfl⟩

end VLean.FamilySoundness.NestedRose
