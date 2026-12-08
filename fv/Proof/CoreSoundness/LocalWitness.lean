import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.LocalBase
import Proof.CoreLocality.Examples

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow)

private def axioms : Environment := { Examples.env with
  kind := fun c => if c = 2 then .definition else .axiomSlot
  constType := fun c n t p => c ≤ 2 ∧ n = 0 ∧ t = .sort .zero ∧ p = c + 1
  constValue := fun c v p => c = 2 ∧ v = .const 0 [] ∧ p = 3 }

private theorem unfoldAt (s : Environment) (ds : RecursorRows.Declarations)
    (val : s.constValue 2 (.const 0 []) 3) (ty : s.constType 2 0 (.sort .zero) 3)
    (cls : s.natOpClass 2 = 0) (elim : s.eliminator 2 = false) :
    Core.Red s ds (.const 2 []) (.const 0 []) :=
  .step (fun _ => False) (.core (.base (.red_delta 2 0 3 [] (.const 0 []) _ _ rfl cls elim
    val ty (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩))) (fun _ h => h.elim)

theorem twoAxioms :
    ∃ (s : Environment) (keep : Nat → Prop),
      s.kind 0 = .axiomSlot ∧ s.kind 1 = .axiomSlot ∧ s.kind 2 = .definition ∧
      s.constType 0 0 (.sort .zero) 1 ∧ s.constType 1 0 (.sort .zero) 2 ∧
      s.constType 2 0 (.sort .zero) 3 ∧ s.constValue 2 (.const 0 []) 3 ∧
      keep 0 ∧ ¬keep 1 ∧ keep 2 ∧ Closed s RecursorRows.emptyDeclarations keep ∧
      (∀ n t p, ¬(source s keep).constType 1 n t p) ∧
      Core.Red s RecursorRows.emptyDeclarations (.const 2 []) (.const 0 []) ∧
      Core.Red (source s keep) (tables RecursorRows.emptyDeclarations keep)
        (.const 2 []) (.const 0 []) := by
  let k := fun i : Nat => i ≠ 1
  have ty : axioms.constType 2 0 (.sort .zero) 3 := ⟨by decide,rfl,rfl,rfl⟩
  have val : axioms.constValue 2 (.const 0 []) 3 := ⟨rfl,rfl,rfl⟩
  refine ⟨axioms,k,rfl,rfl,rfl,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,ty,val,
    by decide,by decide,by decide,?_,fun _ _ _ a => a.1 rfl,unfoldAt _ _ val ty rfl rfl,
    unfoldAt _ _ ⟨by decide,val⟩ ⟨by decide,ty⟩ rfl rfl⟩
  constructor
  · constructor
    · rintro _ _ _ _ _ ⟨_,_,rfl,_⟩; trivial
    · rintro _ _ _ _ ⟨_,rfl,_⟩; change (0 : Nat) ≠ 1; decide
    · intro c n t p pin _
      simp [ImplicitPin,axioms,Examples.env] at pin
  · intro _ _ _ h; exact h.elim
  · intro _ _ _ _ _ _ h; exact h.elim

private theorem missingNatural (s : Environment) (ds : RecursorRows.Declarations)
    (h : Core.Check s ds (.natLit 0) (.const 0 [])) : NatCtorSlot s false := by
  cases h with
  | step _ row _ =>
    cases row with
    | core row =>
      cases row with
      | base br => cases br with | check_nat _ _ _ _ _ _ _ pkg _ => exact pkg.1

private theorem rawProvider (s : Environment) (ds : RecursorRows.Declarations)
    (h : Erased.Check s ds (.natLit 0) (.const 0 [])) : ∃ t p, s.constType 0 0 t p := by
  cases h with
  | step _ row _ =>
    cases row with
    | core row =>
      cases row with
      | base br => cases br with | check_nat => exact ⟨_,_,by assumption⟩

theorem literalRead :
    let s := Examples.natConstructorEnv
    let ds := RecursorRows.emptyDeclarations
    let e := Expr.natLit 0
    let t := Expr.const 0 []
    let keep := fun c : Nat => c ≠ 1
    Kept keep e ∧ Kept keep t ∧
      s.natCtorAddress 1 = some false ∧ s.constType 1 0 t 1 ∧
      Core.Check s ds e t ∧ ¬Core.Check (source s keep) (tables ds keep) e t ∧
      Erased.Check s ds e t ∧ ¬Erased.Check (source s (fun _ => False)) (tables ds (fun _ => False)) e t := by
  let s := Examples.natConstructorEnv
  have ty (c : Nat) (hc : c < 3) : s.constType c 0 (Examples.natConstructorType c) 1 :=
    ⟨hc,rfl,rfl,rfl⟩
  have nat : NatSlots s := ⟨⟨1,1,_,rfl,ty _ (by decide)⟩,⟨2,1,_,rfl,ty _ (by decide)⟩⟩
  have bounded : natBounded 0 := by unfold natBounded; decide
  refine ⟨trivial,by change (0 : Nat) ≠ 1; decide,rfl,ty 1 (by decide),
    .step (fun _ => False) (.core (.base (.check_nat _ _ 1 _ bounded rfl (ty 0 (by decide)) nat ⟨rfl,rfl⟩)))
      (fun _ h => h.elim),?_,
    .step (fun _ => False) (.core (.base (.check_nat _ _ 1 _ bounded rfl (ty 0 (by decide)) trivial ⟨rfl,rfl⟩)))
      (fun _ h => h.elim),?_⟩
  · rintro h
    obtain ⟨c,p,t,ad,kept,_⟩ := missingNatural _ _ h
    cases c with
    | zero => cases ad
    | succ c => cases c with
      | zero => exact kept rfl
      | succ c => cases c <;> cases ad
  · intro h
    obtain ⟨_,_,absent,_⟩ := rawProvider _ _ h
    exact absent

end VLean.CoreSoundness.Locality
