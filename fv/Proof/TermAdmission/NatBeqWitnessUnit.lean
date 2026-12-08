/- Source `Unit` and `Unit.unit` at slots 22 and 23: transparent aliases of `PUnit.{1}` and
`PUnit.unit.{1}`. The steps are generic over the PUnit slot typing they read. -/
import Proof.TermAdmission.NatBeqWitnessMatch
import Proof.TermAdmission.NatAddWitnessCompletion

set_option autoImplicit false
namespace VLean.TermAdmission.NatBeqUnit
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L U)

def unitName : ConLeche.Name := .str .anonymous "Unit"
def unitCtorName : ConLeche.Name := unitName.str "unit"

/-- Source `Unit` is the transparent alias `PUnit.{1}`. -/
def unitPoint : Point := ⟨22,unitName,0,.sort L,.definition (.const 4 [L])⟩

/-- Source `Unit.unit` is `PUnit.unit.{1}`, with its type read through `Unit`. -/
def unitCtorPoint : Point := ⟨23,unitCtorName,0,.const 22 [],.definition (.const 5 [L])⟩

theorem unitStep {reserved : Point → Prop} {G : Context}
    (former : G.1.constType 4 1 (.sort U) 0) (fresh : Fresh G 22) (authentic : reserved unitPoint) :
    PointStep reserved G unitPoint (publishPoint G unitPoint) := by
  apply PointStep.admit (u := .succ L) fresh authentic
  · exact ⟨rfl,rfl,by decide⟩
  · exact ⟨_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩
  · intro v hit
    have eq : v = .const 4 [L] := (Option.some.inj hit).symm
    subst v
    refine ⟨⟨rfl,rfl,by decide⟩,_,?_,.inl rfl⟩
    exact baseFull (.check_const 4 1 0 [L] _ _ rfl former
      (.linsts_sort _ _ _ rfl (.linstls_param 0 _ _ (.lget_last [] _ _ rfl))) ⟨rfl,rfl⟩)
  · intro _ h
    cases h

/-- `Unit` unfolds to `PUnit.{1}`. -/
theorem unitUnfold (G : Context) :
    Core.DefEq (publishPoint G unitPoint).1 (publishPoint G unitPoint).2 (.const 4 [L]) (.const 22 []) false :=
  baseFull (.defeq_symm _ _ true false
    (baseFull (.defeq_red _ _ _ true true true
      (baseFull (.red_delta 22 0 0 [] (.const 4 [L]) (.sort L) (.const 4 [L]) rfl rfl rfl
        (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl,rfl⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩))
      (fun _ => baseFull (.defeq_const 4 [L] [L] true true (fun _ => rfl)
        (.lvleqa_snoc [] [] L L L .lvleqa_nil (.inl rfl)) ⟨rfl,rfl,.inr rfl⟩))
      (fun h => nomatch h) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩)) ⟨rfl,rfl,.inl rfl⟩)

theorem unitCtorStep {reserved : Point → Prop} {G : Context}
    (ctor : G.1.constType 5 1 (.const 4 [U]) 0) (fresh : Fresh (publishPoint G unitPoint) 23)
    (authentic : reserved unitCtorPoint) :
    PointStep reserved (publishPoint G unitPoint) unitCtorPoint
      (publishPoint (publishPoint G unitPoint) unitCtorPoint) := by
  apply PointStep.admit (u := L) fresh authentic
  · exact ⟨rfl,rfl,by decide⟩
  · exact ⟨_,baseFull (.check_const 22 0 0 [] _ _ rfl (.inr ⟨rfl,rfl,rfl⟩) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩),.inl rfl⟩
  · intro v hit
    have eq : v = .const 5 [L] := (Option.some.inj hit).symm
    subst v
    refine ⟨⟨rfl,rfl,by decide⟩,_,?_,.inr (unitUnfold G)⟩
    exact baseFull (.check_const 5 1 0 [L] _ _ rfl (.inl ctor)
      (.linsts_const _ _ _ _ rfl
        (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (.linstls_param 0 _ _ (.lget_last [] _ _ rfl)))) ⟨rfl,rfl⟩)
  · intro _ h
    cases h

theorem unitSlots (G : Context) :
    NatBeqMatch.UnitSlots (publishPoint (publishPoint G unitPoint) unitCtorPoint) :=
  ⟨.inl (.inr ⟨rfl,rfl,rfl⟩),.inr ⟨rfl,rfl,rfl⟩⟩

end VLean.TermAdmission.NatBeqUnit
