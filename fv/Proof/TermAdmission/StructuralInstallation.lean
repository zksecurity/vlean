import Proof.TermAdmission.StructuralFamilyReplay
import Proof.TermAdmission.StructuralPreludeRecords
import Proof.TermAdmission.PublicCanonicalPoints

set_option autoImplicit false
namespace VLean.TermAdmission.StructuralPrelude
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.SetTheory ConLeche.Model
open SmallBasis StructuralShape

def structureKeys : List Name := [.punit, .pprod, .classNat].map StructurePin.name

/-- An auxiliary's recognized families outside its replay set must not
claim a key already stored by the auxiliary. Handwritten reserved blocks
are dispatched separately. -/
def noOtherFamilyCollisions (base : Env) (replayKeys : List Name) : Bool :=
  Reserved.generatedFamilies.all (fun e =>
    (Reserved.familyRecord e.1).isSome || replayKeys.contains e.1 ||
      (familyKeys e.1 e.2).all (fun n => !(base.consts.map (·.name)).contains n))

private theorem generatedDisjoint {base : Env} {replayKeys : List Name}
    (check : noOtherFamilyCollisions base replayKeys = true) (k : Name) (id : Reserved.FamilyIdentity)
    (hand : Reserved.familyRecord k = none) (generated : Reserved.generatedFamilies.lookup k = some id)
    (off : k ∉ replayKeys) :
    ∀ n ∈ familyKeys k id, n ∉ base.consts.map (·.name) := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp generated
  have mem : (k,id) ∈ Reserved.generatedFamilies := eq ▸ List.mem_append_right l (.head r)
  have th := List.all_eq_true.mp check _ mem
  have absent : replayKeys.contains k = false := Bool.eq_false_iff.mpr (off ∘ List.contains_iff_mem.mp)
  simp only [hand,Option.isSome_none,absent,Bool.false_or] at th
  intro n hn hp
  have disjoint := List.all_eq_true.mp th _ hn
  rw [List.contains_iff_mem.mpr hp] at disjoint
  contradiction

theorem structureCasesAt {xs prior final Γ Δ b base replayKeys}
    (check : noOtherFamilyCollisions base replayKeys = true)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) :
    (∃ m, b.members = [m] ∧ m.former.name ∈ replayKeys ∧
      Reserved.blockMatches (canonical prior) b = true) ∨
    (∀ e ∈ b.entries, ∃ j,
      (auxiliaryNames xs base).constant e.constant.index = .num .anonymous j ∧
      base.find? ((auxiliaryNames xs base).constant e.constant.index) = none) := by
  classical
  by_cases known : ∃ m, b.members = [m] ∧ m.former.name ∈ replayKeys ∧
      Reserved.blockMatches (canonical prior) b = true
  · exact .inl known
  right
  intro e he
  have mem : (e.constant.index,e.constant.name) ∈ (Core.Admission.Declaration.family b).constants :=
    List.mem_map_of_mem he
  have live : (e.constant.index,e.constant.name) ∈ historyEntries (.family b :: prior) :=
    List.mem_append_left _ mem
  rcases historyNameCases hist suffix live base with ⟨key,hit,keep,_⟩ | off
  · have nd : ((Core.Admission.Declaration.family b).constants.map Prod.fst).Nodup := by
      simp only [Core.Admission.Declaration.constants,List.map_map,Function.comp_def]
      cases step <;> assumption
    cases matched : Reserved.blockMatches (canonical prior) b with
    | false => simp only [canonical,lookupOfMem nd mem,matched,ite_false,reduceCtorEq] at hit
    | true =>
      simp only [canonical,lookupOfMem nd mem,matched,ite_true,Option.some.injEq] at hit
      rw [← hit] at keep
      rcases List.mem_append.mp keep with prot | aux
      · exact (ordinary e he prot).elim
      have keys (m : Member) (one : b.members = [m]) :
          m.former.name ∉ replayKeys := fun h => known ⟨m,one,h,matched⟩
      rcases matchedFamilyKeysWith (base.consts.map (·.name))
        (fun m one id hand gen => generatedDisjoint check m.former.name id hand gen (keys m one)) step matched with
        ⟨e',he',p'⟩ | disjoint
      · exact (ordinary e' he' p').elim
      · exact (disjoint e he aux).elim
  · exact off

private theorem structuralCollisions : noOtherFamilyCollisions environment structureKeys = true := by decide

theorem familyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) : PublicFamilyExtensionsAt V xs a environment := by
  apply publicFamilyExtensionsThroughBasis keepsBasis hist coverage a
  intro prior Γ Δ b suffix priorAdmits fresh new step plain s keeps tables
  rcases structureCasesAt structuralCollisions hist suffix step plain with ⟨m,one,key,matched⟩ | fallback
  · obtain ⟨pin,_,eq⟩ := List.mem_map.mp key
    exact StructuralShape.replay hist suffix s priorAdmits fresh new step plain one eq.symm matched keeps tables
  · exact finishStage s (ordinaryStageAt hist suffix s priorAdmits fresh step plain fallback)

/-- The arithmetic model starts from the checked prelude, independent of the
source's order. Authentication alone decides which of its entries are used. -/
theorem buildPublic {V : Type _} [SetTheory V] {xs final} (hist : Admits xs final)
    (ax : AxiomHypothesis V xs)
    (points : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → p.name ≠ quotSoundName →
      PointInstallName p.name ∨ (environment.find? p.name).isSome)
    (families : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (noNested : NoNested xs) :
    ∃ (a : Nat → List Nat → V)
      (s : HistoryModel V xs final (auxiliaryNames xs environment) a environment), s.Ready := by
  obtain ⟨m,cover⟩ := modeled V
  let base := CanonicalAuxiliary.ofChecks m cover authenticated
  exact buildPublicOnAuxiliary hist ax m cover
    (base.publicPoints hist points (quotientVacant quotSoundName (by decide)))
    (familyExtensions hist families) noNested

end VLean.TermAdmission.StructuralPrelude
