import Proof.AdmissionSoundness.ProjectionGuard

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name Env ProjTable IndCaps ConstantVal)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The fixed-point family and the circuit's field comparisons supply this
-- data at each universe instance. No projection equation is assumed.
structure StructureInstance (M : Name → List Nat → V) (φ : Name → Nat) (us : List ConLeche.Level)
    (t : ProjTable) (former ctor : ConstantVal) (caps : IndCaps) where
  family : StructFam V
  formerValue : family.L = M t.structName (lv φ us)
  constructorValue : family.K = M t.ctor (lv φ us)
  parameters : family.nP = t.numParams
  fields : family.nF = t.numFields
  telescope : CtorTele family M φ (ctor.type.instantiateLevelParams t.levelParams us)
  smallAtZero : family.w = 0 → ∀ u, ConLeche.formerResSort former.type = some u →
    u.isAlwaysZero = false → ∀ ts, FitsS family.pars ts → TeleIn 0 (family.fields ts)
  formerAtZero : family.w = 0 → ∀ ts, FitsS family.pars ts →
    TowerPath (caps.nparams + caps.nIdx) (evalS M φ (former.type.instantiateLevelParams former.levelParams us)) 0

-- Arbitrary parameter counts, dependent fields and Prop-valued instances.
-- The table entry computes on a positive tuple; at Prop the use-site guard
-- justifies the selected projection via the stored constructor telescope.
theorem installStructureTable {E : Env} (m : EnvModel V E) (t : ProjTable)
    (former ctor : ConstantVal) (caps : IndCaps)
    (found : E.find? t.structName = some (.indInfo former caps))
    (constructor : E.find? t.ctor = some (.ctorInfo ctor t.numParams t.numFields t.structName))
    (fp : former.levelParams = t.levelParams) (cp : ctor.levelParams = t.levelParams)
    (plain : ConLeche.reservedBasisNames.contains t.structName = false)
    (plainCtor : ConLeche.reservedBasisNames.contains t.ctor = false)
    (strip : (ctor.type.stripPis (t.numParams+t.numFields)).isSome = true)
    (bodies : ConLeche.structProjBodies t.structName t.numParams t.numFields ctor.type = some t.bodies)
    (instances : ∀ φ us, us.length = t.levelParams.length →
      Nonempty (StructureInstance m.M φ us t former ctor caps)) :
    ∃ out : EnvModel V (E.pushDelta [] [t]), out.M = m.M ∧ out.lfpBlocks = m.lfpBlocks ∧
      ∀ i, (E.pushDelta [] [t]).findProj? t.structName i =
        if i < t.numFields then some (t.entry i) else none := by
  have present : (E.find? t.structName).isSome := by rw [found]; rfl
  have wf := m.wf.consts _ (ConLeche.Env.find?_mem constructor)
  have wfT : ConLeche.TableWF E t := projectionTableWF bodies present wf.1 (cp ▸ wf.2.1) wf.2.2.1 wf.2.2.2.1
  have head : ConLeche.TableHead E t := ⟨plain,reservedBasisNames_str_rec' plain,plainCtor,
    ⟨former,caps,found,fp⟩,⟨ctor,t.structName,constructor,cp,strip⟩⟩
  have tower (φ : Name → Nat) : TowerOk (E.pushDelta [] [t]) m.M φ := by
    have lookup : ∃ cv cs, E.find? t.structName = some (.indInfo cv cs) ∧ cv.levelParams = t.levelParams :=
      ⟨former,caps,found,fp⟩
    apply TowerOk.pushTable (m.laws.tower_ok φ)
    · apply towerTableLawS_of lookup
      intro us len
      obtain ⟨f⟩ := instances φ us len
      refine ⟨f.family,f.formerValue,f.constructorValue,f.parameters,f.fields,?_⟩
      intro cv _ _ _ hit
      rw [constructor] at hit
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hit)
      rw [cp]; exact f.telescope
    · intro i hi
      apply towerEntryLawS_of rfl rfl hi lookup constructor cp
      intro us len
      obtain ⟨f⟩ := instances φ us len
      have wd := (m.const_at constructor (us := us) (cp ▸ len) φ ConLeche.σ₀ ConLeche.ρ₀).1.1
      change WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (ctor.type.instantiateLevelParams ctor.levelParams us) at wd
      rw [cp] at wd
      refine ⟨f.family,f.formerValue,f.constructorValue,f.parameters,f.fields,by rw [cp]; exact f.telescope,?_,?_⟩
      · intro ts fs hp hf positive
        rw [show (t.entry i).body = t.bodies.toList.getD i default from array_getD_toList _ _ _]
        exact structEntry_hpos f.family (f.parameters ▸ f.fields ▸ bodies) wf.2.2.2.1 f.telescope wd
          (f.fields ▸ hi) ts fs hp hf positive
      · intro zero guard
        exact projectionAtZero f.family found cp f.parameters f.fields hi strip bodies wf.2.2.2.1 f.telescope wd
          (f.smallAtZero zero) (f.formerAtZero zero) guard
  obtain ⟨out,same,blocks⟩ := m.pushTables (Q := [t]) (m.wf.pushTable wfT)
    (fun t' h => List.mem_singleton.mp h ▸ head) tower
  exact ⟨out,same,blocks,pushedProjection present⟩

end VLean.AdmissionSoundness
