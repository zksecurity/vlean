import Proof.TermAdmission.NestedInstalledAgreements
import Proof.Families.NestedFireComparands

set_option autoImplicit false
namespace VLean.TermAdmission.NestedFires
open VLean.FamilySoundness.NestedFireComparands (getApp_instantiateList_const)

/-- **The plain comparands from the major's syntax.** A plain rule's comparands are the
constructor's level parameters at the recursor's levels and the first `np` leading arguments.
They are the major domain's levels and first `np` arguments exactly when the stored recursor's
major binder is the family at the constructor's own level parameters over the leading parameter
binders. -/
theorem recFireComparands_plain {rl : ConLeche.RecRule} (hfire : rl.fire = .plain) {cv : ConLeche.ConstantVal}
    {p i np : Nat} {ccLps : List ConLeche.Name} {us : List ConLeche.Level} {args : List ConLeche.Expr}
    (major : ConLeche.Expr) {dom body : ConLeche.Expr} {n : ConLeche.Name} {vs : List ConLeche.Level}
    (hlen : args.length = p + i) (hcl : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (hnp : np ≤ p)
    {pre : List ConLeche.Expr} {dom0 body0 : ConLeche.Expr} {D : ConLeche.Name}
    (hs : cv.type.stripPis (p + i) = some (pre, .forallE dom0 body0))
    (hfn0 : dom0.getAppFn = .const D (ccLps.map ConLeche.Level.param))
    (hargs0 : dom0.getAppArgs.take np = (List.range np).map fun j => ConLeche.Expr.bvar (p + i - 1 - j))
    (hres : ConLeche.piResidual (cv.type.instantiateLevelParams cv.levelParams us) args =
      some (.forallE dom body))
    (hfn : dom.getAppFn = .const n vs) :
    ConLeche.recFireComparands rl np cv.levelParams us ccLps (args ++ [major]) p =
      (vs, dom.getAppArgs.take np) := by
  have hstrip : (cv.type.instantiateLevelParams cv.levelParams us).stripPis (p + i) =
      some (pre.map (·.instantiateLevelParams cv.levelParams us),
        (ConLeche.Expr.forallE dom0 body0).instantiateLevelParams cv.levelParams us) := by
    rw [ConLeche.Expr.stripPis_instantiateLevelParams, hs]; rfl
  have hpb := ConLeche.Model.stripPis_snd_eq_piBody (p + i) hstrip
  have hres' := ConLeche.Model.Rules.piResidual_eq args hcl (by rw [hlen, hstrip]; rfl) hres
  rw [hlen, ← hpb] at hres'
  simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.instantiateList, ConLeche.Expr.forallE.injEq] at hres'
  obtain ⟨hdom, -⟩ := hres'
  have hf0 : (dom0.instantiateLevelParams cv.levelParams us).getAppFn =
      .const D ((ccLps.map ConLeche.Level.param).map (ConLeche.Level.subst cv.levelParams us)) := by
    rw [ConLeche.Expr.getAppFn_instantiateLevelParams, hfn0]; simp [ConLeche.Expr.instantiateLevelParams]
  obtain ⟨h1, h2⟩ := getApp_instantiateList_const args.reverse 0 hf0
  rw [← hdom] at h1 h2
  rw [hfn] at h1
  obtain ⟨-, rfl⟩ := ConLeche.Expr.const.inj h1
  simp only [ConLeche.recFireComparands, hfire]
  refine Prod.ext ?_ ?_
  · simp [List.map_map,Function.comp_def]
  · show List.take np (args ++ [major]) = List.take np dom.getAppArgs
    have elem : ∀ j (hj : j < np), ((ConLeche.Expr.bvar (p + i - 1 - j)).instantiateLevelParams
        cv.levelParams us).instantiateList args.reverse 0 = args[j]'(by omega) := by
      intro j hj
      simp only [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.instantiateList]
      have h2 : p + i - 1 - j - 0 < args.reverse.length := by simp [hlen]; omega
      rw [if_neg (by omega),dif_pos h2,VLean.FamilySoundness.NestedFireComparands.instantiateList_closed
        (hcl _ (List.mem_reverse.mp (List.getElem_mem h2)))]
      simp only [List.getElem_reverse]
      congr 1
      simp [hlen]; omega
    rw [h2, ConLeche.Expr.getAppArgs_instantiateLevelParams, List.map_map, ← List.map_take, hargs0,
      List.take_append_of_le_length (by omega)]
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro j hj1 hj2
      have hj : j < np := by simpa using hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      exact (elem j hj).symm

end VLean.TermAdmission.NestedFires
