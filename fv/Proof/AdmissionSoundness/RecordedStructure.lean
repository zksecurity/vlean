import Proof.AdmissionSoundness.StructureTable
import Proof.AdmissionSoundness.ParameterizedConstructor

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name Env ProjTable IndCaps ConstantVal)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem emptyIndexTele {n : Nat} (T : TeleS V n) (h : n = 0) (w : Nat) :
    piTele T (fun _ => (univ w : V)) = univ w := by
  subst n
  cases T
  rfl

-- At a zero-valued instance the recorded former is a tower over Prop.
-- This uses its interpretation in the installed environment, also for
-- a former whose stored type exposes its final sort only after reduction.
theorem recordedFormerTower {E : Env} (m : EnvModel V E) {d : BlockData V}
    (recorded : d.toLfp ∈ m.lfpBlocks) {mm : Nat} (member : mm < d.k)
    (indices : d.nIdx mm = 0) {former : ConstantVal} {caps : IndCaps}
    (found : E.find? (d.toLfp.member mm) = some (.indInfo former caps))
    (φ : Name → Nat) (us : List ConLeche.Level) (len : us.length = d.lps.length)
    (zero : d.w (ConLeche.Level.assign d.lps (lv φ us)) = 0) {ps : List V}
    (fits : FitsS (d.pars mm (ConLeche.Level.assign d.lps (lv φ us))) ps) :
    TowerPath (caps.nparams + caps.nIdx)
      (evalS m.M φ (former.type.instantiateLevelParams former.levelParams us)) 0 := by
  obtain ⟨cv,cs,hit,lps,count,_,read,_⟩ := (m.lfp_ok _ recorded).2.2.1 mm member
  rw [found] at hit
  obtain ⟨rfl,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hit)
  have wf : former.type.allLevelParamsDefined former.levelParams = true := (m.wf.consts _ (ConLeche.Env.find?_mem found)).2.1
  change TowerPath _ (eval m.M φ ConLeche.σ₀ ConLeche.ρ₀ _) _
  rw [eval_instLevels_assign (us := us) (lps ▸ len) wf, lps]
  change TowerPath _ (evalS m.M (ConLeche.Level.assign d.lps (lv φ us)) _) _
  rw [read,← count]
  change TowerPath (d.nP + d.nIdx mm)
    (piTele (d.pars mm _) fun ps => piTele (d.ids mm _ ps) fun _ => univ (d.w _)) 0
  simp only [zero,emptyIndexTele _ indices,indices,Nat.add_zero]
  exact towerPath_of_fits 0 fits

-- Construct the structure instance of the generated table from the recorded
-- block. Its ordinary and proof-grade branches use the same fitted telescope.
theorem recordedStructure {E : Env} (m : EnvModel V E) {d : BlockData V}
    (recorded : d.toLfp ∈ m.lfpBlocks) {mm : Nat} (member : mm < d.k)
    (one : d.nctors mm = 1) (indices : d.nIdx mm = 0)
    (t : ProjTable) (former ctor : ConstantVal) (caps : IndCaps)
    (found : E.find? (d.toLfp.member mm) = some (.indInfo former caps))
    (ctorFound : E.find? t.ctor = some (.ctorInfo ctor t.numParams t.numFields t.structName))
    (params : d.nP = t.numParams) (fields : d.nF mm 0 = t.numFields)
    (tables : t.levelParams = d.lps) (levels : ctor.levelParams = d.lps)
    (formerAt : ∀ vals, d.formerLeaf mm vals = m.M t.structName vals)
    (ctorAt : ∀ vals : List Nat, vals.length = d.lps.length → d.ctorLeaf mm 0 vals = m.M t.ctor vals)
    (fitsPars : ∀ ψ ts, FitsS (d.params ψ) ts → FitsS (d.pars mm ψ) ts)
    (telescope : ∀ ψ ys, ys.length = d.nP + d.nF mm 0 →
      (FitsS (teleS m.M ψ ys.length ctor.type) ys ↔ FitsS (d.params ψ) (ys.take d.nP) ∧
        FitsS (d.fields ψ mm 0 (ys.take d.nP) (d.toLfp.holes ψ (ys.take d.nP)
          (d.toLfp.carrier ψ (ys.take d.nP)))) (ys.drop d.nP)))
    (sort : ∀ u, ConLeche.formerResSort former.type = some u → ∀ ψ, u.eval ψ = d.w ψ)
    (small : (∃ ψ, d.w ψ ≠ 0) → ∀ ψ ps, FitsS (d.params ψ) ps → ∀ hs,
      TeleIn (d.w ψ) (d.fields ψ mm 0 ps hs)) :
    ∀ φ us, us.length = t.levelParams.length →
      Nonempty (StructureInstance m.M φ us t former ctor caps) := by
  intro φ us len
  rw [tables] at len
  let ψ := ConLeche.Level.assign d.lps (lv φ us)
  let F := StructFam.ofBlock (m.lfp_ok _ recorded).1 member one indices (lv φ us)
  refine ⟨⟨F,formerAt _,ctorAt _ (by simpa using len),params,fields,?_,?_,?_⟩⟩
  · intro ys hy
    rw [tables,teleS_instLevels_assign len (levels ▸ (m.wf.consts _ (ConLeche.Env.find?_mem ctorFound)).2.1)]
    exact telescope ψ ys hy
  · intro zero u hu nonzero ts fit
    have nonprop : ∃ ξ, d.w ξ ≠ 0 := by
      apply Classical.byContradiction
      intro h
      have allZero (ξ : Name → Nat) : d.w ξ = 0 := Classical.byContradiction (fun hz => h ⟨ξ,hz⟩)
      rw [ConLeche.Level.isAlwaysZero_of_eval (fun ξ => (sort _ hu _).trans (allZero ξ))] at nonzero
      contradiction
    change d.w ψ = 0 at zero
    exact zero ▸ small nonprop ψ ts fit _
  · intro zero ts fit
    exact recordedFormerTower m recorded member indices found φ us len zero (fitsPars ψ ts fit)

end VLean.AdmissionSoundness
