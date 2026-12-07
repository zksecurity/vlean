import ConLeche.Verify.InstList
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Subst
import ConLeche.Verify.Inductives.NestedRead
import ConLeche.Verify.EnvWF
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Inductives.StructBody

/-!
# The comparands of an installed nested rule

For a recursor rule firing `.nested lvls pins` whose `NestedRead` holds, `recFireComparands` at
the leading arguments plus the major is the major binder's domain's levels and first `np`
arguments of the recursor type's residual after the arguments: the pins' liftings past the index
binders, instantiated at the closed arguments, are the pins instantiated at the rule-prefix
arguments (`instantiateList_lift`). `recFireComparands_nested_of_envWF` reads the `NestedRead` off
`EnvWF`; the pins' count `np` is a hypothesis (the constructor's parameter count).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedFireComparands
open ConLeche ConLeche.Expr

theorem instantiateList_closed {v : Expr} (h : v.looseBVarsBounded 0 = true) (vs : List Expr)
    (d : Nat) : v.instantiateList vs d = v :=
  instantiateList_eq_self (looseBVarsBounded_mono (Nat.zero_le _) h)

/-- Instantiating at closed arguments, past a lift by the length of a closed prefix, drops the
prefix. -/
theorem instantiateList_lift (ys zs : List Expr)
    (hcl : ∀ v ∈ ys ++ zs, v.looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (d : Nat),
      (e.liftLooseBVars ys.length d).instantiateList (ys ++ zs) d = e.instantiateList zs d := by
  intro e
  induction e with
  | bvar j =>
    intro d
    by_cases hjd : j < d
    · simp only [liftLooseBVars, ite_eq_right (show ¬ j ≥ d by omega)]
      simp [instantiateList, hjd]
    · have h1 : j ≥ d := by omega
      have h2 : ¬ j + ys.length < d := by omega
      simp only [liftLooseBVars, ite_eq_left h1]
      rw [instantiateList, instantiateList]
      simp only [ite_eq_right h2, ite_eq_right hjd, List.length_append]
      by_cases hm : j - d < zs.length
      · have hm' : j + ys.length - d < ys.length + zs.length := by omega
        rw [dite_eq_left hm, dite_eq_left hm']
        have : (ys ++ zs)[j + ys.length - d]'(by simpa using hm') = zs[j - d] := by
          rw [List.getElem_append_right (by omega)]
          congr 1
          omega
        rw [this, instantiateList_closed (hcl _ (List.mem_append_right _ (List.getElem_mem hm))),
          instantiateList_closed (hcl _ (List.mem_append_right _ (List.getElem_mem hm)))]
      · have hm' : ¬ j + ys.length - d < ys.length + zs.length := by omega
        rw [dite_eq_right hm, dite_eq_right hm']
        congr 1
        omega
  | fvar i t => intro d; simp [liftLooseBVars, instantiateList]
  | sort u => intro d; simp [liftLooseBVars, instantiateList]
  | const n us => intro d; simp [liftLooseBVars, instantiateList]
  | lit l => intro d; simp [liftLooseBVars, instantiateList]
  | app f a ihf iha => intro d; simp [liftLooseBVars, instantiateList, ihf, iha]
  | lam t b iht ihb => intro d; simp [liftLooseBVars, instantiateList, iht, ihb]
  | forallE t b iht ihb => intro d; simp [liftLooseBVars, instantiateList, iht, ihb]
  | letE t v b iht ihv ihb => intro d; simp [liftLooseBVars, instantiateList, iht, ihv, ihb]
  | proj sn i e ih => intro d; simp [liftLooseBVars, instantiateList, ih]


theorem getApp_instantiateList_const {c : Name} {us : List Level} (xs : List Expr) (d : Nat) :
    ∀ {e : Expr}, e.getAppFn = .const c us →
      (e.instantiateList xs d).getAppFn = .const c us ∧
      (e.instantiateList xs d).getAppArgs = e.getAppArgs.map (·.instantiateList xs d)
  | .app f a, h => by
    obtain ⟨h1, h2⟩ := getApp_instantiateList_const xs d (e := f) (by simpa [getAppFn] using h)
    simp [instantiateList, getAppFn, getAppArgs, h1, h2]
  | .const n us', h => by simp_all [getAppFn, instantiateList, getAppArgs]
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [getAppFn] at h

theorem lift_instantiateLevelParams (ks : List Name) (us : List Level) (n : Nat) :
    ∀ (e : Expr) (c : Nat), (e.liftLooseBVars n c).instantiateLevelParams ks us =
      (e.instantiateLevelParams ks us).liftLooseBVars n c := by
  intro e
  induction e with
  | bvar j => intro c; simp only [liftLooseBVars, instantiateLevelParams]; split <;> rfl
  | fvar i t => intro c; simp [liftLooseBVars, instantiateLevelParams]
  | sort u => intro c; simp [liftLooseBVars, instantiateLevelParams]
  | const m us' => intro c; simp [liftLooseBVars, instantiateLevelParams]
  | lit l => intro c; simp [liftLooseBVars, instantiateLevelParams]
  | app f a ihf iha => intro c; simp [liftLooseBVars, instantiateLevelParams, ihf, iha]
  | lam t b iht ihb => intro c; simp [liftLooseBVars, instantiateLevelParams, iht, ihb]
  | forallE t b iht ihb => intro c; simp [liftLooseBVars, instantiateLevelParams, iht, ihb]
  | letE t v b iht ihv ihb =>
    intro c; simp [liftLooseBVars, instantiateLevelParams, iht, ihv, ihb]
  | proj sn i e ih => intro c; simp [liftLooseBVars, instantiateLevelParams, ih]

theorem instSpine_reverse (as : List Expr) (e : Expr) :
    Expr.instSpine as (as.length - 1) e = e.instantiateList as.reverse 0 :=
  Model.Rules.instSpine_eq_instantiateList' as e

/-- **The comparands of a nested rule are the major domain's levels and pins.** -/
theorem recFireComparands_nested {resolves : Expr → Bool} {cv : ConstantVal} {rl : RecRule}
    {p i np : Nat} {lvls : List Level} {pins : List Expr} {ccLps : List Name}
    (hread : NestedRead resolves cv.levelParams cv.type (p + i) p np lvls pins)
    (hfire : rl.fire = .nested lvls pins) {us : List Level} {args : List Expr} (major : Expr)
    {dom body : Expr} {n : Name} {vs : List Level}
    (hlen : args.length = p + i) (hcl : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (hres : ConLeche.piResidual (cv.type.instantiateLevelParams cv.levelParams us) args =
      some (.forallE dom body))
    (hfn : dom.getAppFn = .const n vs) :
    recFireComparands rl np cv.levelParams us ccLps (args ++ [major]) p =
      (vs, dom.getAppArgs.take np) := by
  obtain ⟨-, -, hpins, pre, dom0, body0, D, hs, hfn0, hargs0, hnp⟩ := hread
  have hip : p + i - p = i := by omega
  rw [hip] at hargs0
  -- the telescope of the level-instantiated type
  have hstrip : (cv.type.instantiateLevelParams cv.levelParams us).stripPis (p + i) =
      some (pre.map (·.instantiateLevelParams cv.levelParams us),
        (Expr.forallE dom0 body0).instantiateLevelParams cv.levelParams us) := by
    rw [stripPis_instantiateLevelParams, hs]; rfl
  have hpb := Model.stripPis_snd_eq_piBody (p + i) hstrip
  have hres' := Model.Rules.piResidual_eq args hcl (by rw [hlen, hstrip]; rfl) hres
  rw [hlen, ← hpb] at hres'
  simp only [Expr.instantiateLevelParams, instantiateList, Expr.forallE.injEq] at hres'
  obtain ⟨hdom, -⟩ := hres'
  have hf0 : (dom0.instantiateLevelParams cv.levelParams us).getAppFn =
      .const D (lvls.map (Level.subst cv.levelParams us)) := by
    rw [getAppFn_instantiateLevelParams, hfn0]; simp [instantiateLevelParams]
  obtain ⟨h1, h2⟩ := getApp_instantiateList_const args.reverse 0 hf0
  rw [← hdom] at h1 h2
  rw [hfn] at h1
  obtain ⟨-, rfl⟩ := Expr.const.inj h1
  rw [h2, getAppArgs_instantiateLevelParams, hargs0]
  have hcl' : ∀ a ∈ args.reverse, a.looseBVarsBounded 0 = true := fun a ha =>
    hcl a (List.mem_reverse.mp ha)
  have hsplit : args.reverse = (args.drop p).reverse ++ (args.take p).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hdl : ((args.drop p).reverse).length = i := by simp [hlen]
  simp only [recFireComparands, hfire, List.take_append_of_le_length (show p ≤ args.length by omega)]
  refine Prod.ext rfl ?_
  simp only [List.map_append, List.map_map]
  rw [List.take_left' (by simp [hnp])]
  refine List.map_congr_left fun q hq => ?_
  have hb := (hpins q hq).2.2.2
  have hbi : (q.instantiateLevelParams cv.levelParams us).looseBVarsBounded p = true := by
    rw [looseBVarsBounded_instantiateLevelParams]; exact hb
  have hcl'' : ∀ v ∈ (args.drop p).reverse ++ (args.take p).reverse,
      v.looseBVarsBounded 0 = true := fun v hv => by
    rw [← hsplit] at hv; exact hcl' v hv
  have hK := instantiateList_lift _ _ hcl'' (q.instantiateLevelParams cv.levelParams us) 0
  rw [hdl, ← hsplit] at hK
  have hlt : (args.take p).length - 1 = p - 1 := by simp [hlen]
  have hsp := instSpine_reverse (args.take p) (q.instantiateLevelParams cv.levelParams us)
  rw [hlt] at hsp
  simp only [Function.comp_apply]
  rw [hsp, lift_instantiateLevelParams, hK]

/-- **At an installed nested rule**: a well-formed environment stores the rule's `NestedRead`, so
the comparands are the major domain's levels and first `np` arguments, for `np` the pins'
count. -/
theorem recFireComparands_nested_of_envWF {env : Env} (henv : EnvWF env) {r : Name}
    {cv : ConstantVal} {p i : Nat} {ik : Bool} {rules : List RecRule}
    (hfind : env.find? r = some (.recInfo cv (p + i) p ik rules)) {rl : RecRule}
    (hrl : rl ∈ rules) {lvls : List Level} {pins : List Expr}
    (hfire : rl.fire = .nested lvls pins) {np : Nat} (hnp : pins.length = np)
    {ccLps : List Name} {us : List Level} {args : List Expr} (major : Expr)
    {dom body : Expr} {n : Name} {vs : List Level}
    (hlen : args.length = p + i) (hcl : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (hres : ConLeche.piResidual (cv.type.instantiateLevelParams cv.levelParams us) args =
      some (.forallE dom body))
    (hfn : dom.getAppFn = .const n vs) :
    recFireComparands rl np cv.levelParams us ccLps (args ++ [major]) p =
      (vs, dom.getAppArgs.take np) := by
  have hc := (henv.consts _ (Env.find?_mem hfind)).2.2.2.2.2 cv (p + i) p ik rules rfl rl hrl
  have hread := hc.2.2.2.2 lvls pins hfire
  subst hnp
  exact recFireComparands_nested hread hfire major hlen hcl hres hfn

end VLean.FamilySoundness.NestedFireComparands
