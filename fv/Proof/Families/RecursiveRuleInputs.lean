import Proof.Families.RecursiveRecursor
import ConLeche.Model.Inductives.GenFitWire
import ConLeche.Model.Inductives.BlockTables

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name ConstantVal RecRule Level)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env}
variable (m : EnvModel V E) (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
variable (cv : ConstantVal) (grade : (Name → Nat) → Nat)
variable (calls : (Name → Nat) → List V → Nat → Nat → List V → List (GenIh V))

private noncomputable abbrev families (ψ : Name → Nat) :=
  recursiveRecursorFamily m D recorded member ψ cv.type (grade ψ) (calls ψ)

private abbrev prefixSize (D : LfpDatum V) := D.nP + 1 + D.nctors 0
private abbrev majorSize (D : LfpDatum V) := prefixSize D + D.nIdx 0

-- A stored rule takes the constructor parameters from the leading arguments
-- of the recursor. Reading the same prefix at K gives the same parameters.
theorem recursiveRuleParameters (M : Name → List Nat → V) (φ : Name → Nat)
    {rl : RecRule} (plain : rl.fire = .plain) :
    GenParsRead m M (families m D recorded member cv grade calls) φ cv (prefixSize D) rl 0 ∧
    GenParsAgree m M (families m D recorded member cv grade calls) φ cv (majorSize D) (prefixSize D) rl 0 := by
  constructor
  · intro us len np xs ps nparams nxs _ read
    change np = D.nP at nparams
    subst np
    change xs.take D.nP = ps
    obtain ⟨size,entries⟩ := read
    have le : D.nP ≤ xs.length := by rw [nxs]; unfold prefixSize; omega
    refine list_eq_of_getD (d := empty) (by simp [List.length_take,le,size]) fun i hi => ?_
    have lt : i < D.nP := by simpa [List.length_take,le] using hi
    have entry := entries i lt
    rw [plain] at entry
    simpa [List.getD_eq_getElem?_getD,List.getElem?_take,lt] using entry.symm
  · intro us _ np usj xs nparams nxs
    change np = D.nP at nparams
    subst np
    constructor
    · intro _ _ i hi _ _ _
      change ((xs.take (prefixSize D)).take D.nP).getD i empty = xs.getD i empty
      have within : i < prefixSize D := by unfold prefixSize; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_take,hi,within]
    · intro levels pins nested
      rw [plain] at nested
      contradiction


-- A use of the recursor at actual universe arguments reads its declared
-- telescope in the constructor model at the positional level assignment.
theorem recursiveRuleSpine {M : Name → List Nat → V} (agree : AgreeOn E m.M M)
    (resolved : cv.type.constsResolve E = true)
    (levels : cv.type.allLevelParamsDefined cv.levelParams = true)
    {ds : List ConLeche.Expr}
    (result : cv.type.stripPis (majorSize D + 1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (majorSize D - D.nP)) (ConLeche.structPsAt 1 (D.nIdx 0))) (.bvar 0))) (φ : Name → Nat) :
    GenSpine M (families m D recorded member cv grade calls) φ cv (majorSize D) (prefixSize D) 0 := by
  refine ⟨rfl,?_⟩
  intro us len
  refine ⟨rfl,fun as => ?_,fun as fit => ?_⟩
  · rw [teleS_instLevels_assign len levels]
    unfold teleS
    rw [← evalTele_congr_M agree _ ConLeche.ρ₀ resolved]
    rfl
  · rw [recursiveRecursorBody m D recorded member _ _ _ (calls _) result as fit]
    unfold bodyS
    rw [ConLeche.Sem.piBody_instLevels,eval_instLevels_assign len (piBody_allLevelParamsDefined _ levels)]
    exact (eval_congr_M agree _ (constsResolve_piBody _ resolved)).symm

-- At the collapsed Prop value the iota law compares a parameter only when
-- both argument lists carry a value different from the point at its index.
theorem recursiveRuleComparedParameters (M : Name → List Nat → V) (φ : Name → Nat)
    {rl : RecRule} (plain : rl.fire = .plain) :
    GenParsCond m M (families m D recorded member cv grade calls) φ cv (majorSize D) (prefixSize D) rl 0 := by
  intro us _ np usj xs ys hn hx same _ hit i hi left right
  change np = D.nP at hn
  subst np
  have within : i < prefixSize D := by unfold prefixSize; omega
  have withinMajor : i < majorSize D := Nat.lt_of_lt_of_le within (Nat.le_add_right ..)
  have xvalid : i < xs.length := hx ▸ withinMajor
  have yvalid : i < ys.length := by
    apply Classical.byContradiction
    intro h
    apply left
    simp [List.getD_eq_getElem?_getD,List.getElem?_take,hi,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]
  change ((xs.take (prefixSize D)).take D.nP).getD i pt ≠ pt at right
  change (ys.take D.nP).getD i pt = ((xs.take (prefixSize D)).take D.nP).getD i pt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hi,if_pos within,
    List.getElem?_eq_getElem xvalid,List.getElem?_eq_getElem yvalid,Option.getD_some] at left right ⊢
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem xvalid,
    List.getElem?_eq_getElem yvalid,Option.getD_some] using same plain hit i hi withinMajor
      (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem yvalid] using left)
      (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem xvalid] using right)

-- The constructor information comes from the fixed point already recorded
-- before the recursor was added. Extending the environment preserves that
-- record, including the field count used by the rule.
theorem recursiveRuleConstructor (extended : EnvExtS E F) {rl : RecRule} {j : Nat}
    (ordinal : j < D.nctors 0) (owner : rl.ctor = D.ctorName 0 j)
    (fields : rl.nfields = D.nF 0 j) :
    GenCtorId F (families m D recorded member cv grade calls) rl 0 := by
  have ok := LfpOk.transport m.wf (M' := m.M) (fun _ _ => rfl)
    (fun n ci hf _ => extended.find n ci hf) (m.lfp_ok D recorded)
  obtain ⟨v,iT,found,_⟩ := ok.2.2.2.1.2 0 member j ordinal
  intro ψ
  refine ⟨j,ordinal,owner,?_,ok.2.2.2.2.1,member⟩
  intro v' np nf parent lookup
  rw [owner,found] at lookup
  cases lookup
  exact fields

theorem recursiveRuleLevels (extended : EnvExtS E F) (φ : Name → Nat) {rl : RecRule} {j : Nat}
    (ordinal : j < D.nctors 0) (owner : rl.ctor = D.ctorName 0 j) (plain : rl.fire = .plain)
    (nodup : D.lps.Nodup) (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) :
    GenLvAt F (families m D recorded member cv grade calls) φ cv (prefixSize D) rl 0 := by
  obtain ⟨v,iT,found,_,levels,_⟩ := (m.lfp_ok D recorded).2.2.2.1.2 0 member j ordinal
  intro us len v' np nf parent lookup
  rw [owner,extended.find _ _ found] at lookup
  cases lookup
  refine ⟨levels,?_,?_⟩
  · exact levels ▸ nodup
  · change lv φ (cmpLevels rl D.nP cv v (prefixSize D) us) =
      D.lps.map (Level.assign cv.levelParams (lv φ us))
    simp only [cmpLevels,ConLeche.recFireComparands,plain,lv,levels,List.map_map]
    apply List.map_congr_left
    intro p hp
    rw [Function.comp_apply, Level.eval_subst]
    exact (assign_map_eval φ cv.levelParams us len p (formals p hp)).symm


-- Fitting the fired constructor implies membership in the recursor's
-- major domain, at the same parameters and the constructor’s result indices.
theorem recursiveRuleFit (extended : EnvExtS E F) {M : Name → List Nat → V} (agree : AgreeOn E m.M M)
    (own : LfpOwn E D) (φ : Name → Nat) {rl : RecRule} {j : Nat} (ordinal : j < D.nctors 0)
    (owner : rl.ctor = D.ctorName 0 j) (fields : rl.nfields = D.nF 0 j) (plain : rl.fire = .plain)
    (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) :
    GenFit2DecL F M (families m D recorded member cv grade calls) φ cv (majorSize D) (prefixSize D) rl 0 := by
  apply genFit2_of m agree extended (by decide)
    (recursiveRuleConstructor m D recorded member cv grade calls extended ordinal owner fields)
    (recRuleLevelsS_plain plain)
    (recursiveRuleLevels m D recorded member cv grade calls extended φ ordinal owner plain (lfpOwn_lps_nodup recorded own member) formals)
    (fun _ => recorded) (fun _ => own.ctorConcl)
    (fun _ => lfpCtorParsBackS_of (m.lfp_ok D recorded).2.2.2.2.2.1)
    (fun _ => (m.lfp_ok D recorded).2.2.2.2.2.2) (fun _ _ => trivial)
  · intro ψ
    exact (Nat.add_sub_cancel_left ..).symm
  · exact (recursiveRuleParameters m D recorded member cv grade calls M φ plain).1


-- The post-recursor laws for the recursive generator read the constructor from the same fixed point at
-- Prop and at nonzero universes. K additionally needs a single fieldless
-- constructor, obtained from the nullary fold in publishedKShape.
theorem recursiveRuleExtra (extended : EnvExtS E F) (wf : ConLeche.EnvWF F)
    {M : Name → List Nat → V} (agree : AgreeOn E m.M M) (own : LfpOwn E D)
    (resolved : cv.type.constsResolve E = true) (levels : cv.type.allLevelParamsDefined cv.levelParams = true)
    {ds : List ConLeche.Expr} (result : cv.type.stripPis (majorSize D + 1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (majorSize D - D.nP)) (ConLeche.structPsAt 1 (D.nIdx 0))) (.bvar 0)))
    (split : ∀ ψ, (recursiveRecursorFamily m D recorded member ψ cv.type (grade ψ) (calls ψ)).Split)
    (φ : Name → Nat) {rl : RecRule} {j : Nat} (ordinal : j < D.nctors 0)
    (owner : rl.ctor = D.ctorName 0 j) (fields : rl.nfields = D.nF 0 j) (plain : rl.fire = .plain)
    (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) {isK : Bool}
    (kShape : isK = true → D.nctors 0 ≤ 1 ∧ ∀ i, i < D.nctors 0 → D.nF 0 i = 0)
    (iota : GenIota F M φ cv.name cv (majorSize D) (prefixSize D) rl) :
    RecRuleExtra F M φ cv.name cv (majorSize D) (prefixSize D) isK rl := by
  let G := families m D recorded member cv grade calls
  have split' : ∀ ψ, (G ψ).Split := split
  have atCtor := recursiveRuleConstructor m D recorded member cv grade calls extended ordinal owner fields
  have nodup := lfpOwn_lps_nodup recorded own member
  have atLevel := recursiveRuleLevels m D recorded member cv grade calls extended φ ordinal owner plain nodup formals
  have count := recRuleLevelsS_plain (env := F) plain
  have spine := recursiveRuleSpine m D recorded member cv grade calls agree resolved levels result φ
  have a := (m.lfp_ok D recorded).2.2.2.2.2
  have back := lfpCtorParsBackS_of a.1
  have equiv := genLv_of count atLevel
  have nz := genNZS_of wf split' (by decide : 0 < 1) spine atCtor
    (fun ψ => (LfpOk.transport m.wf agree (fun n ci hf _ => extended.find n ci hf) (m.lfp_ok D recorded)).2.2.1)
    equiv.2
  apply genRecRuleExtra split' (by decide : 0 < 1) spine iota _ atCtor nz
  · exact genExtraT_of m agree extended split' (by decide) spine nz atCtor count atLevel
      (fun _ => recorded) (fun _ => own.ctorConcl) (fun _ => back) (fun _ => a.2)
  · exact genExtraPS_of m agree extended split' (by decide) spine atCtor
      (fun _ => recorded) (fun _ => own.ctorConcl) equiv.1 (fun _ => nodup)
  · exact genExtraU_of m agree extended split' (by decide) spine atCtor count atLevel
      (fun _ => recorded) (fun _ => own.ctorConcl) (fun _ => back) (fun _ => a.2)
      (recursiveRuleComparedParameters m D recorded member cv grade calls M φ plain)
  · intro hk
    have shape := kShape hk
    refine ⟨fields.trans (shape.2 j ordinal),?_⟩
    exact genKWit_of m agree extended split' (by decide) spine atCtor count atLevel
      (fun _ => recorded) (fun _ => own.ctorConcl) (fun _ => back) (fun _ => a.2)
      (fun _ => (Nat.add_sub_cancel_left ..).symm) (fun _ => shape)
      (recursiveRuleParameters m D recorded member cv grade calls M φ plain).2

end VLean.TermAdmission
