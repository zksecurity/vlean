import Proof.Families.MutualRecursorValue
import Proof.Families.RecursiveRuleInputs
import ConLeche.Model.Inductives.GenFitWire
import ConLeche.Model.Inductives.BlockTables

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name ConstantVal RecRule Level)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env}
variable (m : EnvModel V E) (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks)
variable (types : Nat → ConLeche.Expr) (grade : (Name → Nat) → Nat)
variable (calls : (Name → Nat) → List V → Nat → Nat → List V → List (GenIh V))
variable (cv : ConstantVal) (c : Nat)

private noncomputable abbrev mutualFamilies (ψ : Name → Nat) :=
  mutualRecursorFamily m D recorded ψ types (grade ψ) (calls ψ)

private abbrev mutualMajorSize (D : LfpDatum V) (c : Nat) := mutualRecursorPrefix D + D.nIdx c

-- A stored rule takes the constructor parameters from the leading arguments
-- of the recursor. Reading the same prefix at K gives the same parameters.
theorem mutualRuleParameters (M : Name → List Nat → V) (φ : Name → Nat)
    {rl : RecRule} (plain : rl.fire = .plain) :
    GenParsRead m M (mutualFamilies m D recorded types grade calls) φ cv (mutualRecursorPrefix D) rl c ∧
    GenParsAgree m M (mutualFamilies m D recorded types grade calls) φ cv (mutualMajorSize D c) (mutualRecursorPrefix D) rl c := by
  constructor
  · intro us len np xs ps nparams nxs _ read
    change np = D.nP at nparams
    subst np
    change xs.take D.nP = ps
    obtain ⟨size,entries⟩ := read
    have le : D.nP ≤ xs.length := by rw [nxs]; unfold mutualRecursorPrefix; omega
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
      change ((xs.take (mutualRecursorPrefix D)).take D.nP).getD i empty = xs.getD i empty
      have within : i < mutualRecursorPrefix D := by unfold mutualRecursorPrefix; omega
      simp [List.getD_eq_getElem?_getD,hi,within]
    · intro levels pins nested
      rw [plain] at nested
      contradiction


-- A use of the recursor at actual universe arguments reads its declared
-- telescope in the constructor model at the positional level assignment.
theorem mutualRuleSpine (member : c < D.k) (typeAt : types c = cv.type) {M : Name → List Nat → V} (agree : AgreeOn E m.M M)
    (resolved : cv.type.constsResolve E = true)
    (levels : cv.type.allLevelParamsDefined cv.levelParams = true)
    {ds : List ConLeche.Expr}
    (result : cv.type.stripPis (mutualMajorSize D c + 1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (mutualMajorSize D c - (D.nP + c))) (ConLeche.structPsAt 1 (D.nIdx c))) (.bvar 0)))
    (φ : Name → Nat) :
    GenSpine M (mutualFamilies m D recorded types grade calls) φ cv (mutualMajorSize D c) (mutualRecursorPrefix D) c := by
  refine ⟨rfl,?_⟩
  intro us len
  refine ⟨rfl,fun as => ?_,fun as fit => ?_⟩
  · change _ ↔ FitsS (evalTele m.M _ ConLeche.σ₀ _ ConLeche.ρ₀ (types c)) as
    rw [typeAt,teleS_instLevels_assign len levels]
    unfold teleS
    rw [← evalTele_congr_M agree _ ConLeche.ρ₀ resolved]
  · have typed : (types c).stripPis (mutualRecursorPrefix D + D.nIdx c + 1) = some (ds,
        .app (ConLeche.Expr.mkAppN (.bvar (mutualRecursorPrefix D + D.nIdx c - (D.nP + c)))
          (ConLeche.structPsAt 1 (D.nIdx c))) (.bvar 0)) := by rw [typeAt]; exact result
    have fit' : FitsS (teleS m.M (Level.assign cv.levelParams (lv φ us)) (mutualRecursorPrefix D + D.nIdx c + 1)
        (types c)) as := fit
    change _ = (mutualRecursorFamily m D recorded _ types _ _).B c as
    rw [mutualRecursorBody m D recorded _ types _ (calls _) c member typed as fit',typeAt]
    unfold bodyS
    rw [ConLeche.Sem.piBody_instLevels,eval_instLevels_assign len (piBody_allLevelParamsDefined _ levels)]
    exact (eval_congr_M agree _ (constsResolve_piBody _ resolved)).symm

-- At the collapsed Prop value the iota law compares a parameter only when
-- both argument lists carry a value different from the point at its index.
theorem mutualRuleComparedParameters (M : Name → List Nat → V) (φ : Name → Nat)
    {rl : RecRule} (plain : rl.fire = .plain) :
    GenParsCond m M (mutualFamilies m D recorded types grade calls) φ cv (mutualMajorSize D c) (mutualRecursorPrefix D) rl c := by
  intro us _ np usj xs ys hn hx same _ hit i hi left right
  change np = D.nP at hn
  subst np
  have within : i < mutualRecursorPrefix D := by unfold mutualRecursorPrefix; omega
  have withinMajor : i < mutualMajorSize D c := Nat.lt_of_lt_of_le within (Nat.le_add_right ..)
  have xvalid : i < xs.length := hx ▸ withinMajor
  have yvalid : i < ys.length := by
    apply Classical.byContradiction
    intro h
    apply left
    simp [List.getD_eq_getElem?_getD,hi,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]
  change ((xs.take (mutualRecursorPrefix D)).take D.nP).getD i pt ≠ pt at right
  change (ys.take D.nP).getD i pt = ((xs.take (mutualRecursorPrefix D)).take D.nP).getD i pt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left hi,ite_eq_left within,
    List.getElem?_eq_getElem xvalid,List.getElem?_eq_getElem yvalid,Option.getD_some] at left right ⊢
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem xvalid,
    List.getElem?_eq_getElem yvalid,Option.getD_some] using same plain hit i hi withinMajor
      (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem yvalid] using left)
      (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem xvalid] using right)

-- The constructor information comes from the fixed point already recorded
-- before the recursor was added. Extending the environment preserves that
-- record, including the field count used by the rule.
theorem mutualRuleConstructor (member : c < D.k) (extended : EnvExtS E F) {rl : RecRule} {j : Nat}
    (ordinal : j < D.nctors c) (owner : rl.ctor = D.ctorName c j)
    (fields : rl.nfields = D.nF c j) :
    GenCtorId F (mutualFamilies m D recorded types grade calls) rl c := by
  have ok := LfpOk.transport m.wf (M' := m.M) (fun _ _ => rfl)
    (fun n ci hf _ => extended.find n ci hf) (m.lfp_ok D recorded)
  obtain ⟨v,iT,found,_⟩ := ok.2.2.2.1.2 c member j ordinal
  intro ψ
  refine ⟨j,ordinal,owner,?_,ok.2.2.2.2.1,member⟩
  intro v' np nf parent lookup
  rw [owner,found] at lookup
  cases lookup
  exact fields

theorem mutualRuleLevels (member : c < D.k) (extended : EnvExtS E F) (φ : Name → Nat) {rl : RecRule} {j : Nat}
    (ordinal : j < D.nctors c) (owner : rl.ctor = D.ctorName c j) (plain : rl.fire = .plain)
    (nodup : D.lps.Nodup) (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) :
    GenLvAt F (mutualFamilies m D recorded types grade calls) φ cv (mutualRecursorPrefix D) rl c := by
  obtain ⟨v,iT,found,_,levels,_⟩ := (m.lfp_ok D recorded).2.2.2.1.2 c member j ordinal
  intro us len v' np nf parent lookup
  rw [owner,extended.find _ _ found] at lookup
  cases lookup
  refine ⟨levels,?_,?_⟩
  · exact levels ▸ nodup
  · change lv φ (cmpLevels rl D.nP cv v (mutualRecursorPrefix D) us) =
      D.lps.map (Level.assign cv.levelParams (lv φ us))
    simp only [cmpLevels,ConLeche.recFireComparands,plain,lv,levels,List.map_map]
    apply List.map_congr_left
    intro p hp
    rw [Function.comp_apply, Level.eval_subst]
    exact (assign_map_eval φ cv.levelParams us len p (formals p hp)).symm


-- Fitting the fired constructor implies membership in the recursor's
-- major domain, at the same parameters and the constructor’s result indices.
theorem mutualRuleFit (member : c < D.k) (extended : EnvExtS E F) {M : Name → List Nat → V} (agree : AgreeOn E m.M M)
    (own : LfpOwn E D) (φ : Name → Nat) {rl : RecRule} {j : Nat} (ordinal : j < D.nctors c)
    (owner : rl.ctor = D.ctorName c j) (fields : rl.nfields = D.nF c j) (plain : rl.fire = .plain)
    (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) :
    GenFit2DecL F M (mutualFamilies m D recorded types grade calls) φ cv (mutualMajorSize D c) (mutualRecursorPrefix D) rl c := by
  apply genFit2_of m agree extended member
    (mutualRuleConstructor (m := m) (D := D) (recorded := recorded) (types := types) (grade := grade) (calls := calls) (c := c) (member := member) extended ordinal owner fields)
    (recRuleLevelsS_plain plain)
    (mutualRuleLevels (cv := cv) (m := m) (D := D) (recorded := recorded) (types := types) (grade := grade) (calls := calls) (c := c) (member := member) extended φ ordinal owner plain (lfpOwn_lps_nodup recorded own member) formals)
    (fun _ => recorded) (fun _ => own.ctorConcl)
    (fun _ => lfpCtorParsBackS_of (m.lfp_ok D recorded).2.2.2.2.2.1)
    (fun _ => (m.lfp_ok D recorded).2.2.2.2.2.2) (fun _ _ => trivial)
  · intro ψ
    exact (Nat.add_sub_cancel_left ..).symm
  · exact (mutualRuleParameters (cv := cv) (m := m) (D := D) (recorded := recorded) (types := types) (grade := grade) (calls := calls) (c := c) M φ plain).1


