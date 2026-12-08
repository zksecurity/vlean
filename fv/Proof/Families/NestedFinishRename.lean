import Proof.Families.NestedPublicClassesRename
import Proof.Families.NestedLiteralFinish
import Spec.Rules.Families.NestedPublicCertificate

/-!
# The final public guards, transported to the actual naming and environment

The rules' iota readings (`RuleParts`) and the projection tables (`ProjectionCert`) of the raw
public certificate are finite lookup and syntax checks over the source view. Along a globally
injective constant map they become the proof-side `RulePartsLiteral` and `ProjectionLiteral` of
the actual environment. The annotation-consuming alternative of `iotaPartsRel` is not needed: in the
source view no annotation constant is stored (`hann`), so the source reading is already the one up to
equivalent levels, which transports under injectivity.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedFinishRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRowsRename
  VLean.FamilySoundness.NestedPublicRows VLean.FamilySoundness.NestedLiteralFinish

/-! ## Expressions -/

theorem hasFvar_rename (c : Name → Name) (e : ConLeche.Expr) :
    (renameExpr c id e).hasFvar = e.hasFvar := by
  induction e <;> simp_all [renameExpr, Expr.hasFvar]

theorem allLevelParamsDefined_rename (c : Name → Name) (ps : List Name) (e : ConLeche.Expr) :
    (renameExpr c id e).allLevelParamsDefined ps = e.allLevelParamsDefined ps := by
  induction e <;> simp_all [renameExpr, Expr.allLevelParamsDefined, renameLevel_id, renameLevels_id]

theorem lvlEq_refl (a : ConLeche.Expr) : Expr.lvlEq a a = true := by
  unfold Expr.lvlEq
  simp

theorem lvlEq_rename (c : Name → Name) :
    ∀ a b : ConLeche.Expr, Expr.lvlEq a b = true →
      Expr.lvlEq (renameExpr c id a) (renameExpr c id b) = true := by
  intro a
  induction a with
  | bvar i =>
    intro b h
    cases b <;> simp_all [Expr.lvlEq, renameExpr]
  | fvar i t ih =>
    intro b h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b <;> simp at h
  | sort u =>
    intro b h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b <;> simp_all [Expr.lvlEq, renameExpr, renameLevel_id]
  | const n us =>
    intro b h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b with
      | const m vs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h2⟩ := h
        simp [Expr.lvlEq, renameExpr, renameLevels_id, h2]
      | _ => simp at h
  | app f a ihf iha =>
    intro b h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b with
      | app g x =>
        simp only [Bool.and_eq_true] at h
        simp only [renameExpr, Expr.lvlEq, Bool.and_eq_true, Bool.or_eq_true]
        exact Or.inr ⟨ihf g h.1, iha x h.2⟩
      | _ => simp at h
  | lam t b ih1 ih2 =>
    intro b' h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b' with
      | lam t' x =>
        simp only [Bool.and_eq_true] at h
        simp only [renameExpr, Expr.lvlEq, Bool.and_eq_true, Bool.or_eq_true]
        exact Or.inr ⟨ih1 t' h.1, ih2 x h.2⟩
      | _ => simp at h
  | forallE t b ih1 ih2 =>
    intro b' h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b' with
      | forallE t' x =>
        simp only [Bool.and_eq_true] at h
        simp only [renameExpr, Expr.lvlEq, Bool.and_eq_true, Bool.or_eq_true]
        exact Or.inr ⟨ih1 t' h.1, ih2 x h.2⟩
      | _ => simp at h
  | letE t v b ih1 ih2 ih3 =>
    intro b' h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b' with
      | letE t' v' x =>
        simp only [Bool.and_eq_true] at h
        simp only [renameExpr, Expr.lvlEq, Bool.and_eq_true, Bool.or_eq_true]
        exact Or.inr ⟨⟨ih1 t' h.1.1, ih2 v' h.1.2⟩, ih3 x h.2⟩
      | _ => simp at h
  | lit l =>
    intro b h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b <;> simp at h
  | proj s i e ih =>
    intro b h
    unfold Expr.lvlEq at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact lvlEq_refl _
    · cases b with
      | proj s' i' e' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
        simp only [renameExpr, Expr.lvlEq, Bool.and_eq_true, Bool.or_eq_true, beq_self_eq_true,
          true_and]
        exact Or.inr (ih e' h2)
      | _ => simp at h
/-! ## The rules' parts -/

def renameIotaParts (c : Name → Name) (pt : IotaParts) : IotaParts :=
  ⟨pt.fieldDoms.map (renameExpr c id), pt.idx.map (renameExpr c id),
    pt.us.map (renameLevel id), pt.params.map (renameExpr c id)⟩

section Parts
variable (c : Name → Name)

theorem ctorLevels_rename (rl : RecRule) (lps : List Name) :
    (renameRecRule c id rl).ctorLevels (lps.map id) = (rl.ctorLevels lps).map (renameLevel id) := by
  unfold RecRule.ctorLevels renameRecRule renameRecRuleFire
  cases rl.fire <;> simp [renameLevel, List.map_map, Function.comp_def]

theorem iotaParams_rename (rl : RecRule) (rP cnP : Nat) :
    (renameRecRule c id rl).iotaParams rP cnP = (rl.iotaParams rP cnP).map (renameExpr c id) := by
  unfold RecRule.iotaParams renameRecRule renameRecRuleFire
  cases rl.fire <;> simp [List.map_map, Function.comp_def, renameExpr]

theorem iotaPartsAt_rename (cvj : ConstantVal) (cnP mI rP : Nat) (rl : RecRule) :
    iotaPartsAt (renameConstantVal c id cvj) cnP mI rP (renameRecRule c id rl) =
      (iotaPartsAt cvj cnP mI rP rl).map (renameIotaParts c) := by
  unfold iotaPartsAt
  simp only [bind, Option.bind]
  have hl : (renameConstantVal c id cvj).levelParams = cvj.levelParams.map id := rfl
  rw [hl, ctorLevels_rename, iotaParams_rename]
  have ht : (renameConstantVal c id cvj).type = renameExpr c id cvj.type := rfl
  rw [ht]
  simp only [List.map_id, renameLevels_id]
  rw [← renameExpr_instantiateLevelParams, renameExpr_stripPis]
  cases h1 : Expr.stripPis cnP (Expr.instantiateLevelParams cvj.levelParams
      (rl.ctorLevels cvj.levelParams) cvj.type) with
  | none => simp
  | some q =>
    obtain ⟨pre, body⟩ := q
    simp only [Option.map_some]
    rw [← List.map_reverse]
    have e2 := renameExpr_instantiateLift c id body (rl.iotaParams rP cnP).reverse 0
    simp only [List.map_reverse] at e2 ⊢
    rw [← e2, renameExpr_stripPis]
    cases h2 : Expr.stripPis rl.nfields (body.instantiateLift (rl.iotaParams rP cnP).reverse) with
    | none => simp [renameRecRule, h2]
    | some q2 =>
      obtain ⟨fd, concl⟩ := q2
      simp only [Option.map_some, renameRecRule, h2, List.length_map]
      rw [renameExpr_getAppArgs, ← List.map_drop, List.length_map]
      by_cases hg : ((rl.iotaParams rP cnP).length = cnP ∧ rP ≤ mI ∧
          (List.drop cnP concl.getAppArgs).length = mI - rP)
      · simp only [guard, hg, and_self, ite_true, Option.map_some, renameIotaParts, List.map_drop,
          renameLevels_id, pure, bind, Option.bind]
      · have hg2 : ¬ ((rl.iotaParams rP cnP).length = cnP ∧ rP ≤ mI ∧
            concl.getAppArgs.length - cnP = mI - rP) := by simpa using hg
        simp only [guard, hg, hg2, ite_false, failure, Option.map_none, bind, Option.bind,
          List.length_map, List.length_drop]

theorem getD_map_rename' (l : List ConLeche.Expr) (i : Nat) :
    (l.map (renameExpr c id)).getD i default = renameExpr c id (l.getD i default) :=
  getD_map_default _ (rename_default c) l i

theorem motiveLevel_rename (pre : List ConLeche.Expr) (nIdx : Nat) (body : ConLeche.Expr) :
    motiveLevel? (pre.map (renameExpr c id)) nIdx (renameExpr c id body) =
      motiveLevel? pre nIdx body := by
  unfold motiveLevel?
  rw [renameExpr_getAppFn]
  cases hf : body.getAppFn with
  | bvar k =>
    simp only [renameExpr, List.length_map]
    by_cases hk : nIdx + 1 ≤ k ∧ k < nIdx + 1 + pre.length
    · simp only [hk, and_self, ite_true]
      rw [getD_map_rename', renameExpr_piResult]
      cases (pre.getD (pre.length - 1 - (k - (nIdx + 1))) default).piResult <;>
        simp [renameExpr, renameLevel_id]
    · simp [hk]
  | _ => simp [renameExpr]

theorem minorsOf_rename (pre : List ConLeche.Expr) (mot : Nat) :
    minorsOf (pre.map (renameExpr c id)) mot = minorsOf pre mot := by
  unfold minorsOf
  simp only [List.length_map]
  apply List.filter_congr
  intro q _
  rw [getD_map_rename', renameExpr_piTele, renameExpr_getAppFn]
  cases (pre.getD q default).piTele.2.getAppFn <;> simp [renameExpr]

theorem iotaFrame_rename (cv : ConstantVal) (mI rP : Nat) :
    iotaFrame (renameConstantVal c id cv) mI rP =
      (iotaFrame cv mI rP).map fun r =>
        (r.1.map (renameExpr c id), r.2.1.map (renameExpr c id), renameExpr c id r.2.2.1, r.2.2.2) := by
  unfold iotaFrame
  simp only [bind, Option.bind]
  have ht : (renameConstantVal c id cv).type = renameExpr c id cv.type := rfl
  rw [ht, renameExpr_stripPis]
  cases h1 : cv.type.stripPis rP with
  | none => simp
  | some q =>
    obtain ⟨pre, rest⟩ := q
    simp only [Option.map_some]
    rw [renameExpr_stripPis]
    cases h2 : rest.stripPis (mI - rP + 1) with
    | none => simp
    | some q2 =>
      obtain ⟨doms, body⟩ := q2
      simp only [Option.map_some]
      rw [motiveLevel_rename]
      cases motiveLevel? pre (mI - rP) body <;> simp

theorem iotaPartsOf_rename (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) :
    iotaPartsOf (renameConstantVal c id cv) mI rP i (renameRecRule c id rl) =
      (iotaPartsOf cv mI rP i rl).map (renameIotaParts c) := by
  unfold iotaPartsOf
  simp only [bind, Option.bind]
  rw [iotaFrame_rename]
  cases hfr : iotaFrame cv mI rP with
  | none => simp
  | some r =>
    obtain ⟨pre, doms, body, u⟩ := r
    simp only [Option.map_some]
    rw [renameExpr_getAppFn]
    cases hb : body.getAppFn with
    | bvar k =>
      simp only [renameExpr]
      rw [minorsOf_rename]
      cases hq : (minorsOf pre (rP + (mI - rP) - k))[i]? with
      | none => simp
      | some q =>
        simp only
        have hnf : (renameRecRule c id rl).nfields = rl.nfields := rfl
        rw [getD_map_rename', renameExpr_stripPis, hnf]
        cases hs : (pre.getD q default).stripPis rl.nfields with
        | none => simp only [hs, Option.map_none, bind, Option.bind]
        | some q2 =>
          obtain ⟨fd, inner⟩ := q2
          simp only [Option.map_some, hs]
          rw [getD_map_rename', renameExpr_getAppFn]
          cases hc : (doms.getD (mI - rP) default).getAppFn with
          | const n us =>
            simp only [renameExpr, Option.map_some]
            rw [renameExpr_getAppArgs, renameExpr_piTele, renameExpr_getAppArgs]
            simp only [renameIotaParts, Option.map_some, Option.some.injEq, IotaParts.mk.injEq,
              renameRecRule]
            simp only [pure, Option.map_some, renameIotaParts, Option.some.injEq, IotaParts.mk.injEq,
              List.length_map]
            refine ⟨?_, ?_, ?_, ?_⟩
            · apply List.ext_getElem?
              intro j
              simp only [List.getElem?_mapIdx, List.getElem?_map]
              cases fd[j]? with
              | none => rfl
              | some d => simp [renameExpr_liftLooseBVars]
            · simp only [← List.map_take, List.map_map, Function.comp_def]
              apply List.map_congr_left
              intro a _
              rw [renameExpr_liftLooseBVars, renameExpr_dropVars]
            · simp [renameLevels_id]
            · simp only [← List.map_take, List.map_map, Function.comp_def]
              apply List.map_congr_left
              intro a _
              rw [renameExpr_dropVars]
          | _ => simp [renameExpr]
    | _ => simp [renameExpr]

theorem annIdent_none (find : Name → Option ConstantInfo) (n : Name) (k : Nat)
    (h : find n = none) : annIdent find n k = false := by
  simp [annIdent, h]

theorem annEq_of_none (find : Name → Option ConstantInfo)
    (h1 : find optParamName = none) (h2 : find autoParamName = none)
    (h3 : find outParamName = none) (h4 : find semiOutParamName = none)
    (s c : ConLeche.Expr) : annEq find s c = s.lvlEq c := by
  have key : ∀ n k, (n == optParamName || n == autoParamName) = true → annIdent find n k = false := by
    intro n k h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact annIdent_none find _ k h1
    · exact annIdent_none find _ k h2
  have key1 : ∀ n k, (n == outParamName || n == semiOutParamName) = true → annIdent find n k = false := by
    intro n k h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact annIdent_none find _ k h3
    · exact annIdent_none find _ k h4
  unfold annEq
  split
  · rename_i n a _ x
    by_cases hn : (n == optParamName || n == autoParamName) = true
    · simp [key n 2 hn]
    · simp [hn]
  · rename_i n a x
    by_cases hn : (n == outParamName || n == semiOutParamName) = true
    · simp [key1 n 1 hn]
    · simp [hn]
  · rfl

theorem listRel_map {α β γ δ : Type} (r : α → β → Bool) (r' : γ → δ → Bool) (f : α → γ) (g : β → δ)
    (hr : ∀ a b, r a b = true → r' (f a) (g b) = true) :
    ∀ (as : List α) (bs : List β), listRel r as bs = true → listRel r' (as.map f) (bs.map g) = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listRel, Bool.and_eq_true, List.map_cons] at h ⊢
    exact ⟨hr a b h.1, listRel_map r r' f g hr as bs h.2⟩
  | [], _ :: _, h => by simp [listRel] at h
  | _ :: _, [], h => by simp [listRel] at h

theorem iotaPartsRel_rename (find find' : Name → Option ConstantInfo)
    (h1 : find optParamName = none) (h2 : find autoParamName = none)
    (h3 : find outParamName = none) (h4 : find semiOutParamName = none)
    (cvj cv : ConstantVal) (np : Nat) (rl : RecRule) (minor ctor : IotaParts)
    (h : iotaPartsRel find cvj np cv rl minor ctor = true) :
    iotaPartsRel find' (renameConstantVal c id cvj) np (renameConstantVal c id cv)
      (renameRecRule c id rl) (renameIotaParts c minor) (renameIotaParts c ctor) = true := by
  unfold iotaPartsRel at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hidx, hus⟩, hpar⟩, hdoms⟩ := h
  have hann : annEq find = Expr.lvlEq := funext fun s => funext fun c => annEq_of_none find h1 h2 h3 h4 s c
  have hl : listRel Expr.lvlEq minor.fieldDoms ctor.fieldDoms = true := by
    rcases hdoms with hd | ⟨-, hd⟩
    · exact hd
    · rw [hann] at hd; exact hd
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, renameIotaParts]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Or.inl ?_⟩
  · rw [hidx]
  · rw [hus]
  · rw [hpar]
  · exact listRel_map _ _ _ _ (fun a b hab => lvlEq_rename c a b hab) _ _ hl

/-- **A raw public iota reading is an actual one.** The source constructors' records correspond
to the target's (`hctor`, from the family lookups of the old containers and the new constructors),
and the source view stores none of Lean's annotation constants. -/
theorem ruleParts_rename (find find' : Name → Option ConstantInfo)
    (hctor : ∀ n cv np nf parent, find n = some (.ctorInfo cv np nf parent) →
      find' (c n) = some (.ctorInfo (renameConstantVal c id cv) np nf (c parent)))
    (h1 : find optParamName = none) (h2 : find autoParamName = none)
    (h3 : find outParamName = none) (h4 : find semiOutParamName = none)
    {cv : ConstantVal} {major pre i : Nat} {rl : RecRule}
    (h : VLean.Core.Families.Nested.PublicCheck.RuleParts find cv major pre i rl) :
    RulePartsLiteral find' (renameConstantVal c id cv) major pre i (renameRecRule c id rl) := by
  obtain ⟨cvj, np, nf, parent, minor, ctor, hm, hf, hc, hrel⟩ := h.parts
  refine ⟨renameConstantVal c id cvj, np, nf, c parent, renameIotaParts c minor,
    renameIotaParts c ctor, ?_, ?_, ?_, ?_⟩
  · rw [iotaPartsOf_rename, hm]; rfl
  · exact hctor _ _ _ _ _ hf
  · rw [iotaPartsAt_rename, hc]; rfl
  · exact iotaPartsRel_rename c find find' h1 h2 h3 h4 cvj cv np rl minor ctor hrel

theorem recFire_rename (p : BlockShape) (rc : RecShape) :
    recFire (renameBlockShape c p) (renameRecShape c rc) = renameRecRuleFire c id (recFire p rc) := by
  unfold recFire
  by_cases h : rc.tgt < p.k
  · have h' : (renameRecShape c rc).tgt < (renameBlockShape c p).k := by
      rw [renameBlockShape_k]; exact h
    simp only [h, h', ite_true, renameRecRuleFire]
  · have h' : ¬ (renameRecShape c rc).tgt < (renameBlockShape c p).k := by
      rw [renameBlockShape_k]; exact h
    simp only [h, h', ite_false]
    have ht : (renameRecShape c rc).cvR.type = renameExpr c id rc.cvR.type := rfl
    have hmI : (renameRecShape c rc).mI = rc.mI := rfl
    have hrP : (renameRecShape c rc).rP = rc.rP := rfl
    rw [ht, hmI, hrP, renameExpr_stripPis]
    cases hs : rc.cvR.type.stripPis rc.mI with
    | none => simp [renameRecRuleFire]
    | some q =>
      obtain ⟨pre, body⟩ := q
      simp only [Option.map_some]
      cases body with
      | forallE dom b =>
        simp only [renameExpr]
        rw [renameExpr_getAppFn]
        cases hf : dom.getAppFn with
        | const n us =>
          simp only [renameExpr, renameRecRuleFire, renameExpr_getAppArgs,
            List.length_map, ← List.map_take, List.map_map, renameLevels_id]
          congr 2
          funext a
          simp only [Function.comp_apply]
          rw [renameExpr_dropVars]
        | _ => simp [renameExpr, renameRecRuleFire]
      | _ => simp [renameExpr, renameRecRuleFire]

theorem blockRuleParts_rename (p : BlockShape) (find find' : Name → Option ConstantInfo)
    (hctor : ∀ n cv np nf parent, find n = some (.ctorInfo cv np nf parent) →
      find' (c n) = some (.ctorInfo (renameConstantVal c id cv) np nf (c parent)))
    (h1 : find optParamName = none) (h2 : find autoParamName = none)
    (h3 : find outParamName = none) (h4 : find semiOutParamName = none)
    (h : ∀ rc ∈ p.recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      VLean.Core.Families.Nested.PublicCheck.RuleParts find rc.cvR rc.mI rc.rP i
        { rl with fire := recFire p rc }) :
    ∀ rc ∈ (renameBlockShape c p).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      RulePartsLiteral find' rc.cvR rc.mI rc.rP i { rl with fire := recFire (renameBlockShape c p) rc } := by
  intro rc hrc i rl hrl
  have hmem : rc ∈ p.recs.map (renameRecShape c) := hrc
  obtain ⟨rc0, hrc0, rfl⟩ := List.mem_map.mp hmem
  have hr : (renameRecShape c rc0).rules[i]? = some rl := hrl
  simp only [renameRecShape, List.getElem?_map] at hr
  cases hr0 : rc0.rules[i]? with
  | none => rw [hr0] at hr; simp at hr
  | some rl0 =>
    rw [hr0] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    have := ruleParts_rename c find find' hctor h1 h2 h3 h4 (h rc0 hrc0 i rl0 hr0)
    have e : ({ renameRecRule c id rl0 with fire := recFire (renameBlockShape c p) (renameRecShape c rc0) } : RecRule) =
        renameRecRule c id { rl0 with fire := recFire p rc0 } := by
      rw [recFire_rename]; rfl
    rw [e]
    exact this

end Parts

/-! ## Projection tables -/

section Tables
variable (c : Name → Name) {env env' : Env}

theorem constsResolve_rename (hfind : ∀ n, (env.find? n).isSome = true → (env'.find? (c n)).isSome = true)
    (hnat : env.find? natName = none) :
    ∀ e : ConLeche.Expr, e.constsResolve env = true → (renameExpr c id e).constsResolve env' = true := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | sort u => intro _; rfl
  | lit l =>
    intro h
    cases l <;> simp [Expr.constsResolve, hnat] at h
  | const n us => intro h; simpa [renameExpr, Expr.constsResolve] using hfind n h
  | fvar i ty ih => intro h; simpa [renameExpr, Expr.constsResolve] using ih h
  | app f a ihf iha =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [renameExpr, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [renameExpr, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b iht ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [renameExpr, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [renameExpr, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [renameExpr, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨hfind s h.1, ih h.2⟩

def renameTable (t : ProjTable) : ProjTable :=
  ⟨c t.structName, t.levelParams, t.numParams, c t.ctor, t.numFields, t.bodies.map (renameExpr c id)⟩

/-- **A raw projection table is an actual one** at the renamed table. The target table freshness is
an actual fact (`hfresh`); the source's `fresh` field is vacuous over the source's empty tables. -/
theorem projection_rename (hfind : ∀ n, (env.find? n).isSome = true → (env'.find? (c n)).isSome = true)
    (hnat : env.find? natName = none) {t : ProjTable}
    (hfresh : env'.findTable? (c t.structName) = none)
    (h : VLean.Core.Families.Nested.PublicCheck.ProjectionCert env t) :
    ProjectionLiteral env' (renameTable c t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [renameTable] using h.bodies
  · have := h.scopes
    simp only [renameTable, Array.all_eq_true_iff_forall_mem, Array.mem_map] at this ⊢
    rintro x ⟨a, ha, rfl⟩
    have h0 := this a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0 ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h0
    refine ⟨⟨⟨?_, ?_⟩, constsResolve_rename c hfind hnat a h3⟩, ?_⟩
    · rw [hasFvar_rename]; exact h1
    · rw [allLevelParamsDefined_rename]; exact h2
    · rw [Expr.looseBVarsBounded_iff] at h4 ⊢
      rw [bvarBound_rename]; exact h4
  · exact hfind _ h.former
  · simp [renameTable, hfresh]

theorem structProjBodiesGo_rename (T : Name) :
    ∀ (vs : List ConLeche.Expr) (k i : Nat) (e : ConLeche.Expr),
      structProjBodiesGo (c T) (vs.map (renameExpr c id)) k i (renameExpr c id e) =
        (structProjBodiesGo T vs k i e).map (List.map (renameExpr c id))
  | vs, 0, i, e => rfl
  | vs, k + 1, i, .forallE fdom body => by
    simp only [renameExpr, structProjBodiesGo]
    have ih := structProjBodiesGo_rename T (structProjArgP T i :: vs) k (i + 1) body
    have harg : renameExpr c id (structProjArgP T i) = structProjArgP (c T) i := rfl
    simp only [List.map_cons, harg] at ih
    rw [ih, Option.map_map, Option.map_map]
    congr 1
    funext l
    simp only [Function.comp_apply, List.map_cons]
    rw [renameExpr_instantiateLift]
  | vs, k + 1, i, .bvar _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .fvar _ _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .sort _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .const _ _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .app _ _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .lam _ _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .letE _ _ _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .lit _ => by simp [renameExpr, structProjBodiesGo]
  | vs, k + 1, i, .proj _ _ _ => by simp [renameExpr, structProjBodiesGo]

theorem structProjBodies_rename (T : Name) (nP nF : Nat) (cty : ConLeche.Expr) :
    structProjBodies (c T) nP nF (renameExpr c id cty) =
      (structProjBodies T nP nF cty).map (Array.map (renameExpr c id)) := by
  unfold structProjBodies
  rw [renameExpr_stripPis]
  cases cty.stripPis nP with
  | none => rfl
  | some q =>
    obtain ⟨pre, r⟩ := q
    have hps : ((structProjPs nP).reverse).map (renameExpr c id) = (structProjPs nP).reverse := by
      simp [structProjPs, List.map_map, Function.comp_def, renameExpr]
    have h := structProjBodiesGo_rename c T (structProjPs nP).reverse nF 0 r
    rw [hps] at h
    simp only [Option.map_some, h]
    cases structProjBodiesGo T (structProjPs nP).reverse nF 0 r <;> simp

theorem structCtor_rename (ms : MemberShape) :
    (renameMemberShape c ms).structCtor? =
      ms.structCtor?.map fun x => (renameConstantVal c id x.1, x.2) := by
  unfold MemberShape.structCtor?
  cases hc : ms.ctors with
  | nil => simp [renameMemberShape, hc]
  | cons x xs =>
    cases xs with
    | nil => simp [renameMemberShape, hc]
    | cons y ys => simp [renameMemberShape, hc]

theorem blockTables_rename (p : BlockShape) :
    ∀ ms : List MemberShape,
      blockTables (renameBlockShape c p) (ms.map (renameMemberShape c)) =
        (blockTables p ms).map (List.map (renameTable c))
  | [] => rfl
  | ms :: rest => by
    simp only [List.map_cons, blockTables, structCtor_rename]
    cases hs : ms.structCtor? with
    | none => simp [blockTables_rename p rest]
    | some x =>
      simp only [Option.map_some]
      have hb := structProjBodies_rename c ms.declared.name p.nP x.2 x.1.type
      simp only [renameMemberShape, renameConstantVal, renameBlockShape_lps, renameBlockShape_nP] at hb ⊢
      rw [hb]
      cases structProjBodies ms.declared.name p.nP x.2 x.1.type with
      | none => rfl
      | some bs =>
        simp only [Option.bind_some, Option.map_some]
        have ih := blockTables_rename p rest
        cases hr : blockTables p rest <;> rw [hr] at ih <;> simp [renameTable, ih]

/-- **The block's raw projection tables are actual ones** at the renamed block, given each renamed
former is fresh in the actual environment. -/
theorem blockTables_projection_rename
    (hfind : ∀ n, (env.find? n).isSome = true → (env'.find? (c n)).isSome = true)
    (hnat : env.find? natName = none) (p : BlockShape) {Q : List ProjTable}
    (hQ : blockTables p p.members = some Q)
    (hfresh : ∀ t ∈ Q, env'.findTable? (c t.structName) = none)
    (h : ∀ t ∈ Q, VLean.Core.Families.Nested.PublicCheck.ProjectionCert env t) :
    ∃ Q', blockTables (renameBlockShape c p) (renameBlockShape c p).members = some Q' ∧
      ∀ t' ∈ Q', ProjectionLiteral env' t' := by
  refine ⟨Q.map (renameTable c), ?_, ?_⟩
  · have := blockTables_rename c p p.members
    rw [hQ] at this
    simpa [renameBlockShape] using this
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    exact projection_rename c hfind hnat (hfresh t ht) (h t ht)

end Tables

end VLean.FamilySoundness.NestedFinishRename
