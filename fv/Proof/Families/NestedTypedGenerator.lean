import Proof.Families.NestedActualGenerator
import Proof.Families.NestedInferredStages
import Proof.Families.NestedLiteralRules

/-!
# The generated recursor stage from a positive typing judgment

`NestedPublicGenerator` and `NestedActualGenerator` run the generated stage (`classConstOk`,
`classStreamRecs`, `classRecTyOk`, `classRuleOk`) from literal typing of the recursor constants and the
rules' bodies. The only fact the checker's run needs of a typing is `inferTypeCore … = .ok ty`, so the
leaves here are an arbitrary positive judgment `Ty` with `TypingRun Ty`, a proof-side fact about the
chosen derivation shape. The syntax guards, the generated-equals-published equalities and the datum
independence are reused unchanged. `TypedRulesCertified` is `RulesCertified` with `Ty` for the rule
body's inferred type.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTypedGenerator
open ConLeche VLean.FamilySoundness.NestedInferredStages
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedActualGenerator
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)

private theorem nodup_names {ns : List Name} (h : ns.Nodup) : Name.nodup ns = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.nodup_cons] at h
    simp [Name.nodup,h.1,ih h.2]

/-- `classConstOk` from the declaration guards and a literal typing. -/
theorem classConstOk_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {cv : ConstantVal} {u : ConLeche.Level}
    (guards : ConstantSyntax env cv) (typing : Ty env 0 cv.type (.sort u)) :
    classConstOk (pureOps .verified) (mkFEnv env) cv = .ok () := by
  have inference := typed _ _ _ _ typing
  simp [classConstOk,mkFEnv_find?,guards.fresh,guards.literal,nodup_names guards.universes,
    guards.bvars,guards.fvars,guards.params,constsResolveF_eq,pureOps,inference,guards.resolves,
    mkFEnv_env,ensureSortCore_eq,whnf_sort,bind,Except.bind,pure,Except.pure]

/-- **One recursor type, accepted at the certified generator**: the generated
constant is the stream's own record. -/
theorem classRecTyOk_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {g : ClassGen} {k : Nat} {rc : RecShape} {c : Nat}
    {u : ConLeche.Level}
    (shape : rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx)
    (ty : classGenRecTy g c = some rc.cvR.type)
    (guards : ConstantSyntax env rc.cvR) (typing : Ty env 0 rc.cvR.type (.sort u)) :
    classRecTyOk (pureOps .verified) (mkFEnv env) g k rc rc.cvR c = .ok rc.cvR := by
  obtain ⟨htgt, hrP, hmI⟩ := shape
  have hconst := classConstOk_of_typed typed guards typing
  have hdefeq : (pureOps .verified).isDefEq (mkFEnv env).env 0 rc.cvR.type rc.cvR.type = .ok true :=
    Model.isDefEqCore_self _
  rcases rc with ⟨⟨n, ls, T⟩, rP, mI, tgt, rules, isK⟩
  simp only at htgt hrP hmI ty hconst hdefeq ⊢
  simp only [classRecTyOk,htgt,hrP,hmI,ty,unwrapOr,classRecTyCheck,beq_self_eq_true,
    Bool.and_self,ite_true,pure_bind,hconst,hdefeq]
  rfl

/-- **Every recursor type, accepted at the certified generator.** -/
theorem classRecTysOk_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {g : ClassGen} {k : Nat} :
    ∀ (rcs : List RecShape) (cs : List Nat), rcs.length = cs.length →
    (∀ (r : Nat) rc c, rcs[r]? = some rc → cs[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧
      classGenRecTy g c = some rc.cvR.type ∧ ConstantSyntax env rc.cvR ∧
      ∃ u, Ty env 0 rc.cvR.type (.sort u)) →
    classRecTysOk (pureOps .verified) (mkFEnv env) g k rcs (rcs.map (·.cvR)) cs =
      .ok (rcs.map (·.cvR))
  | [], [], _, _ => by simp [classRecTysOk,pure,Except.pure]
  | rc :: rcs, c :: cs, hlen, h => by
    obtain ⟨hs, hty, hg, u, hu⟩ := h 0 rc c rfl rfl
    have hhead := classRecTyOk_of_typed typed hs hty hg hu
    have htail := classRecTysOk_of_typed typed (k := k) rcs cs (by simpa using hlen)
      (fun r rc' c' h1 h2 => h (r+1) rc' c' (by simpa using h1) (by simpa using h2))
    simp [classRecTysOk,hhead,htail,bind,Except.bind,pure,Except.pure]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- **One generated rule, accepted**, from its syntax guards and a literal typing
at the rule-less recursors' environment. -/
theorem classRuleOk_of_typed {Ty : Typing} (typed : TypingRun Ty) {feT feR : FEnv} {cvR : ConstantVal} {n : Nat} {gen ty : ConLeche.Expr}
    (guards : RuleSyntax feT feR cvR n gen) (typing : Ty feR.env 0 gen ty) :
    classRuleOk (pureOps .verified) feT feR cvR n gen = .ok gen := by
  obtain ⟨rbs, body, hstrip, hres⟩ := guards.binders
  have inference := typed _ _ _ _ typing
  simp [classRuleOk,classRuleCheck,guards.bvars,guards.fvars,guards.params,
    guards.resolves,pureOps,inference,hstrip,unwrapOr,
    bind,Except.bind,pure,Except.pure]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hres)]

/-- **A recursor's rules, accepted at the certified generator**: the installed
rules are the stream's right-hand sides. -/
theorem classRulesOk_of_typed {Ty : Typing} (typed : TypingRun Ty) {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name}
    {cvR : ConstantVal} {c : Nat} :
    ∀ (xs : List ClassCtor) (rules : List RecRule), xs.length = rules.length →
    (∀ (j : Nat) x rule, xs[j]? = some x → rules[j]? = some rule →
      classGenRule g recOf (cvR.levelParams.map .param) c x = some rule.rhs ∧
      RuleSyntax feT feR cvR (g.nP + g.slots.length + x.nF) rule.rhs ∧
      ∃ ty, Ty feR.env 0 rule.rhs ty) →
    classRulesOk (pureOps .verified) feT feR g recOf cvR c xs =
      .ok (rules.map (·.rhs))
  | [], [], _, _ => by simp [classRulesOk,pure,Except.pure]
  | x :: xs, rule :: rules, hlen, h => by
    obtain ⟨hgen, hsyn, ty, hty⟩ := h 0 x rule rfl rfl
    have hhead := classRuleOk_of_typed typed hsyn hty
    have htail := classRulesOk_of_typed typed (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      (cvR := cvR) (c := c) xs rules (by simpa using hlen)
      (fun j x' r' h1 h2 => h (j+1) x' r' (by simpa using h1) (by simpa using h2))
    simp [classRulesOk,hgen,unwrapOr,hhead,htail,bind,Except.bind,pure,Except.pure]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen


/-- **The stream's recursor constants, accepted** (`classStreamRecs`), from the
declaration guards and literal typing at the constructors' environment. -/
theorem classStreamRecs_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} :
    ∀ (rcs : List RecShape), (∀ rc ∈ rcs, ConstantSyntax env rc.cvR ∧
      ∃ u, Ty env 0 rc.cvR.type (.sort u)) →
    classStreamRecs (pureOps .verified) (mkFEnv env) rcs = .ok (rcs.map (·.cvR))
  | [], _ => by simp [classStreamRecs,pure,Except.pure]
  | rc :: rcs, h => by
    obtain ⟨hg, u, hu⟩ := h rc List.mem_cons_self
    have hhead := checkConstantValF_of_typed typed hg hu
    have htail := classStreamRecs_of_typed typed rcs (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp [classStreamRecs,hhead,htail,bind,Except.bind,pure,Except.pure]

/-- The per-recursor rule facts at a generator: one rule per constructor of
the recursor's class, each the generated one, with its guards and a literal typing. -/
def TypedRulesCertified (Ty : Typing) (feT feR : FEnv) (g : ClassGen) (recOf : Nat → Option Name)
    (rc : RecShape) (c : Nat) : Prop :=
  (g.ctors.getD c []).length = rc.rules.length ∧
  ∀ (j : Nat) x rule, (g.ctors.getD c [])[j]? = some x → rc.rules[j]? = some rule →
    classGenRule g recOf (rc.cvR.levelParams.map .param) c x = some rule.rhs ∧
    RuleSyntax feT feR rc.cvR (g.nP + g.slots.length + x.nF) rule.rhs ∧
    ∃ ty, Ty feR.env 0 rule.rhs ty

/-- **Every recursor's rules, accepted** (`classRecsRulesOk`): the installed
family is the stream's records, each at its class, with the stream's right-hand sides. -/
theorem classRecsRulesOk_of_typed {Ty : Typing} (typed : TypingRun Ty) {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name} :
    ∀ (rcs : List RecShape) (cs : List Nat), rcs.length = cs.length →
    (∀ (r : Nat) rc c, rcs[r]? = some rc → cs[r]? = some c → TypedRulesCertified Ty feT feR g recOf rc c) →
    classRecsRulesOk (pureOps .verified) feT feR g recOf (rcs.map (·.cvR)) cs =
      .ok ((rcs.zip cs).map fun (rc, c) => (rc.cvR, g.cls.getD c default, rc.rules.map (·.rhs)))
  | [], [], _, _ => by simp [classRecsRulesOk,pure,Except.pure]
  | rc :: rcs, c :: cs, hlen, h => by
    obtain ⟨hl, hrules⟩ := h 0 rc c rfl rfl
    have hhead := classRulesOk_of_typed typed (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      (cvR := rc.cvR) (c := c) (g.ctors.getD c []) rc.rules hl hrules
    have htail := classRecsRulesOk_of_typed typed (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      rcs cs (by simpa using hlen)
      (fun r rc' c' h1 h2 => h (r+1) rc' c' (by simpa using h1) (by simpa using h2))
    simp only [classRecsRulesOk,hhead,htail,bind,Except.bind,pure,Except.pure,List.map_cons,
      List.zip_cons_cons]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- **The generated stage's tail, at a certified generator** (the last three steps of
`genRecCheck`, after the generator input is built): the stream's recursor constants, the
generated types against them, and the generated rules at the rule-less recursors'
environment. The output is the stream's own family. No checker run is assumed. -/
theorem genStageTail_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {p : BlockShape} {rd : ClassRead} {g : ClassGen}
    (hlen : p.recs.length = rd.recCls.length)
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, Ty env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      TypedRulesCertified Ty (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) :
    (do
      let cvRis ← classStreamRecs (pureOps .verified) (mkFEnv env) p.recs
      let cvGs ← classRecTysOk (pureOps .verified) (mkFEnv env) g p.k p.recs cvRis rd.recCls
      classRecsRulesOk (pureOps .verified) (mkFEnv env)
        (classFeR p g.cls cvGs rd.recCls (mkFEnv env)) g (classRecOf rd.recCls cvGs) cvGs rd.recCls) =
      .ok ((p.recs.zip rd.recCls).map fun (rc, c) =>
        (rc.cvR, g.cls.getD c default, rc.rules.map (·.rhs))) := by
  have h1 := classStreamRecs_of_typed typed p.recs consts
  have h2 := classRecTysOk_of_typed typed (k := p.k) (g := g) p.recs rd.recCls hlen
    (fun r rc c hr hc => by
      obtain ⟨hs, ht⟩ := types r rc c hr hc
      obtain ⟨hg, u, hu⟩ := consts rc (List.mem_of_getElem? hr)
      exact ⟨hs, ht, hg, u, hu⟩)
  have h3 := classRecsRulesOk_of_typed typed p.recs rd.recCls hlen rules
  simp only [h1,h2,bind,Except.bind]
  exact h3


/-- **The recursor stage's facts at the actual generator input**, from the
public certificate's facts at the public generator `g`: the actual generator's
prefix is computed, its records' shapes and types are the stream's, and its rules
are certified. Every gate fact is stated at the public generator; the actual one
is reached by datum independence. -/
theorem actualStage_facts_typed {Ty : Typing} {env : Env} {p : BlockShape} {rd : ClassRead} {g : ClassGen}
    {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []))
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, Ty env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      TypedRulesCertified Ty (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) :
    ∃ pre', (actualGen0 g Ms yss).prefixBinders = some pre' ∧
      (∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
        (rc.tgt = ((actualGen0 g Ms yss).cls.getD c default).member.getD p.k ∧
          rc.rP = (actualGen0 g Ms yss).nP + (actualGen0 g Ms yss).slots.length ∧
          rc.mI = rc.rP + ((actualGen0 g Ms yss).cls.getD c default).nIdx) ∧
        classGenRecTy { actualGen0 g Ms yss with pre := pre' } c = some rc.cvR.type) ∧
      (∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
        TypedRulesCertified Ty (mkFEnv env) (classFeR p Ms (p.recs.map (·.cvR)) rd.recCls (mkFEnv env))
          { actualGen0 g Ms yss with pre := pre' } (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) := by
  obtain ⟨pre', hpre', hty, hrule⟩ := actualGen_closed hcls hpre hctors
  refine ⟨pre', hpre', ?_, ?_⟩
  · intro r rc c hr hc
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := types r rc c hr hc
    obtain ⟨hm, hn⟩ := cls_fields hcls c
    refine ⟨⟨?_, ?_, ?_⟩, hty c _ h4 (consts rc (List.mem_of_getElem? hr)).1.fvars⟩
    · show rc.tgt = (Ms.getD c default).member.getD p.k
      rw [hm]; exact h1
    · exact h2
    · show rc.mI = rc.rP + (Ms.getD c default).nIdx
      rw [hn]; exact h3
  · intro r rc c hr hc
    obtain ⟨hl, hj⟩ := rules r rc c hr hc
    have hfeR : classFeR p Ms (p.recs.map (·.cvR)) rd.recCls (mkFEnv env) =
        classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env) := classFeR_cls _ _ _ _ _ _
    refine ⟨?_, ?_⟩
    · show (yss.getD c []).length = rc.rules.length
      rw [← agree_length (hctors c)]; exact hl
    · intro j y rule hy hrl
      obtain ⟨x, hx⟩ : ∃ x, (g.ctors.getD c [])[j]? = some x := by
        have hjl : j < (yss.getD c []).length := (List.getElem?_eq_some_iff.mp hy).1
        rw [← agree_length (hctors c)] at hjl
        exact ⟨_, List.getElem?_eq_getElem hjl⟩
      obtain ⟨hgen, hsyn, ty, hli⟩ := hj j x rule hx hrl
      have hxy := agree_get (hctors c) hx hy
      refine ⟨hrule _ _ c j x y _ hx hy hgen hsyn.fvars, ?_, ty, ?_⟩
      · show RuleSyntax _ (classFeR p Ms _ _ _) rc.cvR (g.nP + g.slots.length + y.nF) rule.rhs
        rw [hfeR, hxy.nF]; exact hsyn
      · rw [hfeR]; exact hli

/-- **The recursor stage's tail at the actual generator input.** -/
theorem genStageTail_actual_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {p : BlockShape} {rd : ClassRead} {g : ClassGen}
    {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []))
    (hlen : p.recs.length = rd.recCls.length)
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, Ty env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      TypedRulesCertified Ty (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) :
    ∃ pre', (actualGen0 g Ms yss).prefixBinders = some pre' ∧
    (do
      let cvRis ← classStreamRecs (pureOps .verified) (mkFEnv env) p.recs
      let cvGs ← classRecTysOk (pureOps .verified) (mkFEnv env) { actualGen0 g Ms yss with pre := pre' }
        p.k p.recs cvRis rd.recCls
      classRecsRulesOk (pureOps .verified) (mkFEnv env)
        (classFeR p Ms cvGs rd.recCls (mkFEnv env)) { actualGen0 g Ms yss with pre := pre' }
        (classRecOf rd.recCls cvGs) cvGs rd.recCls) =
      .ok ((p.recs.zip rd.recCls).map fun (rc, c) =>
        (rc.cvR, Ms.getD c default, rc.rules.map (·.rhs))) := by
  obtain ⟨pre', hpre', ht, hr⟩ := actualStage_facts_typed (Ms := Ms) hcls hpre hctors consts types rules
  exact ⟨pre', hpre', genStageTail_of_typed typed hlen consts ht hr⟩


/-- A strict rule certificate is a typed one at the strict judgment. -/
theorem RulesCertified.toTyped {feT feR : FEnv} {g : ClassGen} {recOf : Nat → Option Name}
    {rc : RecShape} {c : Nat} (h : RulesCertified feT feR g recOf rc c) :
    TypedRulesCertified (fun env d e ty => VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty)
      feT feR g recOf rc c := h

end VLean.FamilySoundness.NestedTypedGenerator
