import Proof.Families.NestedTypedGenerator
import Proof.Families.NestedLiteralStream
import Proof.Families.NestedRelaxedInference

/-!
# The stream's recursors against the generated ones, up to a positive comparison

`streamRecsCheck` compares each stream record with the generated recursor. The literal certificate
(`NestedLiteralStream`) requires the stream's type and right-hand sides to be the generated ones. A
record may differ: the checker then compares the types binder by binder up to the major
(`recTyCheck`, `recDomsAt`, `recTyOpened`) and each differing right-hand side by `ruleAgree` (typing of
both, equal types, equal terms). This module certifies those two comparisons from finite readings:
the guards, positive typing judgments `Ty`, and a positive comparison `cmp` at the exact depths the
checker uses, with `TypingRun Ty` and `CmpSound .verified cmp` proof-side interfaces. No certificate
field is a run of a checker operation. The shape, major and binder readings are the literal ones.

The second part is the generated rules iteration (`classRulesOk`, `classRecsRulesOk`) at computed
generated constants and computed right-hand sides, no longer the stream's.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedConvertedStream
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedLiteralStream VLean.FamilySoundness.NestedTypedGenerator
  VLean.FamilySoundness.NestedPublicGenerator

/-! ## The type comparison -/

/-- **A record's type against the generated one, finitely**: closed, at the record's level parameters,
resolving, typed by `Ty` as a sort, and both telescopes opened `n` deep with each domain and the
residues related by `cmp` at the depths the checker compares them. -/
structure RecTyTyped (Ty : Typing) (cmp : Cmp) (fe : FEnv) (lps : List Name) (n : Nat)
    (s g : ConLeche.Expr) : Prop where
  bvars : s.looseBVarsBounded 0 = true
  sfree : s.hasFvar = false
  gfree : g.hasFvar = false
  params : s.allLevelParamsDefined lps = true
  resolves : s.constsResolveF fe = true
  typed : ∃ u, Ty fe.env 0 s (.sort u)
  opened : ∃ sfvs srest gfvs grest, openPisAtFvars n s 0 = some (sfvs, srest) ∧
    openPisAtFvars n g 0 = some (gfvs, grest) ∧
    (∀ j, j < n → ∃ a b, sfvs[j]? = some a ∧ gfvs[j]? = some b ∧
      cmp fe.env j a.fvarTypeD b.fvarTypeD) ∧
    cmp fe.env n srest grest

theorem recDomsAt_of_cmp {cmp : Cmp} (sound : CmpSound .verified cmp) {env : Env} {rec : Name}
    {sfvs gfvs : List ConLeche.Expr} :
    ∀ (k j : Nat), (∀ i, j ≤ i → i < j + k → ∃ a b, sfvs[i]? = some a ∧ gfvs[i]? = some b ∧
      cmp env i a.fvarTypeD b.fvarTypeD) →
      recDomsAt (pureOps .verified) env rec sfvs gfvs j k = .ok ()
  | 0, _, _ => rfl
  | k + 1, j, h => by
    obtain ⟨a, b, ha, hb, hc⟩ := h j (Nat.le_refl _) (by omega)
    have hd : (pureOps .verified).isDefEq env j a.fvarTypeD b.fvarTypeD = .ok true := sound env j _ _ hc false
    have tail := recDomsAt_of_cmp (rec := rec) (sfvs := sfvs) (gfvs := gfvs) sound k (j + 1) (fun i h1 h2 => h i (by omega) (by omega))
    simp only [recDomsAt, unwrapOr, ha, hb, hd, bind, Except.bind, pure, Except.pure, ite_true]
    exact tail

theorem recTyCheck_of_typed {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {fe : FEnv} {rec : Name} {lps : List Name} {n : Nat}
    {s g : ConLeche.Expr} (h : RecTyTyped Ty cmp fe lps n s g) :
    recTyCheck (pureOps .verified) fe rec lps n s g = .ok () := by
  obtain ⟨u, hu⟩ := h.typed
  obtain ⟨sfvs, srest, gfvs, grest, hs, hg, hdoms, hres⟩ := h.opened
  have inf : (pureOps .verified).inferType fe.env 0 s = .ok (.sort u) := typed _ _ _ _ hu
  have ens : (pureOps .verified).ensureSort fe.env 0 (.sort u) = .ok u := by
    show ensureSortCore .verified false fe.env 0 (.sort u) = .ok u
    simp [ensureSortCore_eq, whnf_sort, bind, Except.bind, pure, Except.pure]
  have doms := recDomsAt_of_cmp (rec := rec) (sfvs := sfvs) (gfvs := gfvs) sound n 0
    (fun i _ h2 => hdoms i (by omega))
  have hr : (pureOps .verified).isDefEq fe.env n srest grest = .ok true := sound _ _ _ _ hres false
  have hb : (s.looseBVarsBounded 0 && !s.hasFvar && !g.hasFvar) = true := by
    simp [h.bvars, h.sfree, h.gfree]
  unfold recTyCheck
  simp only [hb, h.params, h.resolves, inf, ens, hs, hg, recTyOpened, doms, hr, bind, Except.bind,
    pure, Except.pure, ite_true]

/-! ## One rule's agreement -/

/-- **A rule against the generated one, finitely**: closed, at the record's level parameters,
resolving, both typed by `Ty`, their types and the terms related by `cmp` at depth 0. -/
structure RuleTyped (Ty : Typing) (cmp : Cmp) (fe : FEnv) (lps : List Name) (s g : ConLeche.Expr) :
    Prop where
  bvars : s.looseBVarsBounded 0 = true
  sfree : s.hasFvar = false
  gfree : g.hasFvar = false
  params : s.allLevelParamsDefined lps = true
  resolves : s.constsResolveF fe = true
  typing : ∃ ts tg, Ty fe.env 0 s ts ∧ Ty fe.env 0 g tg ∧ cmp fe.env 0 ts tg ∧ cmp fe.env 0 s g

theorem ruleAgree_of_typed {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {fe : FEnv} {rec ctor : Name} {lps : List Name}
    {s g : ConLeche.Expr} (h : RuleTyped Ty cmp fe lps s g) :
    ruleAgree (pureOps .verified) fe rec ctor lps s g = .ok () := by
  obtain ⟨ts, tg, hs, hg, hc1, hc2⟩ := h.typing
  have i1 : (pureOps .verified).inferType fe.env 0 s = .ok ts := typed _ _ _ _ hs
  have i2 : (pureOps .verified).inferType fe.env 0 g = .ok tg := typed _ _ _ _ hg
  have d1 : (pureOps .verified).isDefEq fe.env 0 ts tg = .ok true := sound _ _ _ _ hc1 false
  have d2 : (pureOps .verified).isDefEq fe.env 0 s g = .ok true := sound _ _ _ _ hc2 false
  have hb : (s.looseBVarsBounded 0 && !s.hasFvar && !g.hasFvar) = true := by
    simp [h.bvars, h.sfree, h.gfree]
  unfold ruleAgree
  simp only [hb, h.params, h.resolves, i1, i2, d1, d2, bind, Except.bind, pure, Except.pure, ite_true]

/-- A rule is the generated one, or it agrees with it finitely; and it binds its arguments. -/
structure RuleConv (Ty : Typing) (cmp : Cmp) (fe : FEnv) (lps : List Name) (rP : Nat) (r : RecRule)
    (g : ConLeche.Expr) : Prop where
  binders : (r.rhs.stripLams (rP + r.nfields)).isSome = true
  agree : r.rhs = g ∨ RuleTyped Ty cmp fe lps r.rhs g

theorem streamRulesCheck_of_conv {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {fe : FEnv} {rec : Name} {lps : List Name} {rP : Nat} :
    ∀ {rs : List RecRule} {gs : List ConLeche.Expr}, Pairs (RuleConv Ty cmp fe lps rP) rs gs →
      streamRulesCheck (pureOps .verified) fe rec lps rP rs gs = .ok ()
  | _, _, .nil => rfl
  | _, _, @Pairs.cons _ _ _ r g rs gs h t => by
    have binds : ruleBinds (m := CheckM) rec rP r = .ok () := by
      simp [ruleBinds, h.binders, pure, Except.pure]
    have tail := streamRulesCheck_of_conv (rec := rec) typed sound t
    by_cases hb : (r.rhs == g) = true
    · simp [streamRulesCheck, binds, hb, tail, bind, Except.bind]
    · have hne : r.rhs ≠ g := fun e => hb (by simp [e])
      have hty : RuleTyped Ty cmp fe lps r.rhs g := h.agree.resolve_left hne
      have agree := ruleAgree_of_typed (rec := rec) (ctor := r.ctor) typed sound hty
      simp [streamRulesCheck, binds, hb, agree, tail, bind, Except.bind]

/-! ## One recursor and the family -/

/-- **A stream record against its generated recursor, finitely.** -/
structure RecConv (Ty : Typing) (cmp : Cmp) (fe : FEnv) (rc : RecShape)
    (g : ConstantVal × TargetMajor × List ConLeche.Expr) : Prop where
  type : rc.cvR.type = g.1.type ∨
    RecTyTyped Ty cmp fe g.1.levelParams (rc.mI + 1) rc.cvR.type g.1.type
  shape : rc.rules.map (fun r => (r.ctor, r.nfields)) = g.2.1.ctors.map (fun c => (c.1.name, c.2))
  major : streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true
  rules : Pairs (RuleConv Ty cmp fe g.1.levelParams rc.rP) rc.rules g.2.2

theorem streamRecCheck_of_conv {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {fe : FEnv} {rc : RecShape}
    {g : ConstantVal × TargetMajor × List ConLeche.Expr} (h : RecConv Ty cmp fe rc g) :
    streamRecCheck (pureOps .verified) fe rc g = .ok () := by
  have shape := streamRulesShape_of_literal (rec := rc.cvR.name) rc.rules g.2.1.ctors h.shape
  have rules := streamRulesCheck_of_conv (rec := g.1.name) typed sound h.rules
  unfold streamRecCheck streamRecCompare
  simp only [shape, h.major, bind, Except.bind, ite_true, Bool.not_eq_true']
  by_cases hb : (rc.cvR.type == g.1.type) = true
  · simp [hb, rules, bind, Except.bind, pure, Except.pure]
  · have hne : rc.cvR.type ≠ g.1.type := fun e => hb (by simp [e])
    have := recTyCheck_of_typed (rec := g.1.name) typed sound (h.type.resolve_left hne)
    simp [hb, this, rules, bind, Except.bind]

theorem streamRecsCheck_of_conv {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {fe : FEnv} {rs : List RecShape}
    {gs : List (ConstantVal × TargetMajor × List ConLeche.Expr)}
    (h : Pairs (RecConv Ty cmp fe) rs gs) :
    streamRecsCheck (pureOps .verified) fe rs gs = .ok () := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp [streamRecsCheck, streamRecCheck_of_conv typed sound h, ih, bind, Except.bind]


/-! ## The generated rules, at computed constants and right-hand sides -/

/-- **A recursor's generated rules, finitely**: one computed right-hand side per constructor of its
class, each the generator's (`classGenRule`), with its syntax guards and a typing by `Ty` at the
rule-less recursors' environment. -/
def GeneratedRulesTyped (Ty : Typing) (feT feR : FEnv) (g : ClassGen) (recOf : Nat → Option Name)
    (cvR : ConstantVal) (c : Nat) (gens : List ConLeche.Expr) : Prop :=
  (g.ctors.getD c []).length = gens.length ∧
  ∀ (j : Nat) x gen, (g.ctors.getD c [])[j]? = some x → gens[j]? = some gen →
    classGenRule g recOf (cvR.levelParams.map .param) c x = some gen ∧
    RuleSyntax feT feR cvR (g.nP + g.slots.length + x.nF) gen ∧ ∃ ty, Ty feR.env 0 gen ty

theorem classRulesOk_of_gen {Ty : Typing} (typed : TypingRun Ty) {feT feR : FEnv} {g : ClassGen}
    {recOf : Nat → Option Name} {cvR : ConstantVal} {c : Nat} :
    ∀ (xs : List ClassCtor) (gens : List ConLeche.Expr), xs.length = gens.length →
    (∀ (j : Nat) x gen, xs[j]? = some x → gens[j]? = some gen →
      classGenRule g recOf (cvR.levelParams.map .param) c x = some gen ∧
      RuleSyntax feT feR cvR (g.nP + g.slots.length + x.nF) gen ∧ ∃ ty, Ty feR.env 0 gen ty) →
    classRulesOk (pureOps .verified) feT feR g recOf cvR c xs = .ok gens
  | [], [], _, _ => by simp [classRulesOk, pure, Except.pure]
  | x :: xs, gen :: gens, hlen, h => by
    obtain ⟨hgen, hsyn, ty, hty⟩ := h 0 x gen rfl rfl
    have hhead := classRuleOk_of_typed typed hsyn hty
    have htail := classRulesOk_of_gen typed (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      (cvR := cvR) (c := c) xs gens (by simpa using hlen)
      (fun j x' r' h1 h2 => h (j + 1) x' r' (by simpa using h1) (by simpa using h2))
    simp [classRulesOk, hgen, unwrapOr, hhead, htail, bind, Except.bind, pure, Except.pure]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- **Every recursor's generated rules, accepted**, at computed generated constants `cvs`, classes
`cs` and right-hand sides `gensL`: the output is the generated family. -/
theorem classRecsRulesOk_of_gen {Ty : Typing} (typed : TypingRun Ty) {feT feR : FEnv} {g : ClassGen}
    {recOf : Nat → Option Name} :
    ∀ (cvs : List ConstantVal) (cs : List Nat) (gensL : List (List ConLeche.Expr)),
    cvs.length = cs.length → cvs.length = gensL.length →
    (∀ (r : Nat) cv c gens, cvs[r]? = some cv → cs[r]? = some c → gensL[r]? = some gens →
      GeneratedRulesTyped Ty feT feR g recOf cv c gens) →
    classRecsRulesOk (pureOps .verified) feT feR g recOf cvs cs =
      .ok (((cvs.zip cs).zip gensL).map fun q => (q.1.1, g.cls.getD q.1.2 default, q.2))
  | [], [], [], _, _, _ => by simp [classRecsRulesOk, pure, Except.pure]
  | cv :: cvs, c :: cs, gens :: gensL, hl1, hl2, h => by
    obtain ⟨hl, hrules⟩ := h 0 cv c gens rfl rfl rfl
    have hhead := classRulesOk_of_gen typed (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      (cvR := cv) (c := c) (g.ctors.getD c []) gens hl hrules
    have htail := classRecsRulesOk_of_gen typed (feT := feT) (feR := feR) (g := g) (recOf := recOf)
      cvs cs gensL (by simpa using hl1) (by simpa using hl2)
      (fun r cv' c' gens' a b c'' => h (r + 1) cv' c' gens' (by simpa using a) (by simpa using b)
        (by simpa using c''))
    simp only [classRecsRulesOk, hhead, htail, bind, Except.bind, pure, Except.pure, List.zip_cons_cons,
      List.map_cons]
  | [], [], _ :: _, _, h2, _ => by simp at h2
  | [], _ :: _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2

end VLean.FamilySoundness.NestedConvertedStream
