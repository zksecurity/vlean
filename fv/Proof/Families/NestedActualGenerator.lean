import Proof.Families.NestedPublicRows

/-!
# The actual generator input against the public one

`genRecCheck` builds its generator input from the selected classes (with
their recorded rows `nfs`) and the constructor stage's data (the first row
of each constructor). The generator functions read a class only through
its key, counts, constructors and member, never through `nfs`. With every
datum related to the public one (`CtorsAgree`), the actual generator's
prefix is computed, and every closed generated type and rule of the public
generator is the actual generator's.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedActualGenerator
open ConLeche
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedLiteralInference

/-- A generator input with its classes' recorded rows erased. -/
def stripCls (g : ClassGen) : ClassGen := { g with cls := g.cls.map stripM }

theorem stripM_default : stripM default = default := rfl

theorem getD_strip (L : List TargetMajor) (c : Nat) :
    (L.map stripM).getD c default = stripM (L.getD c default) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[c]? <;> rfl

theorem major_strip (g : ClassGen) : (stripCls g).major = g.major := by
  funext c d
  simp only [ClassGen.major, stripCls, getD_strip]
  rfl

theorem motiveTy_strip (g : ClassGen) : (stripCls g).motiveTy = g.motiveTy := by
  funext c d
  simp only [ClassGen.motiveTy, major_strip]
  rfl

theorem ihParts_strip (g : ClassGen) : (stripCls g).ihParts = g.ihParts := by
  funext t tele w d
  simp only [ClassGen.ihParts, stripCls, getD_strip]
  rfl

theorem minorTy_strip (g : ClassGen) : (stripCls g).minorTy = g.minorTy := by
  funext c x d
  simp only [ClassGen.minorTy, ihParts_strip]
  simp only [stripCls, getD_strip]
  rfl

theorem prefixBinders_strip (g : ClassGen) : (stripCls g).prefixBinders = g.prefixBinders := by
  simp only [ClassGen.prefixBinders, motiveTy_strip, minorTy_strip]
  rfl

theorem classGenRecTy_strip (g : ClassGen) (c : Nat) : classGenRecTy (stripCls g) c = classGenRecTy g c := by
  simp only [classGenRecTy, major_strip]
  rfl

theorem classGenRule_strip (g : ClassGen) (recOf : Nat → Option Name) (rl : List ConLeche.Level) (c : Nat)
    (x : ClassCtor) : classGenRule (stripCls g) recOf rl c x = classGenRule g recOf rl c x := by
  simp only [classGenRule, ihParts_strip]
  rfl

theorem stripCls_pre (g : ClassGen) (pre : List ConLeche.Expr) :
    stripCls { g with pre := pre } = { stripCls g with pre := pre } := rfl

/-- A datum agreement reads its generator only through `ihParts`. -/
theorem datumAgree_transport {g g' : ClassGen} (h : g'.ihParts = g.ihParts) {x y : ClassCtor}
    (a : DatumAgree g x y) : DatumAgree g' x y :=
  ⟨a.cv, a.nF, a.kinds, a.tyD, by rw [h]; exact a.walk⟩

theorem agree_transport {g g' : ClassGen} (h : g'.ihParts = g.ihParts) :
    ∀ {l l' : List ClassCtor}, Agree g l l' → Agree g' l l'
  | _, _, .nil => .nil
  | _, _, .cons a as => .cons (datumAgree_transport h a) (agree_transport h as)

theorem agree_get {g : ClassGen} : ∀ {l l' : List ClassCtor}, Agree g l l' →
    ∀ {j : Nat} {x y : ClassCtor}, l[j]? = some x → l'[j]? = some y → DatumAgree g x y
  | _, _, .nil, _, _, _, hx, _ => by simp at hx
  | _, _, .cons a as, j, x, y, hx, hy => by
    cases j with
    | zero => simp at hx hy; subst hx; subst hy; exact a
    | succ j => exact agree_get as (by simpa using hx) (by simpa using hy)

/-- **The actual generator input, before its prefix**: the public one's
nesting count, parameters, former types, slots and elimination level, the
selected classes (equal to the public ones but for their recorded rows), and
the constructor stage's data. -/
def actualGen0 (g : ClassGen) (Ms : List TargetMajor) (yss : List (List ClassCtor)) : ClassGen :=
  ⟨g.nP, g.params, Ms, g.formerTys, g.slots, yss, g.elim, []⟩

/-- **The actual generator's prefix is computed, and every closed public output
is the actual generator's.** The public generator `g` has its prefix from its own
data (`g.pre` is `prefixBinders` of `g` with an empty prefix). -/
theorem actualGen_closed {g : ClassGen} {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c [])) :
    ∃ pre', (actualGen0 g Ms yss).prefixBinders = some pre' ∧
      (∀ (c : Nat) (T : ConLeche.Expr), classGenRecTy g c = some T → T.hasFvar = false →
        classGenRecTy { actualGen0 g Ms yss with pre := pre' } c = some T) ∧
      (∀ (recOf : Nat → Option Name) (rl : List ConLeche.Level) (c j : Nat) (x y : ClassCtor)
        (R : ConLeche.Expr), (g.ctors.getD c [])[j]? = some x → (yss.getD c [])[j]? = some y →
        classGenRule g recOf rl c x = some R → R.hasFvar = false →
        classGenRule { actualGen0 g Ms yss with pre := pre' } recOf rl c y = some R) := by
  let gp : ClassGen := { g with pre := [] }
  let ga := actualGen0 g Ms yss
  have hs : SameGenUpTo (stripCls gp) (stripCls ga) := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    show Ms.map stripM = g.cls.map stripM
    exact hcls
  have hip : (stripCls gp).ihParts = g.ihParts := by rw [ihParts_strip]; rfl
  have hc : CtorsAgree (stripCls gp) (stripCls ga) := fun c => agree_transport hip (hctors c)
  have her := prefixBinders_er hs hc
  rw [prefixBinders_strip, prefixBinders_strip, hpre] at her
  obtain ⟨pre', hpre'⟩ : ∃ pre', ga.prefixBinders = some pre' := by
    cases h : ga.prefixBinders <;> rw [h] at her <;> simp at her ⊢
  have hsp : SameGenUpTo { stripCls gp with pre := g.pre } { stripCls ga with pre := pre' } :=
    sameGen_withPre hs hc (by rw [prefixBinders_strip]; exact hpre)
      (by rw [prefixBinders_strip]; exact hpre')
  have hg : ({ stripCls gp with pre := g.pre } : ClassGen) = stripCls g := rfl
  have hga : ({ stripCls ga with pre := pre' } : ClassGen) = stripCls { ga with pre := pre' } := rfl
  refine ⟨pre', hpre', ?_, ?_⟩
  · intro c T hT closed
    have := classGenRecTy_of_closed hsp (c := c) (T := T) (by rw [hg, classGenRecTy_strip]; exact hT)
      closed
    rwa [hga, classGenRecTy_strip] at this
  · intro recOf rl c j x y R hx hy hR closed
    have hxy : DatumAgree g x y := agree_get (hctors c) hx hy
    have hxy' : DatumAgree { stripCls gp with pre := g.pre } x y := datumAgree_transport (by
      show (stripCls gp).ihParts = g.ihParts
      exact hip) hxy
    have := classGenRule_of_closed hsp hxy' (recOf := recOf) (rl := rl) (c := c) (R := R)
      (by rw [hg, classGenRule_strip]; exact hR) closed
    rwa [hga, classGenRule_strip] at this

theorem consBlockRecsBareF_fst (p : BlockShape) : ∀ (m : Nat) (L L' : List (ConstantVal × Nat)) (fe : FEnv),
    L.map Prod.fst = L'.map Prod.fst → consBlockRecsBareF p m L fe = consBlockRecsBareF p m L' fe
  | _, [], [], _, _ => rfl
  | m, (a, _) :: L, (a', _) :: L', fe, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [consBlockRecsBareF]
    exact consBlockRecsBareF_fst p (m + 1) L L' _ h
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h

/-- The rule-less recursors' environment does not read the classes. -/
theorem classFeR_cls (p : BlockShape) (Ms Ms' : List TargetMajor) (cvGs : List ConstantVal)
    (recCls : List Nat) (fe : FEnv) : classFeR p Ms cvGs recCls fe = classFeR p Ms' cvGs recCls fe := by
  unfold classFeR
  apply consBlockRecsBareF_fst
  simp [List.map_map, Function.comp_def]

theorem agree_length {g : ClassGen} : ∀ {l l' : List ClassCtor}, Agree g l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ as => by simp [agree_length as]

theorem cls_fields {g : ClassGen} {Ms : List TargetMajor} (hcls : Ms.map stripM = g.cls.map stripM)
    (c : Nat) : (Ms.getD c default).member = (g.cls.getD c default).member ∧
      (Ms.getD c default).nIdx = (g.cls.getD c default).nIdx := by
  have h := congrArg (fun L => L.getD c default) hcls
  simp only [getD_strip] at h
  have := majorsAgree_fields (Ms := Ms) (g := g) (fun t => by
    have h' := congrArg (fun L => L.getD t default) hcls
    simpa only [getD_strip] using h') c
  exact ⟨this.2.2.2.2.2.2.1, this.2.2.2.2.1⟩

/-- **The recursor stage's facts at the actual generator input**, from the
public certificate's facts at the public generator `g`: the actual generator's
prefix is computed, its records' shapes and types are the stream's, and its rules
are certified. Every gate fact is stated at the public generator; the actual one
is reached by datum independence. -/
theorem actualStage_facts {env : Env} {p : BlockShape} {rd : ClassRead} {g : ClassGen}
    {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []))
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, LiteralInfer env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      RulesCertified (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) :
    ∃ pre', (actualGen0 g Ms yss).prefixBinders = some pre' ∧
      (∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
        (rc.tgt = ((actualGen0 g Ms yss).cls.getD c default).member.getD p.k ∧
          rc.rP = (actualGen0 g Ms yss).nP + (actualGen0 g Ms yss).slots.length ∧
          rc.mI = rc.rP + ((actualGen0 g Ms yss).cls.getD c default).nIdx) ∧
        classGenRecTy { actualGen0 g Ms yss with pre := pre' } c = some rc.cvR.type) ∧
      (∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
        RulesCertified (mkFEnv env) (classFeR p Ms (p.recs.map (·.cvR)) rd.recCls (mkFEnv env))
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
theorem genStageTail_actual {env : Env} {p : BlockShape} {rd : ClassRead} {g : ClassGen}
    {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []))
    (hlen : p.recs.length = rd.recCls.length)
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, LiteralInfer env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      RulesCertified (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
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
  obtain ⟨pre', hpre', ht, hr⟩ := actualStage_facts (Ms := Ms) hcls hpre hctors consts types rules
  exact ⟨pre', hpre', genStageTail_of_literal hlen consts ht hr⟩

end VLean.FamilySoundness.NestedActualGenerator
