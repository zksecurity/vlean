import Proof.K.Nested.Recursor.Loop

/-! The clauses of `RelaxedCertificate` that the `recursor` family checks, at
the bundles of the certificate, from one unit NpRecsDone request. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Typing (Request GeneratedScope Typed)

/-- Ten clauses of `RelaxedCertificate`, word for word. `of_certificate` checks
that they are the certificate's own. -/
structure RecursorClauses {before : Context} {groups : List SourceGroup} (roles : Roles)
    (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) : Prop where
  ruleKeys : ∀ r ∈ p.recursors, (r.rules.map (·.ctor)).Nodup
  streamTyped : ∀ rc ∈ (shape p w.sort).recs, ∃ u,
    (ctorRecBundle roles src p).infer before.1 0 rc.cvR.type (.sort u)
  generatedTypes : ∀ (r : Nat) rc c t, (shape p w.sort).recs[r]? = some rc →
    w.read.recCls[r]? = some c → w.gtys[r]? = some t →
    (rc.tgt = (w.gen.cls.getD c default).member.getD (shape p w.sort).k ∧
      rc.rP = w.gen.nP + w.gen.slots.length ∧ rc.mI = rc.rP + (w.gen.cls.getD c default).nIdx) ∧
    ConLeche.classGenRecTy w.gen c = some t ∧
    t.looseBVarsBounded 0 = true ∧ t.hasFvar = false ∧
    t.allLevelParamsDefined rc.cvR.levelParams = true ∧
    (∃ u, (ctorRecBundle roles src p).infer before.1 0 t (.sort u)) ∧
    (ctorRecBundle roles src p).compare 0 rc.cvR.type t
  generatedRules : ∀ (r : Nat) rc c gens, (shape p w.sort).recs[r]? = some rc →
    w.read.recCls[r]? = some c → w.gens[r]? = some gens →
    (w.gen.ctors.getD c []).length = gens.length ∧
    ∀ (j : Nat) x g, (w.gen.ctors.getD c [])[j]? = some x → gens[j]? = some g →
      ConLeche.classGenRule w.gen
          (ConLeche.classRecOf w.read.recCls (generatedConsts (shape p w.sort).recs w.gtys))
          (rc.cvR.levelParams.map .param) c x = some g ∧
      g.looseBVarsBounded 0 = true ∧ g.hasFvar = false ∧
      g.allLevelParamsDefined rc.cvR.levelParams = true ∧
      (∃ rbs body, g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) = some (rbs, body) ∧
        ∀ b ∈ rbs, ResolvesAt before.1 (ctorView src p) b) ∧
      ∃ ty, (rulesBundle roles src p w).infer before.1 0 g ty
  recursorK : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    rc.isK = ConLeche.recKExpected (shape p w.sort) (w.classes.getD c default)
  ruleShapes : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    rc.rules.map (fun r => (r.ctor, r.nfields)) =
      (w.classes.getD c default).ctors.map (fun x => (x.1.name, x.2))
  majorsFire : ∀ (r : Nat) rc c, (shape p w.sort).recs[r]? = some rc → w.read.recCls[r]? = some c →
    ConLeche.streamNestedOk rc.cvR.type rc.mI rc.rP
      (ConLeche.generatedFire (w.classes.getD c default) rc.rP) = true
  ruleBinders : ∀ rc ∈ (shape p w.sort).recs, ∀ r ∈ rc.rules,
    (r.rhs.stripLams (rc.rP + r.nfields)).isSome = true
  streamTypes : ∀ (r : Nat) rc t, (shape p w.sort).recs[r]? = some rc → w.gtys[r]? = some t →
    rc.cvR.type = t ∨
      RecTypeAt before.1 (streamBundle roles src p w) rc.cvR.levelParams (rc.mI + 1) rc.cvR.type t
  streamRules : ∀ (r : Nat) rc gens, (shape p w.sort).recs[r]? = some rc → w.gens[r]? = some gens →
    rc.rules.length = gens.length ∧
    ∀ (j : Nat) rule g, rc.rules[j]? = some rule → gens[j]? = some g →
      rule.rhs = g ∨ RuleAgreeAt before.1 (streamBundle roles src p w) rc.cvR.levelParams rule.rhs g

theorem RecursorClauses.of_certificate {before after : Context} {groups : List SourceGroup}
    {roles : Roles} {annotations : Nat → Option Nat} {src : Sources before groups} {p : PublicBlock}
    {w : RelaxedWitness} (cert : RelaxedCertificate roles annotations groups before p src w after) :
    RecursorClauses roles src p w :=
  ⟨cert.ruleKeys, cert.streamTyped, cert.generatedTypes, cert.generatedRules, cert.recursorK,
    cert.ruleShapes, cert.majorsFire, cert.ruleBinders, cert.streamTypes, cert.streamRules⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {before : Context} {groups : List SourceGroup} {src : Sources before groups} {roles : Roles}

/-- A class of the witness is the generator's class at the same index, up to
its recorded normal forms. -/
private theorem gen_class (shaped : GeneratorShape p w) {i : Nat} {M : ConLeche.TargetMajor}
    (isClass : w.classes[i]? = some M) :
    (w.gen.cls.getD i default).member = M.member ∧ (w.gen.cls.getD i default).nIdx = M.nIdx ∧
      (w.gen.cls.getD i default).ctors = M.ctors := by
  have here := congrArg (·[i]?) shaped.classes
  simp only [List.getElem?_map, isClass, Option.map_some] at here
  obtain ⟨M', atGen, same⟩ := Option.map_eq_some_iff.mp here.symm
  rw [getD_of_some atGen]
  have member := congrArg ConLeche.TargetMajor.member same
  have nIdx := congrArg ConLeche.TargetMajor.nIdx same
  have ctors := congrArg ConLeche.TargetMajor.ctors same
  exact ⟨member, nIdx, ctors⟩

/-- What one finished recursor establishes: its own clauses, and those of each
rule. -/
private structure Checked (roles : Roles) (src : Sources before groups) (p : PublicBlock)
    (w : RelaxedWitness) (r : Nat) (rc : RecursorRecord) (i : Nat) (M : ConLeche.TargetMajor)
    (t : ConLeche.Expr) (gens : List ConLeche.Expr) : Prop where
  atRec : p.recursors[r]? = some rc
  atClass : w.read.recCls[r]? = some i
  isClass : w.classes[i]? = some M
  atType : w.gtys[r]? = some t
  atGens : w.gens[r]? = some gens
  width : gens.length = rc.rules.length
  ok : RecordOk before.1 (ctorRecBundle roles src p) (rulesBundle roles src p w) p w r i rc M t
  rules : ∀ j < rc.rules.length, ∃ rule x g, rc.rules[j]? = some rule ∧
    (w.gen.ctors.getD i [])[j]? = some x ∧ gens[j]? = some g ∧
    RuleAt before.1 (rulesBundle roles src p w) (ctorView src p) p w r j i rule x g

private theorem checked_of_request (set : Setting key params pvs heights traces events d b first p w)
    (ids : ConstructorIds events d b first)
    (resolve : Tables.ResolveReads events d b first before.1 (ctorView src p) 2)
    (typed₃ : Typed events d traces b first 3 before.1 p.original.large (ctorRecBundle roles src p))
    (typed₄ : GeneratedScope p w →
      Typed events d traces b first 4 before.1 p.original.large (rulesBundle roles src p w))
    (sent : Request events 384 [b, first]) {r : Nat} (inside : r < p.recursors.length) :
    ∃ rc i M t gens, Checked roles src p w r rc i M t gens := by
  have generated := generatedScope set sent
  obtain ⟨finished, _, small⟩ := npRecsDone_of_request set sent
  obtain ⟨r, rfl⟩ := index_cast inside (small.trans (by decide))
  obtain ⟨ok, rc, gens, atRec, atGens, width, narrow, rules⟩ := finished r inside
  obtain ⟨rc', i, M, t, atRec', atClass, isClass, atType, record⟩ :=
    npRecOk_of_request set generated typed₃ (typed₄ generated) ok
  cases Option.some.inj (atRec'.symm.trans atRec)
  refine ⟨rc, i, M, t, gens, atRec, atClass, isClass, atType, atGens, width, record, fun j lt => ?_⟩
  obtain ⟨j, rfl⟩ := index_cast lt narrow
  obtain ⟨rc₂, i₂, gens₂, rule, x, g, atRec₂, atClass₂, atGens₂, atRule, atCtor, atGen, checked⟩ :=
    npRuleOk_of_request set ids resolve (typed₄ generated) (rules j lt)
  cases Option.some.inj (atRec₂.symm.trans atRec)
  cases Option.some.inj (atClass₂.symm.trans atClass)
  cases Option.some.inj (atGens₂.symm.trans atGens)
  exact ⟨rule, x, g, atRule, atCtor, atGen, checked⟩

/-- **A unit NpRecsDone request establishes the ten recursor clauses of the
relaxed certificate.** The judgments at the last view may depend on the scope
of the generated types, which this theorem supplies. -/
theorem recursorClauses_of_request (set : Setting key params pvs heights traces events d b first p w)
    (ids : ConstructorIds events d b first)
    (resolve : Tables.ResolveReads events d b first before.1 (ctorView src p) 2)
    (typed₃ : Typed events d traces b first 3 before.1 p.original.large (ctorRecBundle roles src p))
    (typed₄ : GeneratedScope p w →
      Typed events d traces b first 4 before.1 p.original.large (rulesBundle roles src p w))
    (sent : Request events 384 [b, first]) : RecursorClauses roles src p w := by
  have all {r : Nat} (inside : r < p.recursors.length) :=
    checked_of_request set ids resolve typed₃ typed₄ sent inside
  have record {r : Nat} {rs : ConLeche.RecShape} (hit : (shape p w.sort).recs[r]? = some rs) :
      ∃ rc i M t gens, Checked roles src p w r rc i M t gens ∧ rs = recordAt p r rc := by
    rw [shape_recs] at hit
    obtain ⟨rc, atRec, same⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rc', i, M, t, gens, checked⟩ := all (List.getElem?_eq_some_iff.mp atRec).1
    cases Option.some.inj (checked.atRec.symm.trans atRec)
    exact ⟨_, i, M, t, gens, checked, same.symm⟩
  constructor
  · intro rc mem
    obtain ⟨r, inside, value⟩ := List.getElem_of_mem mem
    obtain ⟨rc', i, M, t, gens, checked⟩ := all inside
    cases Option.some.inj (checked.atRec.symm.trans (List.getElem?_eq_some_iff.mpr ⟨inside, value⟩))
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro n j hn hj lt
    simp only [List.length_map] at hn hj
    obtain ⟨rule, x, g, atRule, _, _, ruleOk⟩ := checked.rules j hj
    obtain ⟨other, atOther, different⟩ := ruleOk.keys _ rule checked.atRec atRule n lt
    simp only [List.getElem_map, (List.getElem?_eq_some_iff.mp atRule).2,
      (List.getElem?_eq_some_iff.mp atOther).2]
    exact different.symm
  · intro rs mem
    obtain ⟨r, hit⟩ := List.getElem?_of_mem mem
    obtain ⟨rc, i, M, t, gens, checked, rfl⟩ := record hit
    exact checked.ok.streamTyped
  · intro r rs i t hit atClass atType
    obtain ⟨rc, i', M, t', gens, checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atClass.symm.trans atClass)
    cases Option.some.inj (checked.atType.symm.trans atType)
    obtain ⟨member, nIdx, _⟩ := gen_class set.shaped checked.isClass
    have ok := checked.ok
    refine ⟨⟨?_, ok.parameters, ?_⟩, ok.generated, ok.bound, ok.noFvar, ok.defined, ok.typed, ok.compared⟩
    · rw [member, shape_k]
      exact ok.target
    · rw [nIdx, ← ok.indices]
      rfl
  · intro r rs i gens hit atClass atGens
    obtain ⟨rc, i', M, t, gens', checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atClass.symm.trans atClass)
    cases Option.some.inj (checked.atGens.symm.trans atGens)
    obtain ⟨_, _, ctors⟩ := gen_class set.shaped checked.isClass
    refine ⟨by rw [set.shaped.constructors, ctors, ← checked.ok.ruleCount, checked.width], ?_⟩
    intro j x g atCtor atGen
    have inside := (List.getElem?_eq_some_iff.mp atGen).1
    rw [checked.width] at inside
    obtain ⟨rule, x', g', _, atCtor', atGen', ok⟩ := checked.rules j inside
    cases Option.some.inj (atCtor'.symm.trans atCtor)
    cases Option.some.inj (atGen'.symm.trans atGen)
    exact ⟨ok.generated, ok.bound, ok.noFvar, ok.defined, ok.resolved, ok.typed⟩
  · intro r rs i hit atClass
    obtain ⟨rc, i', M, t, gens, checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atClass.symm.trans atClass)
    rw [getD_of_some checked.isClass, checked.ok.recursorK]
    rfl
  · intro r rs i hit atClass
    obtain ⟨rc, i', M, t, gens, checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atClass.symm.trans atClass)
    rw [getD_of_some checked.isClass]
    apply List.ext_getElem?
    intro j
    simp only [recordAt, List.map_map, List.getElem?_map]
    rcases Nat.lt_or_ge j rc.rules.length with inside | outside
    · obtain ⟨rule, x, atRule, atCtor, name, count⟩ := checked.ok.ruleShapes rc _ M checked.atRec
        checked.atClass checked.isClass j inside
      simp [atRule, atCtor, name, count]
    · rw [List.getElem?_eq_none outside, List.getElem?_eq_none (checked.ok.ruleCount ▸ outside)]
      rfl
  · intro r rs i hit atClass
    obtain ⟨rc, i', M, t, gens, checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atClass.symm.trans atClass)
    rw [getD_of_some checked.isClass]
    exact checked.ok.major
  · intro rs mem rl among
    obtain ⟨r, hit⟩ := List.getElem?_of_mem mem
    obtain ⟨rc, i, M, t, gens, checked, rfl⟩ := record hit
    obtain ⟨rule, listed, rfl⟩ := List.mem_map.mp among
    obtain ⟨j, inside, value⟩ := List.getElem_of_mem listed
    obtain ⟨rule', x, g, atRule, _, _, ok⟩ := checked.rules j inside
    cases Option.some.inj (atRule.symm.trans (List.getElem?_eq_some_iff.mpr ⟨inside, value⟩))
    exact ok.binders
  · intro r rs t hit atType
    obtain ⟨rc, i, M, t', gens, checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atType.symm.trans atType)
    exact checked.ok.streamType
  · intro r rs gens hit atGens
    obtain ⟨rc, i, M, t, gens', checked, rfl⟩ := record hit
    cases Option.some.inj (checked.atGens.symm.trans atGens)
    refine ⟨by rw [checked.width]; exact List.length_map _, ?_⟩
    intro j rl g atRule atGen
    simp only [recordAt, List.getElem?_map] at atRule
    obtain ⟨rule, stored, rfl⟩ := Option.map_eq_some_iff.mp atRule
    obtain ⟨rule', x, g', atRule', _, atGen', ok⟩ :=
      checked.rules j (List.getElem?_eq_some_iff.mp stored).1
    cases Option.some.inj (atRule'.symm.trans stored)
    cases Option.some.inj (atGen'.symm.trans atGen)
    exact ok.stream

/-- The `ruleKeys` clause also follows from `ruleShapes` when the constructors
of each class have distinct names, without comparing slot ids. -/
theorem ruleKeys_of_shapes {r : Nat} {rc : RecursorRecord} {i : Nat} {M : ConLeche.TargetMajor}
    (atRec : p.recursors[r]? = some rc) (atClass : w.read.recCls[r]? = some i)
    (isClass : w.classes[i]? = some M) (count : rc.rules.length = M.ctors.length)
    (shapes : ShapePrefix p w r rc.rules.length) (distinct : (M.ctors.map (·.1.name)).Nodup) :
    (rc.rules.map (·.ctor)).Nodup := by
  have names : (rc.rules.map (·.ctor)).map indexNames.constant = M.ctors.map (·.1.name) := by
    apply List.ext_getElem?
    intro j
    simp only [List.map_map, List.getElem?_map]
    rcases Nat.lt_or_ge j rc.rules.length with inside | outside
    · obtain ⟨rule, x, atRule, atCtor, name, _⟩ := shapes rc i M atRec atClass isClass j inside
      simp [atRule, atCtor, name]
    · rw [List.getElem?_eq_none outside, List.getElem?_eq_none (count ▸ outside)]
      rfl
  rw [← names] at distinct
  exact List.Nodup.of_map _ distinct

end VLean.K.Nested.Recursor
