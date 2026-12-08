import Proof.Families.NestedWalkedTypedGenRec
import Proof.Families.NestedConvertedRecTypes
import Proof.Families.NestedConvertedStream

/-!
# The generated recursor stage with generated types and rules that differ from the stream's

`NestedWalkedTypedGenRec.genRecCheck_okWalked_select_typed` concludes the stream's own family: the
generated types and right-hand sides equal the stream's. Here they may differ.

* The generated types `gtys` are the public generator's (`classGenRecTy g c`), each with its own
  guards, a positive typing `Ty` and a positive conversion certificate `convB` between the stream's
  type and the generated one (`NestedConvertedRecTypes`).
* The generated right-hand sides `gensL` are the public generator's (`classGenRule`), typed at the
  rule-less recursors' environment holding the GENERATED constants (`GeneratedRulesTyped`,
  `NestedConvertedStream`).
* The actual generator input is identified with the public one only to read these closed generated
  outputs (datum independence), never with the stream.

The conclusion is the computed generated family: `(cvGs, selected classes, gensL)`. The early stage
(positivity table, selection, constructors) is factored as `walked_stage`. `TypingRun Ty` is a
proof-side parameter; `hpins` is the proof-side run discharged from the history.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedConvertedGenRec
open ConLeche
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedActualGenerator
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)
open VLean.FamilySoundness.NestedLiteralMatching
open VLean.FamilySoundness.NestedLiteralGenRec
open VLean.FamilySoundness.NestedUnarySelection
open VLean.FamilySoundness.NestedSelectedGenRec
open VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedTypedGenerator
open VLean.FamilySoundness.NestedLiteralStream
open VLean.FamilySoundness.NestedWalkedGenerator VLean.FamilySoundness.NestedWalkedGenRec
open VLean.FamilySoundness.NestedBinderComparison
open VLean.FamilySoundness.NestedConvertedStream VLean.FamilySoundness.NestedConvertedRecTypes

/-! ## The early stage, once -/

set_option maxHeartbeats 2000000 in
/-- **The positivity table's selection, the constructors and the generator input's data**, from the
finite readings: everything `genRecCheck` computes before the recursors' types, at the public
generator over walked data. -/
theorem walked_stage {env : Env} {p : BlockShape} {params : List ConLeche.Expr} {tbl : List NestCtorNf}
    {rd : ClassRead} {Ms0 : List TargetMajor} {g : ClassGen} {data : List (List ConLeche.Expr)}
    (hgen : pubGenWithData (mkFEnv env) p params rd data = some g)
    (hMs0 : Ms0.map stripM = g.cls.map stripM)
    (hsel : SelectsTable env p (p.formers.map (·.type)) Ms0 tbl)
    (hrows : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∀ e ∈ keyRows env p (p.formers.map (·.type)) (Ms0.getD c default) tbl, e.ctor = x.cv.name →
        RowRef p g rd c x x.tyN e ∧ RowMatchLiteral env p (p.formers.map (·.type)) g x e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl, e.ctor = x.cv.name ∧
      KeyMatchLiteral env p (p.formers.map (·.type)) (Ms0.getD c default) e.lvls e.ds)
    (hslot : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∃ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → x.kinds.length = x.nF) :
    ∃ yss : List (List ClassCtor),
      g.nP = p.nP ∧ g.params = params ∧ g.slots = rd.slots ∧
      g.elim = structElimLevel p.elim p.large ∧
      ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre ∧
      (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).map stripM = g.cls.map stripM ∧
      classesNfs (pureOps .verified) env p (p.formers.map (·.type)) tbl Ms0 =
        .ok (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) ∧
      classesCtors (pureOps .verified) env p (p.formers.map (·.type)) rd
        (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) 0
        (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) = .ok yss ∧
      (∀ c, Agree g (g.ctors.getD c []) (yss.getD c [])) ∧
      (yss.map List.length).sum = (g.ctors.map List.length).sum ∧
      (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).mapM
        (classFormerTy (pureOps .verified) (mkFEnv env) p.formers) = .ok g.formerTys := by
  obtain ⟨hnP, hpar, hsl, hel, -, hctrs, hfts, hpre⟩ := pubGenWithData_spec hgen
  obtain ⟨hcl, hcs⟩ := pubCtorsWith_spec hctrs
  have hMs : (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).map stripM = g.cls.map stripM := by
    rw [selectedByKey_strip, hMs0]
  have hMslen : (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).length = g.cls.length := by
    simpa using congrArg List.length hMs
  have hMA : MajorsAgree (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) g := fun t => by
    have := congrArg (fun L => L.getD t default) hMs
    simpa only [getD_strip] using this
  have hMA0 : MajorsAgree Ms0 g := fun t => by
    have := congrArg (fun L => L.getD t default) hMs0
    simpa only [getD_strip] using this
  have hnfs := classesNfs_of_select (env := env) (p := p) (formerTys := p.formers.map (·.type))
    tbl Ms0 hsel
  -- every class's constructors
  have hstage : ∀ j, j < (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).length →
      ((selectedByKey env p (p.formers.map (·.type)) tbl Ms0).getD j default).ctors =
        (g.ctors.getD (0 + j) []).map (fun x => (x.cv, x.nF)) ∧
      ∀ x ∈ g.ctors.getD (0 + j) [], ∃ y, classCtorOf (pureOps .verified) env p
        (p.formers.map (·.type)) rd (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) (0 + j) (x.cv, x.nF) = .ok y ∧
        DatumAgree g x y := by
    intro j hj
    simp only [Nat.zero_add]
    obtain ⟨halign, hx⟩ := hcs j (hMslen ▸ hj)
    have hctorsEq := (majorsAgree_fields hMA j).2.2.2.2.2.1
    refine ⟨hctorsEq.trans halign, fun x hxm => ?_⟩
    obtain ⟨-, htyD⟩ := hx x hxm
    obtain ⟨s, ihs, hs⟩ := hslot j x hxm
    have hpresent : (x.cv, x.nF) ∈ (Ms0.getD j default).ctors := by
      rw [(majorsAgree_fields hMA0 j).2.2.2.2.2.1, halign]
      exact List.mem_map_of_mem hxm
    have hne := keyRows_nonempty (env := env) (p := p) (formerTys := p.formers.map (·.type))
      (table := tbl) hpresent (hown j x hxm)
    have hfilt : ((selectedByKey env p (p.formers.map (·.type)) tbl Ms0).getD j default).nfs.filter (·.ctor == x.cv.name) =
        (keyRows env p (p.formers.map (·.type)) (Ms0.getD j default) tbl).filter (·.ctor == x.cv.name) := by
      rw [getD_selectedByKey]
    obtain ⟨e0, es, hE⟩ : ∃ e0 es, ((selectedByKey env p (p.formers.map (·.type)) tbl Ms0).getD j default).nfs.filter
        (·.ctor == x.cv.name) = e0 :: es := by
      rw [hfilt]
      cases h : (keyRows env p (p.formers.map (·.type)) (Ms0.getD j default) tbl).filter (·.ctor == x.cv.name) with
      | nil => exact absurd h hne
      | cons e0 es => exact ⟨e0, es, rfl⟩
    have hmemE : ∀ e ∈ e0 :: es,
        e ∈ keyRows env p (p.formers.map (·.type)) (Ms0.getD j default) tbl ∧ e.ctor = x.cv.name := by
      intro e he
      rw [← hE, hfilt, List.mem_filter] at he
      exact ⟨he.1, by simpa using he.2⟩
    exact classCtorOf_agreeN hE
      (fun e he => (hrows j x hxm e (hmemE e he).1 (hmemE e he).2).1) hs (hkl j x hxm) hMA htyD
      (fun e he => (hrows j x hxm e (hmemE e he).1 (hmemE e he).2).2)
  obtain ⟨yss, hyss, hylen, hag⟩ := classesCtors_ok (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) 0 hstage
  have hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []) := by
    intro c
    by_cases hc : c < (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).length
    · simpa using hag c hc
    · have h1 : g.ctors.getD c [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      have h2 : yss.getD c [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h1, h2]; exact .nil
  have hsum : (yss.map List.length).sum = (g.ctors.map List.length).sum := by
    congr 1
    apply List.ext_getElem?
    intro c
    simp only [List.getElem?_map]
    by_cases hc : c < (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).length
    · have := agree_length (hctors c)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simpa using this.symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hftC : (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).mapM (classFormerTy (pureOps .verified) (mkFEnv env) p.formers) =
      .ok g.formerTys :=
    mapM_classFormerTy _ _ (by rw [mapM_pubFormerTy_strip _ _ _ g.cls hMs]; exact hfts)
  exact ⟨yss, hnP, hpar, hsl, hel, hpre, hMs, hnfs, hyss, hctors, hsum, hftC⟩


/-! ## The actual generator's closed outputs, read at the public generated ones -/

/-- The generated constants: the stream's records with the generated types. -/
def convGs (p : BlockShape) (gtys : List ConLeche.Expr) : List ConstantVal :=
  (p.recs.zip gtys).map fun q => { q.1.cvR with type := q.2 }

/-- **The actual recursor stage's facts at the generated outputs**: the actual generator input's
prefix is computed, and the public generator's closed generated types and right-hand sides are the
actual generator's (datum independence). Nothing is identified with the stream. -/
theorem actualStage_facts_converted {Ty : Typing} {env : Env} {p : BlockShape} {rd : ClassRead}
    {g : ClassGen} {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    {gtys : List ConLeche.Expr} {gensL : List (List ConLeche.Expr)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []))
    (types : ∀ (r : Nat) rc c t, p.recs[r]? = some rc → rd.recCls[r]? = some c → gtys[r]? = some t →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some t ∧
      ConstantSyntax env { rc.cvR with type := t })
    (rules : ∀ (r : Nat) cv c gens, (convGs p gtys)[r]? = some cv → rd.recCls[r]? = some c →
      gensL[r]? = some gens →
      GeneratedRulesTyped Ty (mkFEnv env) (classFeR p g.cls (convGs p gtys) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (convGs p gtys)) cv c gens) :
    ∃ pre', (actualGen0 g Ms yss).prefixBinders = some pre' ∧
      (∀ (r : Nat) rc c t, p.recs[r]? = some rc → rd.recCls[r]? = some c → gtys[r]? = some t →
        (rc.tgt = ((actualGen0 g Ms yss).cls.getD c default).member.getD p.k ∧
          rc.rP = (actualGen0 g Ms yss).nP + (actualGen0 g Ms yss).slots.length ∧
          rc.mI = rc.rP + ((actualGen0 g Ms yss).cls.getD c default).nIdx) ∧
        classGenRecTy { actualGen0 g Ms yss with pre := pre' } c = some t) ∧
      (∀ (r : Nat) cv c gens, (convGs p gtys)[r]? = some cv → rd.recCls[r]? = some c →
        gensL[r]? = some gens →
        GeneratedRulesTyped Ty (mkFEnv env) (classFeR p Ms (convGs p gtys) rd.recCls (mkFEnv env))
          { actualGen0 g Ms yss with pre := pre' } (classRecOf rd.recCls (convGs p gtys)) cv c gens) := by
  obtain ⟨pre', hpre', hty, hrule⟩ := actualGen_closed hcls hpre hctors
  refine ⟨pre', hpre', ?_, ?_⟩
  · intro r rc c t hr hc ht
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := types r rc c t hr hc ht
    obtain ⟨hm, hn⟩ := cls_fields hcls c
    refine ⟨⟨?_, ?_, ?_⟩, hty c _ h4 h5.fvars⟩
    · show rc.tgt = (Ms.getD c default).member.getD p.k
      rw [hm]; exact h1
    · exact h2
    · show rc.mI = rc.rP + (Ms.getD c default).nIdx
      rw [hn]; exact h3
  · intro r cv c gens hcv hc hg
    obtain ⟨hl, hj⟩ := rules r cv c gens hcv hc hg
    have hfeR : classFeR p Ms (convGs p gtys) rd.recCls (mkFEnv env) =
        classFeR p g.cls (convGs p gtys) rd.recCls (mkFEnv env) := classFeR_cls _ _ _ _ _ _
    refine ⟨?_, ?_⟩
    · show (yss.getD c []).length = gens.length
      rw [← agree_length (hctors c)]; exact hl
    · intro j y gen hy hgj
      obtain ⟨x, hx⟩ : ∃ x, (g.ctors.getD c [])[j]? = some x := by
        have hjl : j < (yss.getD c []).length := (List.getElem?_eq_some_iff.mp hy).1
        rw [← agree_length (hctors c)] at hjl
        exact ⟨_, List.getElem?_eq_getElem hjl⟩
      obtain ⟨hgen, hsyn, ty, hli⟩ := hj j x gen hx hgj
      have hxy := agree_get (hctors c) hx hy
      refine ⟨hrule _ _ c j x y _ hx hy hgen hsyn.fvars, ?_, ty, ?_⟩
      · show RuleSyntax _ (classFeR p Ms _ _ _) cv (g.nP + g.slots.length + y.nF) gen
        rw [hfeR, hxy.nF]; exact hsyn
      · rw [hfeR]; exact hli

/-! ## The stage -/

set_option maxHeartbeats 2000000 in
/-- **The generated recursor stage returns the computed generated family.** The stream's recursor
constants are positively typed (`consts`); each generated type `gtys[r]` is the public generator's
(`classGenRecTy g c`), with its own guards, a positive typing at `Ty` and a positive conversion
`convB` from the stream's type; each recursor's generated right-hand sides `gensL[r]` are the
public generator's (`classGenRule`), typed at the rule-less recursors' environment that holds the
generated constants (`GeneratedRulesTyped`). The public generator is `pubGenWithData`, the selected
rows are related to its walked data (`RowRef … x.tyN`, `RowMatchLiteral`), and the table selects
(`SelectsTable`). The result is the generated family `(cvGs, selected class, gensL)`, not the
stream's. `hpins` is the proof-side run discharged from the history. -/
theorem genRecCheck_okConverted {Ty : Typing} (typed : TypingRun Ty) {F : Nat}
    (hF : F ≤ 4611686018427387904) {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List ConLeche.Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms0 : List TargetMajor}
    {block : List ConstantInfo} {g : ClassGen} {data : List (List ConLeche.Expr)}
    {gtys : List ConLeche.Expr} {gensL : List (List ConLeche.Expr)}
    (hgen : pubGenWithData (mkFEnv env) p params rd data = some g)
    (hpins : targetRecPins (m := CheckM) p block = .ok ())
    (hk : 0 < p.k)
    (hlarge : (p.large && !blockLargeElimAllowed p (nestedBit || Ms0.any (·.member.isNone))) = false)
    (hMs0 : Ms0.map stripM = g.cls.map stripM)
    (hsel : SelectsTable env p (p.formers.map (·.type)) Ms0 tbl)
    (hrows : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∀ e ∈ keyRows env p (p.formers.map (·.type)) (Ms0.getD c default) tbl, e.ctor = x.cv.name →
        RowRef p g rd c x x.tyN e ∧ RowMatchLiteral env p (p.formers.map (·.type)) g x e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl, e.ctor = x.cv.name ∧
      KeyMatchLiteral env p (p.formers.map (·.type)) (Ms0.getD c default) e.lvls e.ds)
    (hslot : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∃ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → x.kinds.length = x.nF)
    (hminor : (rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum)
    (hlen : p.recs.length = rd.recCls.length) (hlenT : p.recs.length = gtys.length)
    (hlenG : p.recs.length = gensL.length)
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, Ty env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c t, p.recs[r]? = some rc → rd.recCls[r]? = some c → gtys[r]? = some t →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some t ∧
      ConstantSyntax env { rc.cvR with type := t } ∧ (∃ u, Ty env 0 t (.sort u)) ∧
      convB env F 0 rc.cvR.type t = true)
    (rules : ∀ (r : Nat) cv c gens, (convGs p gtys)[r]? = some cv → rd.recCls[r]? = some c →
      gensL[r]? = some gens →
      GeneratedRulesTyped Ty (mkFEnv env) (classFeR p g.cls (convGs p gtys) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (convGs p gtys)) cv c gens) :
    genRecCheck (pureOps .verified) (mkFEnv env) p nestedBit params tbl rd Ms0 block =
      .ok ((((convGs p gtys).zip rd.recCls).zip gensL).map fun q =>
        (q.1.1, (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).getD q.1.2 default, q.2)) := by
  obtain ⟨yss, hnP, hpar, hsl, hel, hpre, hMs, hnfs, hyss, hctors, hsum, hftC⟩ :=
    walked_stage hgen hMs0 hsel hrows hown hslot hkl
  obtain ⟨pre', hpre', ht, hr⟩ := actualStage_facts_converted (Ty := Ty) (gensL := gensL) (gtys := gtys)
    (Ms := selectedByKey env p (p.formers.map (·.type)) tbl Ms0) hMs hpre hctors
    (fun r rc c t h1 h2 h3 => by
      obtain ⟨a, b, c', -⟩ := types r rc c t h1 h2 h3
      exact ⟨a, b, c'⟩) rules
  have hg0 : (⟨p.nP, params, selectedByKey env p (p.formers.map (·.type)) tbl Ms0, g.formerTys, rd.slots, yss,
      structElimLevel p.elim p.large, []⟩ : ClassGen) =
      actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss := by
    simp [actualGen0, hnP, hpar, hsl, hel]
  have h1 := classStreamRecs_of_typed typed p.recs consts
  have hlens : (p.recs.map (·.cvR)).length = rd.recCls.length := by simpa using hlen
  have h2 : classRecTysOk (pureOps .verified) (mkFEnv env)
      { actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss with pre := pre' }
      p.k p.recs (p.recs.map (·.cvR)) rd.recCls = .ok (convGs p gtys) := by
    refine classRecTysOk_of_conv typed (k := p.k) hF p.recs (p.recs.map (·.cvR)) rd.recCls gtys
      (by simp) hlen hlenT ?_
    intro r rc cvRi c t hr' hcv hc' ht'
    have hcv' : cvRi = rc.cvR := by
      rw [List.getElem?_map, hr'] at hcv
      simpa using hcv.symm
    subst hcv'
    obtain ⟨a, b, c'', u, d⟩ := types r rc c t hr' hc' ht'
    obtain ⟨hs, hty⟩ := ht r rc c t hr' hc' ht'
    exact ⟨hs, hty, c'', u, d⟩
  have l1 : (convGs p gtys).length = rd.recCls.length := by
    unfold convGs; rw [List.length_map, List.length_zip]; omega
  have l2 : (convGs p gtys).length = gensL.length := by
    unfold convGs; rw [List.length_map, List.length_zip]; omega
  have hr' : ∀ (r : Nat) cv c gens, (convGs p gtys)[r]? = some cv → rd.recCls[r]? = some c →
      gensL[r]? = some gens →
      GeneratedRulesTyped Ty (mkFEnv env)
        (classFeR p (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) (convGs p gtys) rd.recCls
          (mkFEnv env))
        { actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss with pre := pre' }
        (classRecOf rd.recCls (convGs p gtys)) cv c gens := hr
  have h3 : classRecsRulesOk (pureOps .verified) (mkFEnv env)
      (classFeR p (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) (convGs p gtys) rd.recCls
        (mkFEnv env))
      { actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss with pre := pre' }
      (classRecOf rd.recCls (convGs p gtys)) (convGs p gtys) rd.recCls =
      .ok ((((convGs p gtys).zip rd.recCls).zip gensL).map fun q =>
        (q.1.1, (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).getD q.1.2 default, q.2)) :=
    classRecsRulesOk_of_gen typed (convGs p gtys) rd.recCls gensL l1 l2 hr'
  have hg0' : (⟨p.nP, params, selectedByKey env p (p.formers.map (·.type)) tbl Ms0, g.formerTys, rd.slots, yss,
      structElimLevel p.elim p.large, pre'⟩ : ClassGen) =
      { actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss with pre := pre' } := by
    simp [actualGen0, hnP, hpar, hsl, hel]
  unfold genRecCheck
  simp only [hpins, h1, bind, Except.bind, hk, ↓reduceIte, hlarge, Bool.false_eq_true,
    mkFEnv_env, hnfs, hyss, hsum, hminor, beq_self_eq_true, hftC]
  rw [hg0]
  simp only [hpre', unwrapOr, pure, Except.pure]
  rw [hg0', h2]
  simp only
  exact h3

end VLean.FamilySoundness.NestedConvertedGenRec
