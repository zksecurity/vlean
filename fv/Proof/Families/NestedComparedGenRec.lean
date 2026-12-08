import Proof.Families.NestedConvertedGenRec

/-!
# The generated recursor stage up to an arbitrary positive comparison

`NestedConvertedRecTypes` and `NestedConvertedGenRec` relate the stream's recursor type to the generated
one by the finite certificate `convB`. Here the relation is any comparison `cmp : Cmp` that is sound for
`isDefEqCore .verified` (`CmpSound`, a proof-side interface like `TypingRun`): the generated type, its
guards and its typing are as before, and the stream's type is `cmp`-related to it at depth zero.

* `classRecTyOk_of_compare`, `classRecTysOk_of_compare`: the recursor types stage;
* `genRecCheck_okCompared`: the whole `genRecCheck`, the computed generated family, with `walked_stage`
  and `actualStage_facts_converted` reused unchanged (they ignore the conversion field).

The comparison is lowered to the actual checker elsewhere (`RunCmp` through the proved public
comparison); no accepted-run field is exposed here.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedComparedGenRec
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
open VLean.FamilySoundness.NestedRelaxedInference (Cmp CmpSound)
open VLean.FamilySoundness.NestedConvertedStream VLean.FamilySoundness.NestedConvertedGenRec

/-! ## The recursor types -/

/-- **One recursor's generated type, accepted** with the stream's type related to it by a positive
conversion certificate. The generated constant `{ rc.cvR with type := gty }` has its own guards and a
typing `Ty` as a sort. -/
theorem classRecTyOk_of_compare {Ty : Typing} (typed : TypingRun Ty) {cmp : Cmp}
    (sound : CmpSound .verified cmp) {env : Env} {g : ClassGen} {k : Nat}
    {rc : RecShape} {c : Nat} {cvRi : ConstantVal} {gty : ConLeche.Expr} {u : ConLeche.Level}
    (shape : rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
      rc.mI = rc.rP + (g.cls.getD c default).nIdx)
    (ty : classGenRecTy g c = some gty)
    (guards : ConstantSyntax env { rc.cvR with type := gty })
    (typing : Ty env 0 gty (.sort u))
    (compare : cmp env 0 cvRi.type gty) :
    classRecTyOk (pureOps .verified) (mkFEnv env) g k rc cvRi c = .ok { rc.cvR with type := gty } := by
  obtain ⟨htgt, hrP, hmI⟩ := shape
  have hconst := classConstOk_of_typed typed guards typing
  have hdefeq : (pureOps .verified).isDefEq (mkFEnv env).env 0 cvRi.type gty = .ok true :=
    sound env 0 _ _ compare false
  simp only [classRecTyOk, htgt, hrP, hmI, ty, unwrapOr, classRecTyCheck, beq_self_eq_true,
    Bool.and_self, ite_true, pure_bind, hconst, hdefeq]
  rfl


/-- **Every recursor's generated type, accepted** with a conversion certificate per recursor: the
output is the generated constants, the stream's records with the generated types. -/
theorem classRecTysOk_of_compare {Ty : Typing} (typed : TypingRun Ty) {cmp : Cmp}
    (sound : CmpSound .verified cmp) {env : Env} {g : ClassGen} {k : Nat} :
    ∀ (rcs : List RecShape) (cvs : List ConstantVal) (cs : List Nat) (gtys : List ConLeche.Expr),
    rcs.length = cvs.length → rcs.length = cs.length → rcs.length = gtys.length →
    (∀ (r : Nat) rc cvRi c t, rcs[r]? = some rc → cvs[r]? = some cvRi → cs[r]? = some c →
      gtys[r]? = some t →
      (rc.tgt = (g.cls.getD c default).member.getD k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧
      classGenRecTy g c = some t ∧ ConstantSyntax env { rc.cvR with type := t } ∧
      (∃ u, Ty env 0 t (.sort u)) ∧ cmp env 0 cvRi.type t) →
    classRecTysOk (pureOps .verified) (mkFEnv env) g k rcs cvs cs =
      .ok ((rcs.zip gtys).map fun q => { q.1.cvR with type := q.2 })
  | [], [], [], [], _, _, _, _ => by simp [classRecTysOk, pure, Except.pure]
  | rc :: rcs, cvRi :: cvs, c :: cs, t :: gtys, h1, h2, h3, h => by
    obtain ⟨hs, hty, hg, ⟨u, hu⟩, hc⟩ := h 0 rc cvRi c t rfl rfl rfl rfl
    have hhead := classRecTyOk_of_compare typed sound hs hty hg hu hc
    have htail := classRecTysOk_of_compare typed sound (k := k) rcs cvs cs gtys (by simpa using h1)
      (by simpa using h2) (by simpa using h3)
      (fun r rc' cv' c' t' a b c'' d => h (r + 1) rc' cv' c' t' (by simpa using a) (by simpa using b)
        (by simpa using c'') (by simpa using d))
    simp [classRecTysOk, hhead, htail, bind, Except.bind, pure, Except.pure]
  | [], [], [], _ :: _, _, _, h3, _ => by simp at h3
  | [], [], _ :: _, _, _, h2, _, _ => by simp at h2
  | [], _ :: _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3



/-! ## The stage -/

set_option maxHeartbeats 2000000 in
/-- **The generated recursor stage returns the computed generated family.** The stream's recursor
constants are positively typed (`consts`); each generated type `gtys[r]` is the public generator's
(`classGenRecTy g c`), with its own guards, a positive typing at `Ty` and a positive conversion
comparison `cmp` from the stream's type (a positive proof-side interface sound for `isDefEqCore .verified`, never a checker verdict); each recursor's generated right-hand sides `gensL[r]` are the
public generator's (`classGenRule`), typed at the rule-less recursors' environment that holds the
generated constants (`GeneratedRulesTyped`). The public generator is `pubGenWithData`, the selected
rows are related to its walked data (`RowRef … x.tyN`, `RowMatchLiteral`), and the table selects
(`SelectsTable`). The result is the generated family `(cvGs, selected class, gensL)`, not the
stream's. `hpins` is the proof-side run discharged from the history. -/
theorem genRecCheck_okCompared {Ty : Typing} (typed : TypingRun Ty) {cmp : Cmp}
    (sound : CmpSound .verified cmp) {env : Env} {p : BlockShape} {nestedBit : Bool}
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
      cmp env 0 rc.cvR.type t)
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
    refine classRecTysOk_of_compare typed sound (k := p.k) p.recs (p.recs.map (·.cvR)) rd.recCls gtys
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

end VLean.FamilySoundness.NestedComparedGenRec
