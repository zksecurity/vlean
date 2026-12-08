import Proof.Families.NestedLiteralGenRec
import Proof.Families.NestedUnarySelection
import Proof.Families.NestedLiteralBlock
import Proof.Families.NestedLiteralRules

/-!
# The generated recursor stage under the selection gate

`genRecCheck_ok` assumes every constructor row of a class matches it. A container instantiated at
two keys has rows of one name at both, and the class matches only its own. Here the table is only
required to satisfy `SelectsTable` (each row is a literal match or apart, `NestedUnarySelection`),
the classes carry the rows they select (`selectedByKey`), and the per-row readings (`RowP`,
`RowMatchLiteral`) are needed of the selected rows only, with a positive matching own row for every
public constructor. The stage's output is the stream's family at those classes.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSelectedGenRec
open ConLeche
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedActualGenerator
open VLean.FamilySoundness.NestedLiteralInference
open VLean.FamilySoundness.NestedLiteralMatching
open VLean.FamilySoundness.NestedLiteralGenRec
open VLean.FamilySoundness.NestedUnarySelection
open VLean.FamilySoundness.NestedLiteralCtors VLean.FamilySoundness.NestedLiteralFormers
  VLean.FamilySoundness.NestedLiteralMajors VLean.FamilySoundness.NestedLiteralStream
  VLean.FamilySoundness.NestedLiteralPass VLean.FamilySoundness.NestedLiteralFinish
  VLean.FamilySoundness.NestedLiteralBlock VLean.FamilySoundness.NestedLiteralMatching
  VLean.FamilySoundness.NestedPublicRows

open Classical in
theorem keyRows_default (env : Env) (p : BlockShape) (formerTys : List Expr) (tbl : List NestCtorNf) :
    keyRows env p formerTys (default : TargetMajor) tbl = [] := by
  have h0 : (default : TargetMajor).ctors = [] := rfl
  unfold keyRows
  simp [h0]

theorem selectedByKey_strip (env : Env) (p : BlockShape) (formerTys : List Expr)
    (tbl : List NestCtorNf) (Ms : List TargetMajor) :
    (selectedByKey env p formerTys tbl Ms).map stripM = Ms.map stripM := by
  simp [selectedByKey, List.map_map, Function.comp_def, stripM]

theorem getD_selectedByKey (env : Env) (p : BlockShape) (formerTys : List Expr)
    (tbl : List NestCtorNf) (Ms : List TargetMajor) (c : Nat) :
    (selectedByKey env p formerTys tbl Ms).getD c default =
      { Ms.getD c default with nfs := keyRows env p formerTys (Ms.getD c default) tbl } := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [selectedByKey, List.getElem?_map]
  cases Ms[c]? with
  | some M => rfl
  | none =>
    simp only [Option.getD_none, keyRows_default]
    rfl

open Classical in
/-- A class's own matching row of a present constructor is among the selected rows of that name. -/
theorem keyRows_nonempty {env : Env} {p : BlockShape} {formerTys : List Expr} {M : TargetMajor}
    {table : List NestCtorNf} {ctor : ConstantVal × Nat} (present : ctor ∈ M.ctors)
    (own : ∃ e ∈ table, e.ctor = ctor.1.name ∧ KeyMatchLiteral env p formerTys M e.lvls e.ds) :
    ((keyRows env p formerTys M table).filter (·.ctor == ctor.1.name)) ≠ [] := by
  obtain ⟨e, he, hctor, hm⟩ := own
  have member : e ∈ (keyRows env p formerTys M table).filter (·.ctor == ctor.1.name) := by
    apply List.mem_filter.mpr
    refine ⟨?_, by simp [hctor]⟩
    unfold keyRows
    apply List.mem_filter.mpr
    refine ⟨he, ?_⟩
    have any : M.ctors.any (·.1.name == e.ctor) = true :=
      List.any_eq_true.mpr ⟨ctor, present, by simp [hctor]⟩
    simp [any, hm]
  intro empty
  rw [empty] at member
  contradiction

theorem mem_keyRows {env : Env} {p : BlockShape} {formerTys : List Expr} {M : TargetMajor}
    {table : List NestCtorNf} {e : NestCtorNf} (h : e ∈ keyRows env p formerTys M table) :
    e ∈ table ∧ M.ctors.any (·.1.name == e.ctor) = true := by
  unfold keyRows at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true] at h2
  exact ⟨h1, h2.1⟩

theorem genRecCheck_ok_select {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List ConLeche.Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms0 : List TargetMajor}
    {block : List ConstantInfo} {g : ClassGen}
    (hgen : pubGen (mkFEnv env) p params rd = some g)
    (hpins : targetRecPins (m := CheckM) p block = .ok ())
    (hk : 0 < p.k)
    (hlarge : (p.large && !blockLargeElimAllowed p (nestedBit || Ms0.any (·.member.isNone))) = false)
    (hMs0 : Ms0.map stripM = g.cls.map stripM)
    (hsel : SelectsTable env p (p.formers.map (·.type)) Ms0 tbl)
    (hrows : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∀ e ∈ keyRows env p (p.formers.map (·.type)) (Ms0.getD c default) tbl, e.ctor = x.cv.name →
        RowP p g rd c x e ∧ RowMatchLiteral env p (p.formers.map (·.type)) g x e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl, e.ctor = x.cv.name ∧
      KeyMatchLiteral env p (p.formers.map (·.type)) (Ms0.getD c default) e.lvls e.ds)
    (hslot : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∃ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → x.kinds.length = x.nF)
    (hminor : (rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum)
    (hlen : p.recs.length = rd.recCls.length)
    (consts : ∀ rc ∈ p.recs, ConstantSyntax env rc.cvR ∧ ∃ u, LiteralInfer env 0 rc.cvR.type (.sort u))
    (types : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      (rc.tgt = (g.cls.getD c default).member.getD p.k ∧ rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx) ∧ classGenRecTy g c = some rc.cvR.type)
    (rules : ∀ (r : Nat) rc c, p.recs[r]? = some rc → rd.recCls[r]? = some c →
      RulesCertified (mkFEnv env) (classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls (mkFEnv env)) g
        (classRecOf rd.recCls (p.recs.map (·.cvR))) rc c) :
    genRecCheck (pureOps .verified) (mkFEnv env) p nestedBit params tbl rd Ms0 block =
      .ok ((p.recs.zip rd.recCls).map fun (rc, c) =>
        (rc.cvR, (selectedByKey env p (p.formers.map (·.type)) tbl Ms0).getD c default, rc.rules.map (·.rhs))) := by
  obtain ⟨hnP, hpar, hsl, hel, -, hctrs, hfts, hpre⟩ := pubGen_spec hgen
  obtain ⟨hcl, hcs⟩ := pubCtors_spec hctrs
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
    obtain ⟨hpub, htyD⟩ := hx x hxm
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
    exact classCtorOf_agree hpub hE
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
  obtain ⟨pre', hpre', ht, hr⟩ := actualStage_facts (Ms := selectedByKey env p (p.formers.map (·.type)) tbl Ms0) hMs hpre hctors
    consts types rules
  have hg0 : (⟨p.nP, params, selectedByKey env p (p.formers.map (·.type)) tbl Ms0, g.formerTys, rd.slots, yss,
      structElimLevel p.elim p.large, []⟩ : ClassGen) = actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss := by
    simp [actualGen0, hnP, hpar, hsl, hel]
  have h1 := classStreamRecs_of_literal p.recs consts
  have h2 := classRecTysOk_of_literal (k := p.k) (g := { actualGen0 g (selectedByKey env p (p.formers.map (·.type)) tbl Ms0) yss with
      pre := pre' }) p.recs rd.recCls hlen
    (fun r rc c hr' hc => by
      obtain ⟨hs, hty⟩ := ht r rc c hr' hc
      obtain ⟨hg, u, hu⟩ := consts rc (List.mem_of_getElem? hr')
      exact ⟨hs, hty, hg, u, hu⟩)
  have h3 := classRecsRulesOk_of_literal p.recs rd.recCls hlen hr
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


theorem selectedByKey_ctors (env : Env) (p : BlockShape) (formerTys : List Expr) (tbl : List NestCtorNf)
    (Ms : List TargetMajor) (c : Nat) :
    ((selectedByKey env p formerTys tbl Ms).getD c default).ctors = (Ms.getD c default).ctors := by
  rw [getD_selectedByKey]

set_option maxHeartbeats 2000000 in
/-- **The block tail under the selection gate**: the index sorts, the generated stage at the selected
classes, the stream comparison and the projections, from the certificate's finite readings and a
table that selects (`SelectsTable`), whose selected rows are public rows and every public
constructor has a matching row. -/
theorem tail_of_select {env : Env} {block : List ConstantInfo} {p : BlockShape}
    {s : ConLeche.Level} {params : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor}
    {g : ClassGen} {Q : List ProjTable}
    (members : p.members ≠ [])
    (indices : ∀ m ∈ p.members, ∃ tfvs trest,
      openPisAtFvars ((p.withSort s).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
        IndicesLiteral (formerEnv env p s (blockIsRec p)) (p.withSort s).nP tfvs)
    (generator : GenCert env p s params rd Ms g) (stream : StreamCert p s rd Ms)
    (projections : ∀ t ∈ Q, ProjectionLiteral (ctorEnv env p s) t)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (kinds : List (List (List NestFieldKind))) (tbl : Array NestCtorNf)
    (hsel : SelectsTable (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) Ms tbl.toList)
    (hrows : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] →
      ∀ e ∈ keyRows (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) (Ms.getD c default) tbl.toList,
        e.ctor = x.cv.name → RowP (p.withSort s) g rd c x e ∧
          RowMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) g x e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl.toList, e.ctor = x.cv.name ∧
      KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) (Ms.getD c default) e.lvls e.ds) :
    checkBlockTail (pureOps .verified) block
      ⟨formerEnv env p s (blockIsRec p), p.withSort s, kinds, params, rd, Ms, tbl⟩ Q = .ok () := by
  have idx := checkBlockIdxSorts_of_literal (env₁ := formerEnv env p s (blockIsRec p))
    (p := p.withSort s) (p.withSort s).members indices
  have hk : 0 < (p.withSort s).k := by
    have := members
    show 0 < p.members.length
    exact List.length_pos_iff.mpr this
  have hlarge : ((p.withSort s).large && !blockLargeElimAllowed (p.withSort s)
      (blockNestedBit (p.withSort s) kinds || Ms.any (·.member.isNone))) = false := by
    have hn : blockNestedBit (p.withSort s) kinds = true := by
      simp only [blockNestedBit, generator.nested, Bool.or_true]
    rw [hn]
    rcases generator.large with h | h
    · simp only [h, Bool.false_and]
    · simp only [Bool.true_or, h, Bool.not_true, Bool.and_false]
  have gen := genRecCheck_ok_select (env := ctorEnv env p s) (p := p.withSort s)
    (nestedBit := blockNestedBit (p.withSort s) kinds) (params := params) (tbl := tbl.toList)
    (rd := rd) (Ms0 := Ms) (block := block) (g := g) generator.gen pins hk hlarge
    generator.classes hsel hrows hown generator.slot generator.kinds
    generator.minors generator.records generator.consts generator.types
    generator.rules
  have hpair : ∀ (r : Nat) (rc : RecShape) (c : Nat), (p.withSort s).recs[r]? = some rc →
      rd.recCls[r]? = some c →
      (rc.cvR, (selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default, rc.rules.map (·.rhs)).2.1 =
        (selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default := fun _ _ _ _ _ => rfl
  have hK : streamKCheck (m := CheckM) (p.withSort s) (p.withSort s).recs
      ((((p.withSort s).recs).zip rd.recCls).map fun q =>
        (q.1.cvR, (selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD q.2 default, q.1.rules.map (·.rhs))) = .ok () := by
    refine streamKCheck_of_literal (pairs_zip (R := fun rc g => rc.isK = recKExpected (p.withSort s) g.2.1)
      (fun rc c => (rc.cvR, (selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default, rc.rules.map (·.rhs)))
      (p.withSort s).recs rd.recCls generator.records ?_)
    intro r rc c hr hc
    show rc.isK = recKExpected (p.withSort s) ((selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default)
    rw [getD_selectedByKey]
    exact stream.isK r rc c hr hc
  have hS : ∀ fe : FEnv, streamRecsCheck (m := CheckM) (pureOps .verified) fe (p.withSort s).recs
      ((((p.withSort s).recs).zip rd.recCls).map fun q =>
        (q.1.cvR, (selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD q.2 default, q.1.rules.map (·.rhs))) = .ok () := by
    intro fe
    refine streamRecsCheck_of_literal (pairs_zip (R := RecLiteral)
      (fun rc c => (rc.cvR, (selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default, rc.rules.map (·.rhs)))
      (p.withSort s).recs rd.recCls generator.records ?_)
    intro r rc c hr hc
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show rc.rules.map (fun r => (r.ctor, r.nfields)) =
        ((selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default).ctors.map (fun x => (x.1.name, x.2))
      rw [selectedByKey_ctors]
      exact stream.shape r rc c hr hc
    · show streamNestedOk rc.cvR.type rc.mI rc.rP
        (generatedFire ((selectedByKey (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type)) tbl.toList Ms).getD c default) rc.rP) = true
      rw [getD_selectedByKey]
      exact stream.major r rc c hr hc
    · refine pairs_map (R := RuleLiteral rc.rP) (fun r => r.rhs) rc.rules (fun r hr' => ⟨rfl, ?_⟩)
      exact stream.binders rc (List.mem_of_getElem? hr) r hr'
  have hT : checkBlockTables (m := CheckM) (ctorEnv env p s) Q = .ok () :=
    tables_of_literal Q projections
  unfold checkBlockTail
  simp only [idx, bind, Except.bind, pure, Except.pure]
  change (do
    let out ← genRecCheck (pureOps .verified) (mkFEnv (ctorEnv env p s)) (p.withSort s)
      (blockNestedBit (p.withSort s) kinds) params tbl.toList rd Ms block
    streamKCheck (m := CheckM) (p.withSort s) (p.withSort s).recs out
    streamRecsCheck (pureOps .verified) (mkFEnv (consBlockRecsT (p.withSort s) 0 out (ctorEnv env p s)))
      (p.withSort s).recs out
    checkBlockTables (ctorEnv env p s) Q) = _
  rw [gen]
  simp only [bind, Except.bind, hK, hS, hT, pure, Except.pure]


end VLean.FamilySoundness.NestedSelectedGenRec
