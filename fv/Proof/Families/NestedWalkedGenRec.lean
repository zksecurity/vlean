import Proof.Families.NestedLiteralGenRec
import Proof.Families.NestedWalkedGenerator
import Proof.Families.NestedLiteralRules

/-!
# The generated recursor stage over a walked datum

`NestedLiteralGenRec.genRecCheck_ok` runs the actual `genRecCheck` at the public generator input
`pubGen`, whose walked telescope is the class's own specialization. `genRecCheck_okWalked` is the
same stage at `pubGenWithData`, whose walked datum per class and constructor is a finite input: the
rows of the selected table are related to THAT datum (`RowRef … x.tyN`), the declared specialization
is read separately, and nothing equates the two. The datum is not a checker acceptance: it is
whatever finite telescope the rows are certified against (for instance the first row of each
constructor, `walkedData`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedWalkedGenRec
open ConLeche
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedActualGenerator
open VLean.FamilySoundness.NestedLiteralInference
open VLean.FamilySoundness.NestedLiteralMatching
open VLean.FamilySoundness.NestedLiteralGenRec
open VLean.FamilySoundness.NestedWalkedGenerator

/-! ## The generator input over data, read back -/

theorem pubGenWithData_spec {fe : FEnv} {p : BlockShape} {params : List ConLeche.Expr}
    {rd : ClassRead} {data : List (List ConLeche.Expr)} {g : ClassGen}
    (h : pubGenWithData fe p params rd data = some g) :
    g.nP = p.nP ∧ g.params = params ∧ g.slots = rd.slots ∧
      g.elim = structElimLevel p.elim p.large ∧
      pubMajors fe p params rd = some g.cls ∧ pubCtorsWith p rd g.cls data = some g.ctors ∧
      g.cls.mapM (pubFormerTy fe p) = some g.formerTys ∧
      ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre := by
  unfold pubGenWithData at h
  simp only [bind, Option.bind] at h
  cases h1 : pubMajors fe p params rd <;> rw [h1] at h <;> simp at h
  rename_i Ms
  cases h2 : pubCtorsWith p rd Ms data <;> rw [h2] at h <;> simp at h
  rename_i cs
  cases h3 : Ms.mapM (pubFormerTy fe p) <;> rw [h3] at h <;> simp at h
  rename_i fts
  cases h4 : ClassGen.prefixBinders ⟨p.nP, params, Ms, fts, rd.slots, cs,
    structElimLevel p.elim p.large, []⟩ <;> rw [h4] at h <;> simp at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, h2, h3, h4⟩

/-- **The public constructors over data, read back**: aligned with the class's constructor list;
each carries the declared specialization and one of the class's data as its walked telescope. -/
theorem pubCtorsWith_spec {p : BlockShape} {rd : ClassRead} {Ms : List TargetMajor}
    {data : List (List ConLeche.Expr)} {cs : List (List ClassCtor)}
    (h : pubCtorsWith p rd Ms data = some cs) :
    cs.length = Ms.length ∧ ∀ c, c < Ms.length →
      (Ms.getD c default).ctors = (cs.getD c []).map (fun x => (x.cv, x.nF)) ∧
      ∀ x ∈ cs.getD c [], x.tyN ∈ data.getD c [] ∧
        instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) x.cv) = some x.tyD := by
  obtain ⟨hl, hi⟩ := option_mapM_spec _ _ _ h
  refine ⟨by simpa using hl, fun c hc => ?_⟩
  obtain ⟨xs, hxs, hf⟩ := hi c c (by simp [hc])
  have hcs : cs.getD c [] = xs := by rw [List.getD_eq_getElem?_getD, hxs]; rfl
  rw [hcs]
  simp only [bind, Option.bind] at hf
  by_cases hlen : (data.getD c []).length = (Ms.getD c default).ctors.length
  · rw [if_pos hlen] at hf
    obtain ⟨hl', hi'⟩ := option_mapM_spec _ _ _ hf
    have hzl : ((Ms.getD c default).ctors.zip (data.getD c [])).length =
        (Ms.getD c default).ctors.length := by
      rw [List.length_zip]; omega
    have hxl : xs.length = (Ms.getD c default).ctors.length := by rw [hl', hzl]
    have hmem : ∀ (j : Nat) (ctor : ConstantVal × Nat), (Ms.getD c default).ctors[j]? = some ctor →
        ∃ y : ClassCtor, (xs : List ClassCtor)[j]? = some y ∧ y.cv = ctor.1 ∧ y.nF = ctor.2 ∧ y.tyN ∈ data.getD c [] ∧
          instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) ctor.1) =
            some y.tyD := by
      intro j ctor hj
      have hjl : j < (Ms.getD c default).ctors.length := (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨d, hd⟩ : ∃ d, (data.getD c [])[j]? = some d :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hz : ((Ms.getD c default).ctors.zip (data.getD c []))[j]? = some (ctor, d) :=
        List.getElem?_zip_eq_some.mpr ⟨hj, hd⟩
      obtain ⟨y, hy, hpy⟩ := hi' j (ctor, d) hz
      obtain ⟨h1, h2, h3, h4, -⟩ := pubCtorWith_spec hpy
      exact ⟨y, hy, h1, h2, by rw [h3]; exact List.mem_of_getElem? hd, h4⟩
    refine ⟨?_, fun x hx => ?_⟩
    · apply List.ext_getElem?
      intro j
      rw [List.getElem?_map]
      cases hj : (Ms.getD c default).ctors[j]? with
      | none =>
        have : xs[j]? = none := by
          rw [List.getElem?_eq_none_iff] at hj ⊢; omega
        rw [this]; rfl
      | some ctor =>
        obtain ⟨y, hy, h1, h2, -, -⟩ := hmem j ctor hj
        rw [hy]
        simp [h1, h2]
    · obtain ⟨j, hj⟩ := List.getElem_of_mem hx
      obtain ⟨ctor, hctor⟩ : ∃ ctor, (Ms.getD c default).ctors[j]? = some ctor :=
        ⟨_, List.getElem?_eq_getElem (by have := hj.1; omega)⟩
      obtain ⟨y, hy, h1, -, h3, h4⟩ := hmem j ctor hctor
      rw [List.getElem?_eq_getElem hj.1, hj.2] at hy
      simp only [Option.some.injEq] at hy
      subst hy
      rw [h1]
      exact ⟨h3, h4⟩
  · rw [if_neg hlen] at hf
    simp at hf

/-! ## The stage -/

/-- **The generated recursor stage accepts the stream's family at the generator over walked data**,
run at the verified pure checker's operations, from finite public certificates. As `genRecCheck_ok`,
with the rows related to the walked datum of each constructor (`RowRef p g rd c x x.tyN e`) in place
of `RowP`. Inputs:

* the public generator input `g = pubGen` and its gate facts at `g`
  (constant guards and literal typing, shapes and generated types, certified
  rules), as in `genStageTail_actual`;
* the explicit proof-side run `targetRecPins` (the records' pins, from the history's names);
* the elimination guards (pure);
* the classes equal to the public ones but for their rows, and the table: every
  constructor row matches its class literally (`MatchesTable`), every row of a public
  constructor is a public row with literal leaf matches (`RowP`, `RowMatchLiteral`), and
  every public constructor has a row;
* the pure readings of the minor slots, the field kinds' count and the minor count. -/
theorem genRecCheck_okWalked {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List ConLeche.Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms0 : List TargetMajor}
    {block : List ConstantInfo} {g : ClassGen} {data : List (List ConLeche.Expr)}
    (hgen : pubGenWithData (mkFEnv env) p params rd data = some g)
    (hpins : targetRecPins (m := CheckM) p block = .ok ())
    (hk : 0 < p.k)
    (hlarge : (p.large && !blockLargeElimAllowed p (nestedBit || Ms0.any (·.member.isNone))) = false)
    (hMs0 : Ms0.map stripM = g.cls.map stripM)
    (hmatch : MatchesTable env p (p.formers.map (·.type)) Ms0 tbl)
    (hrows : ∀ e ∈ tbl, ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
      RowRef p g rd c x x.tyN e ∧ RowMatchLiteral env p (p.formers.map (·.type)) g x e)
    (hown : ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ tbl, e.ctor = x.cv.name)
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
        (rc.cvR, (selectedClasses tbl Ms0).getD c default, rc.rules.map (·.rhs))) := by
  obtain ⟨hnP, hpar, hsl, hel, -, hctrs, hfts, hpre⟩ := pubGenWithData_spec hgen
  obtain ⟨hcl, hcs⟩ := pubCtorsWith_spec hctrs
  have hMs : (selectedClasses tbl Ms0).map stripM = g.cls.map stripM := by
    rw [selected_strip, hMs0]
  have hMslen : (selectedClasses tbl Ms0).length = g.cls.length := by
    simpa using congrArg List.length hMs
  have hMA : MajorsAgree (selectedClasses tbl Ms0) g := fun t => by
    have := congrArg (fun L => L.getD t default) hMs
    simpa only [getD_strip] using this
  have hMA0 : MajorsAgree Ms0 g := fun t => by
    have := congrArg (fun L => L.getD t default) hMs0
    simpa only [getD_strip] using this
  have hnfs := classesNfs_of_literal (env := env) (p := p) (formerTys := p.formers.map (·.type))
    tbl Ms0 hmatch
  -- every class's constructors
  have hstage : ∀ j, j < (selectedClasses tbl Ms0).length →
      ((selectedClasses tbl Ms0).getD j default).ctors =
        (g.ctors.getD (0 + j) []).map (fun x => (x.cv, x.nF)) ∧
      ∀ x ∈ g.ctors.getD (0 + j) [], ∃ y, classCtorOf (pureOps .verified) env p
        (p.formers.map (·.type)) rd (selectedClasses tbl Ms0) (0 + j) (x.cv, x.nF) = .ok y ∧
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
    have hne := ctorRows_nonempty (table := tbl) hpresent (by
      obtain ⟨e, he, hc⟩ := hown j x hxm; exact ⟨e, he, hc⟩)
    have hfilt : ((selectedClasses tbl Ms0).getD j default).nfs.filter (·.ctor == x.cv.name) =
        (selectedRows (Ms0.getD j default) tbl).filter (·.ctor == x.cv.name) := by
      rw [getD_selected]
    obtain ⟨e0, es, hE⟩ : ∃ e0 es, ((selectedClasses tbl Ms0).getD j default).nfs.filter
        (·.ctor == x.cv.name) = e0 :: es := by
      rw [hfilt]
      cases h : (selectedRows (Ms0.getD j default) tbl).filter (·.ctor == x.cv.name) with
      | nil => exact absurd h hne
      | cons e0 es => exact ⟨e0, es, rfl⟩
    have hmemE : ∀ e ∈ e0 :: es, e ∈ tbl ∧ e.ctor = x.cv.name := by
      intro e he
      rw [← hE, hfilt, List.mem_filter, selectedRows_mem] at he
      exact ⟨he.1.1, by simpa using he.2⟩
    exact classCtorOf_agreeN hE
      (fun e he => (hrows e (hmemE e he).1 j x hxm (hmemE e he).2).1) hs (hkl j x hxm) hMA htyD
      (fun e he => (hrows e (hmemE e he).1 j x hxm (hmemE e he).2).2)
  obtain ⟨yss, hyss, hylen, hag⟩ := classesCtors_ok (selectedClasses tbl Ms0) 0 hstage
  have hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c []) := by
    intro c
    by_cases hc : c < (selectedClasses tbl Ms0).length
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
    by_cases hc : c < (selectedClasses tbl Ms0).length
    · have := agree_length (hctors c)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simpa using this.symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hftC : (selectedClasses tbl Ms0).mapM (classFormerTy (pureOps .verified) (mkFEnv env) p.formers) =
      .ok g.formerTys :=
    mapM_classFormerTy _ _ (by rw [mapM_pubFormerTy_strip _ _ _ g.cls hMs]; exact hfts)
  obtain ⟨pre', hpre', ht, hr⟩ := actualStage_facts (Ms := selectedClasses tbl Ms0) hMs hpre hctors
    consts types rules
  have hg0 : (⟨p.nP, params, selectedClasses tbl Ms0, g.formerTys, rd.slots, yss,
      structElimLevel p.elim p.large, []⟩ : ClassGen) = actualGen0 g (selectedClasses tbl Ms0) yss := by
    simp [actualGen0, hnP, hpar, hsl, hel]
  have h1 := classStreamRecs_of_literal p.recs consts
  have h2 := classRecTysOk_of_literal (k := p.k) (g := { actualGen0 g (selectedClasses tbl Ms0) yss with
      pre := pre' }) p.recs rd.recCls hlen
    (fun r rc c hr' hc => by
      obtain ⟨hs, hty⟩ := ht r rc c hr' hc
      obtain ⟨hg, u, hu⟩ := consts rc (List.mem_of_getElem? hr')
      exact ⟨hs, hty, hg, u, hu⟩)
  have h3 := classRecsRulesOk_of_literal p.recs rd.recCls hlen hr
  have hg0' : (⟨p.nP, params, selectedClasses tbl Ms0, g.formerTys, rd.slots, yss,
      structElimLevel p.elim p.large, pre'⟩ : ClassGen) =
      { actualGen0 g (selectedClasses tbl Ms0) yss with pre := pre' } := by
    simp [actualGen0, hnP, hpar, hsl, hel]
  unfold genRecCheck
  simp only [hpins, h1, bind, Except.bind, hk, ↓reduceIte, hlarge, Bool.false_eq_true,
    mkFEnv_env, hnfs, hyss, hsum, hminor, beq_self_eq_true, hftC]
  rw [hg0]
  simp only [hpre', unwrapOr, pure, Except.pure]
  rw [hg0', h2]
  simp only
  exact h3

end VLean.FamilySoundness.NestedWalkedGenRec
