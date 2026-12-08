import Proof.Families.NestedActualGenerator
import Proof.Families.NestedLiteralRules

/-!
# The generated recursor stage, from finite public certificates

`genRecCheck_ok` runs the actual `genRecCheck` (`pureOps .verified`) to its
end: the stream's recursor family, at the selected classes. Its inputs are
the public generator input `pubGen` and finite readings of the public block,
the classes and the positivity table, plus one explicit proof-side run, the
recursor records' pins (`targetRecPins`), to be discharged from the history's
names. No input is a run of a recursor stage or of the checker.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralGenRec
open ConLeche
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedPublicRows
open VLean.FamilySoundness.NestedActualGenerator
open VLean.FamilySoundness.NestedLiteralInference
open VLean.FamilySoundness.NestedLiteralMatching

/-! ## The public generator input, read back -/

theorem option_mapM_spec {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (out : List β), L.mapM f = some out →
      out.length = L.length ∧ ∀ (i : Nat) a, L[i]? = some a → ∃ b, out[i]? = some b ∧ f a = some b
  | [], out, h => by simp at h; subst h; simp
  | a :: L, out, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind] at h
    cases hfa : f a <;> rw [hfa] at h <;> simp at h
    rename_i b
    cases hL : L.mapM f <;> rw [hL] at h <;> simp at h
    rename_i bs
    subst h
    obtain ⟨hl, hi⟩ := option_mapM_spec f L bs hL
    refine ⟨by simp [hl], fun i a' ha => ?_⟩
    cases i with
    | zero => simp at ha; subst ha; exact ⟨b, rfl, hfa⟩
    | succ i => simpa using hi i a' (by simpa using ha)

theorem pubGen_spec {fe : FEnv} {p : BlockShape} {params : List ConLeche.Expr} {rd : ClassRead}
    {g : ClassGen} (h : pubGen fe p params rd = some g) :
    g.nP = p.nP ∧ g.params = params ∧ g.slots = rd.slots ∧
      g.elim = structElimLevel p.elim p.large ∧
      pubMajors fe p params rd = some g.cls ∧ pubCtors p rd g.cls = some g.ctors ∧
      g.cls.mapM (pubFormerTy fe p) = some g.formerTys ∧
      ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre := by
  unfold pubGen at h
  simp only [bind, Option.bind] at h
  cases h1 : pubMajors fe p params rd <;> rw [h1] at h <;> simp at h
  rename_i Ms
  cases h2 : pubCtors p rd Ms <;> rw [h2] at h <;> simp at h
  rename_i cs
  cases h3 : Ms.mapM (pubFormerTy fe p) <;> rw [h3] at h <;> simp at h
  rename_i fts
  cases h4 : ClassGen.prefixBinders ⟨p.nP, params, Ms, fts, rd.slots, cs,
    structElimLevel p.elim p.large, []⟩ <;> rw [h4] at h <;> simp at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, h2, h3, h4⟩

theorem pubCtor_spec {p : BlockShape} {rd : ClassRead} {M : TargetMajor} {c : Nat}
    {ctor : ConstantVal × Nat} {x : ClassCtor} (h : pubCtor p rd M c ctor = some x) :
    x.cv = ctor.1 ∧ x.nF = ctor.2 ∧ x.tyN = x.tyD ∧
      instPisWith M.ds (targetCtorAt M ctor.1) = some x.tyD := by
  unfold pubCtor at h
  simp only [bind] at h
  obtain ⟨tyD, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ks, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl, h1⟩

/-- The public constructors of every class, read back: aligned with the class's
constructor list, each its own literal specialization. -/
theorem pubCtors_spec {p : BlockShape} {rd : ClassRead} {Ms : List TargetMajor}
    {cs : List (List ClassCtor)} (h : pubCtors p rd Ms = some cs) :
    cs.length = Ms.length ∧ ∀ c, c < Ms.length →
      (Ms.getD c default).ctors = (cs.getD c []).map (fun x => (x.cv, x.nF)) ∧
      ∀ x ∈ cs.getD c [], x.tyN = x.tyD ∧
        instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) x.cv) = some x.tyD := by
  obtain ⟨hl, hi⟩ := option_mapM_spec _ _ _ h
  refine ⟨by simpa using hl, fun c hc => ?_⟩
  obtain ⟨xs, hxs, hf⟩ := hi c c (by simp [hc])
  have hcs : cs.getD c [] = xs := by rw [List.getD_eq_getElem?_getD, hxs]; rfl
  rw [hcs]
  obtain ⟨hl', hi'⟩ := option_mapM_spec _ _ _ hf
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
      obtain ⟨x, hx, hpx⟩ := hi' j ctor hj
      obtain ⟨h1, h2, -, -⟩ := pubCtor_spec hpx
      rw [hx]
      simp [h1, h2]
  · obtain ⟨j, hj⟩ := List.getElem_of_mem hx
    obtain ⟨ctor, hctor⟩ : ∃ ctor, (Ms.getD c default).ctors[j]? = some ctor := by
      have : j < (Ms.getD c default).ctors.length := by rw [← hl']; exact hj.1
      exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨y, hy, hpy⟩ := hi' j ctor hctor
    rw [List.getElem?_eq_getElem hj.1, hj.2] at hy
    simp only [Option.some.injEq] at hy
    subst hy
    obtain ⟨h1, -, h3, h4⟩ := pubCtor_spec hpy
    rw [h1]; exact ⟨h3, h4⟩

/-! ## Former types -/

theorem classFormerTy_of_pub {fe : FEnv} {p : BlockShape} {M : TargetMajor} {T : ConLeche.Expr}
    (h : pubFormerTy fe p M = some T) :
    classFormerTy (pureOps .verified) fe p.formers M = .ok T := by
  unfold pubFormerTy at h
  unfold classFormerTy
  cases hm : M.member with
  | some t => rw [hm] at h; simp at h; simp [h, pure, Except.pure]
  | none =>
    rw [hm] at h
    simp only [pubOutsideFormer] at h
    split at h
    · rename_i cv caps hfind
      rw [hfind]
      split at h
      · simp at h
      · rename_i hd
        simp only [Option.map_some, Option.some.injEq] at h
        simp [familyTelescope, hd, h, bind, Except.bind, pure, Except.pure]
    · simp at h

theorem mapM_classFormerTy {fe : FEnv} {p : BlockShape} :
    ∀ (Ms : List TargetMajor) (Ts : List ConLeche.Expr), Ms.mapM (pubFormerTy fe p) = some Ts →
      Ms.mapM (classFormerTy (pureOps .verified) fe p.formers) = .ok Ts
  | [], Ts, h => by simp at h; subst h; rfl
  | M :: Ms, Ts, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind] at h
    cases h1 : pubFormerTy fe p M <;> rw [h1] at h <;> simp at h
    rename_i T
    cases h2 : Ms.mapM (pubFormerTy fe p) <;> rw [h2] at h <;> simp at h
    subst h
    rw [List.mapM_cons, classFormerTy_of_pub h1, mapM_classFormerTy Ms _ h2]
    rfl

theorem pubFormerTy_strip (fe : FEnv) (p : BlockShape) (M : TargetMajor) :
    pubFormerTy fe p (stripM M) = pubFormerTy fe p M := rfl

theorem mapM_pubFormerTy_strip (fe : FEnv) (p : BlockShape) :
    ∀ (L L' : List TargetMajor), L.map stripM = L'.map stripM →
      L.mapM (pubFormerTy fe p) = L'.mapM (pubFormerTy fe p)
  | [], [], _ => rfl
  | M :: L, M' :: L', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.mapM_cons, List.mapM_cons, ← pubFormerTy_strip fe p M, h.1, pubFormerTy_strip,
      mapM_pubFormerTy_strip fe p L L' h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## The selected classes -/

theorem selected_strip (tbl : List NestCtorNf) (Ms : List TargetMajor) :
    (selectedClasses tbl Ms).map stripM = Ms.map stripM := by
  simp [selectedClasses, List.map_map, Function.comp_def, stripM]

theorem getD_selected (tbl : List NestCtorNf) (Ms : List TargetMajor) (c : Nat) :
    (selectedClasses tbl Ms).getD c default =
      { Ms.getD c default with nfs := selectedRows (Ms.getD c default) tbl } := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp only [selectedClasses, List.getElem?_map]
  cases Ms[c]? with
  | some M => rfl
  | none =>
    have h0 : (default : TargetMajor).ctors = [] := rfl
    simp only [Option.getD_none, selectedRows, h0, List.any_nil]
    have hf : List.filter (fun (_ : NestCtorNf) => false) tbl = [] := by simp
    rw [hf]
    rfl

/-! ## The stage -/

/-- **The generated recursor stage accepts the stream's family**, run at the
verified pure checker's operations, from finite public certificates. Inputs:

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
theorem genRecCheck_ok {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List ConLeche.Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms0 : List TargetMajor}
    {block : List ConstantInfo} {g : ClassGen}
    (hgen : pubGen (mkFEnv env) p params rd = some g)
    (hpins : targetRecPins (m := CheckM) p block = .ok ())
    (hk : 0 < p.k)
    (hlarge : (p.large && !blockLargeElimAllowed p (nestedBit || Ms0.any (·.member.isNone))) = false)
    (hMs0 : Ms0.map stripM = g.cls.map stripM)
    (hmatch : MatchesTable env p (p.formers.map (·.type)) Ms0 tbl)
    (hrows : ∀ e ∈ tbl, ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
      RowP p g rd c x e ∧ RowMatchLiteral env p (p.formers.map (·.type)) g x e)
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
  obtain ⟨hnP, hpar, hsl, hel, -, hctrs, hfts, hpre⟩ := pubGen_spec hgen
  obtain ⟨hcl, hcs⟩ := pubCtors_spec hctrs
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
    obtain ⟨hpub, htyD⟩ := hx x hxm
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
    exact classCtorOf_agree hpub hE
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

end VLean.FamilySoundness.NestedLiteralGenRec
