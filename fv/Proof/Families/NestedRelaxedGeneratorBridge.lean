import Proof.Families.NestedRelaxedBundleAgreements
import Proof.Families.NestedComparedBlock
import Proof.Families.NestedWalkedGeneratorRename
import Proof.Families.NestedPublicIota

/-!
# The relaxed certificate's generator readings, renamed to the compared generator certificate

`NestedComparedBlock.GenCertCompared` is the finite certificate of the generated stage at the target
environment, over the target's block shape, parameters, class reading, walked data, classes, generator,
computed generated types and rules. The relaxed certificate states these readings over the raw public
shape. This module carries them along a global injective renaming `r` fixing the anonymous name,
the target shape being the renamed public shape `renameBlockShape r (shape p w.sort)` (which is
`shapeAt (HN xs base) p w.sort`).

The source's own generator `w.gen`, read by `pubGenWithData (mkFEnv src.environment)`, is renamed and
not identified with anything of the stream: the computed generated types and rules are the renamed
`w.gtys` and `w.gens`.

* the pure readings (`nested`, `large`, `classes`, `slot`, `kinds`, `minors`, `records`) are
  `*_rename` lemmas of the shape, the classes and the reading;
* `gen` is `pubGenWithData_rename` from the structural lookups of the source and target environments
  (`FamilyLookups`, `ConstructorsResolve`, `QuotAvoid`), a theorem-side callback;
* `compared`, `consts`, `types` and `rules` are the leaf agreements of the constructor and generated
  bundles and the constant guards (`NestedRelaxedConstantGuards`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedGeneratorBridge
open ConLeche VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedPublicRowsRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedConvertedGenRec

/-! ## The pure readings -/

section Pure
variable (c : Name → Name)

theorem recs_length_rename (sh : BlockShape) :
    (renameBlockShape c sh).recs.length = sh.recs.length := by simp [renameBlockShape]

theorem numCtorsOf_rename : ∀ ms : List MemberShape,
    numCtorsOf (ms.map (renameMemberShape c)) = numCtorsOf ms
  | [] => rfl
  | m :: ms => by
    simp only [List.map_cons, numCtorsOf, renameMemberShape, List.length_map]
    rw [numCtorsOf_rename ms]

theorem numCtors_rename (sh : BlockShape) : (renameBlockShape c sh).numCtors = sh.numCtors := by
  unfold BlockShape.numCtors renameBlockShape
  exact numCtorsOf_rename c sh.members

theorem nested_rename (sh : BlockShape)
    (h : sh.recs.any (fun rc => !(rc.tgt < sh.k)) = true) :
    (renameBlockShape c sh).recs.any (fun rc => !(rc.tgt < (renameBlockShape c sh).k)) = true := by
  simp only [renameBlockShape_k c sh]
  simp only [renameBlockShape, renameRecShape, List.any_map, Function.comp_def]
  exact h

theorem largeAllowed_rename (sh : BlockShape)
    (h : sh.large = false ∨ blockLargeElimAllowed sh true = true) :
    (renameBlockShape c sh).large = false ∨ blockLargeElimAllowed (renameBlockShape c sh) true = true := by
  rcases h with h | h
  · exact Or.inl (by simpa [renameBlockShape] using h)
  · right
    have hk : (renameBlockShape c sh).k = sh.k := renameBlockShape_k c sh
    simpa [blockLargeElimAllowed, hk, numCtors_rename c sh, renameBlockShape] using h

theorem stripM_rename (M : TargetMajor) :
    stripM (renameTargetMajor c id M) = renameTargetMajor c id (stripM M) := by
  simp [stripM, renameTargetMajor]

theorem classes_agree_rename (Ms : List TargetMajor) (g : ClassGen)
    (h : Ms.map stripM = g.cls.map stripM) :
    (Ms.map (renameTargetMajor c id)).map stripM = (renameClassGen c id g).cls.map stripM := by
  have : ∀ (L : List TargetMajor), (L.map (renameTargetMajor c id)).map stripM =
      (L.map stripM).map (renameTargetMajor c id) := by
    intro L
    induction L with
    | nil => rfl
    | cons M L ih => simp [List.map_cons, stripM_rename, ih]
  rw [this Ms]
  show _ = (g.cls.map (renameTargetMajor c id)).map stripM
  rw [this g.cls, h]

theorem isMinor_rename (sl : ClassSlot) : (renameClassSlot c id sl).isMinor = sl.isMinor := by
  cases sl <;> rfl

theorem minors_rename (rd : ClassRead) (g : ClassGen)
    (h : (rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum) :
    ((renameClassRead c rd).slots.filter ClassSlot.isMinor).length =
      ((renameClassGen c id g).ctors.map List.length).sum := by
  have e1 : (renameClassRead c rd).slots.filter ClassSlot.isMinor =
      (rd.slots.filter ClassSlot.isMinor).map (renameClassSlot c id) := by
    simp only [renameClassRead]
    induction rd.slots with
    | nil => rfl
    | cons sl l ih =>
      by_cases hm : sl.isMinor = true
      · simp [List.filter_cons, isMinor_rename, hm, ih]
      · simp [List.filter_cons, isMinor_rename, hm, ih]
  rw [e1, List.length_map, h]
  simp [renameClassGen, List.map_map, Function.comp_def]

end Pure


/-! ## The generated recursors' environment is canonical -/

theorem consBlockRecsBareF_canon (p : BlockShape) :
    ∀ (L : List (ConstantVal × Nat)) (m : Nat) (fe : FEnv), fe = mkFEnv fe.env →
      consBlockRecsBareF p m L fe = mkFEnv (consBlockRecsBareF p m L fe).env
  | [], m, fe, h => h
  | (cvRa, _nIdx) :: rest, m, fe, h => by
    have h' : fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) false []) =
        mkFEnv (fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) false [])).env := by
      calc fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) false [])
          = (mkFEnv fe.env).push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) false []) := by
            rw [← h]
        _ = mkFEnv ⟨.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) false [] :: fe.env.consts,
              fe.env.tables⟩ := push_mkFEnv _ _
        _ = _ := rfl
    exact consBlockRecsBareF_canon p rest (m + 1) _ h'

/-- **The rule-less generated recursors' index finds exactly what its environment does.** -/
theorem classFeR_find? (p : BlockShape) (Ms : List TargetMajor) (cvGs : List ConstantVal)
    (recCls : List Nat) (E : Env) (k : Name) :
    (classFeR p Ms cvGs recCls (mkFEnv E)).find? k = (classFeR p Ms cvGs recCls (mkFEnv E)).env.find? k := by
  have h := consBlockRecsBareF_canon p ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx))
    0 (mkFEnv E) rfl
  unfold classFeR
  rw [h, mkFEnv_find?]
  rfl

theorem mkFEnv_find?_env (E : Env) (k : Name) : (mkFEnv E).find? k = (mkFEnv E).env.find? k :=
  mkFEnv_find? E k

/-- **The generated recursor's name function commutes with the renaming of the constants.** -/
theorem classRecOf_rename (c : Name → Name) (hanon : c .anonymous = .anonymous) (recCls : List Nat)
    (cvs : List ConstantVal) (t : Nat) :
    classRecOf recCls (cvs.map (renameConstantVal c id)) t = (classRecOf recCls cvs t).map c := by
  unfold classRecOf
  rw [List.length_map]
  cases (List.range cvs.length).find? (fun r => recCls.getD r 0 == t) with
  | none => rfl
  | some r =>
    simp only [Option.map_some]
    rw [getD_map_default _ (VLean.FamilySoundness.NestedPublicGeneratorRename.renameConstantVal_default
      c hanon)]
    rfl

/-! ## The history context -/

open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
  VLean.TermAdmission
open VLean.Core.Families.Nested.PublicCheck (indexNames recursorFormals)
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedLiteralBlock (ctorEnv)
open VLean.FamilySoundness.NestedRelaxedBundleAgreements
open VLean.FamilySoundness.NestedRelaxedLeaves (LeafAgreement)
open VLean.FamilySoundness.NestedPublicInferenceRun (RunCmp runCmp_sound)
open VLean.FamilySoundness.NestedTermInference (TermInfer)
open VLean.FamilySoundness.NestedStagedTypes (Fc Cc Rc FCV CCV RCV ctor_pushed Rc_mem)
open VLean.FamilySoundness.NestedRelaxedStagedTypes (generated_names generatedConsts_rename)
open VLean.FamilySoundness.NestedConvertedStream (GeneratedRulesTyped)
open VLean.FamilySoundness.NestedComparedBlock (GenCertCompared)
open VLean.FamilySoundness.NestedWalkedGenerator (pubGenWithData)
open VLean.FamilySoundness.NestedRelaxedConstantGuards (BundleCallback relaxed_recs_guards generatedRec_guards
  rec_levelParams_nodup generatedRule_syntax relaxed_idx_disjoint_FCR)
open VLean.FamilySoundness.NestedRelaxedStagedTypes (relaxed_ctorView_lookups)

theorem shape_renamed {n : Names} {r : ConLeche.Name → ConLeche.Name}
    (hr : ∀ i, r (indexNames.constant i) = n.constant i) (p : PublicBlock) (s : ConLeche.Level) :
    renameBlockShape r (PublicCheck.shape p s) = shapeAt n p s :=
  VLean.FamilySoundness.NestedPublicShape.shapeAt_rename p n s r hr

theorem shapeAt_withSort (n : Names) (p : PublicBlock) (s : ConLeche.Level) :
    (shapeAt n p s).withSort s = shapeAt n p s := rfl

/-- A renamed record is the renamed source record. -/
theorem rec_of_rename (r : ConLeche.Name → ConLeche.Name) (sh : BlockShape) {i : Nat} {rc' : RecShape}
    (h : (renameBlockShape r sh).recs[i]? = some rc') :
    ∃ rc, sh.recs[i]? = some rc ∧ rc' = renameRecShape r rc := by
  simp only [renameBlockShape, List.getElem?_map] at h
  obtain ⟨rc, hrc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rc, hrc, rfl⟩

/-- The recursors of the public shape are named by the block's recursor constants. -/
theorem shape_rec_name {p : PublicBlock} {s : ConLeche.Level} {rc : RecShape}
    (h : rc ∈ (PublicCheck.shape p s).recs) :
    ∃ c ∈ Rc p, rc.cvR.name = indexNames.constant c.index := by
  simp only [PublicCheck.shape] at h
  obtain ⟨⟨rr, i⟩, hmem, rfl⟩ := List.mem_map.mp h
  have : rr ∈ p.recursors := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hmem)
  exact ⟨rr.constant, List.mem_map.mpr ⟨rr, this, rfl⟩, rfl⟩

section Fields
variable {V : Type _} [ConLeche.SetTheory V]
  {xs prior : List VLean.Core.Admission.Declaration} {Γ₀ before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (full : Admits xs Γ₀) (suffix : prior <:+ xs) (previous : Admits prior before)
  (seen : VLean.Core.Admission.Declaration.nested p ∈ xs) (base : ConLeche.Env) {a : Nat → List Nat → V}
  (s : HistoryModel V prior before (HN xs base) a base)
  (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (indexNames.constant i) = (HN xs base).constant i)
  (inj : Function.Injective r) (hanon : r .anonymous = .anonymous)

include cert hr hanon inj in
/-- **The generator, renamed**: the renamed public generator over the renamed walked data at the
target constructors' environment is the renamed source generator. The structural lookups of the source
and target environments are theorem-side. -/
theorem gen_field
    (hF : VLean.FamilySoundness.NestedWalkContexts.FamilyLookups r (mkFEnv src.environment).find?
      (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort)).find?)
    (hR : VLean.FamilySoundness.NestedWalkContexts.ConstructorsResolve (mkFEnv src.environment).find?)
    (hQ : VLean.FamilySoundness.NestedLiteralWalkRename.QuotAvoid r (mkFEnv src.environment).find?) :
    pubGenWithData (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort))
      ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.params.map (renameExpr r id))
      (renameClassRead r w.read) (w.data.map (List.map (renameExpr r id)))
      = some (renameClassGen r id w.gen) := by
  have := VLean.FamilySoundness.NestedWalkedGeneratorRename.pubGenWithData_rename r inj hF hR hQ hanon
    (PublicCheck.shape p w.sort) w.params w.read w.data w.gen cert.generated
  rw [shape_renamed hr] at this
  exact this


include cert hr in
theorem nested_field :
    ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs.any
      (fun rc => !(rc.tgt < ((shapeAt (HN xs base) p w.sort).withSort w.sort).k)) = true := by
  rw [shapeAt_withSort, ← shape_renamed hr]
  exact nested_rename r _ cert.nestedClass

include cert hr in
theorem large_field :
    ((shapeAt (HN xs base) p w.sort).withSort w.sort).large = false ∨
      blockLargeElimAllowed ((shapeAt (HN xs base) p w.sort).withSort w.sort) true = true := by
  rw [shapeAt_withSort, ← shape_renamed hr]
  exact largeAllowed_rename r _ cert.largeAllowed

include cert in
theorem classes_field :
    (w.classes.map (renameTargetMajor r id)).map stripM = (renameClassGen r id w.gen).cls.map stripM :=
  classes_agree_rename r w.classes w.gen cert.agree

include cert inj in
theorem slot_field : ∀ (c : Nat) (x : ClassCtor), x ∈ (renameClassGen r id w.gen).ctors.getD c [] →
    ∃ s' ihs, classMinorSlot (m := CheckM) (renameClassRead r w.read) c x.cv.name = .ok (s', ihs) := by
  intro c x hx
  rw [ctors_getD_rename] at hx
  obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
  obtain ⟨s', ihs, h⟩ := cert.slots c x0 hx0
  exact ⟨s', ihs, (classMinorSlot_rename r inj w.read c x0.cv.name (s', ihs)).mpr h⟩

include cert in
theorem kinds_field : ∀ (c : Nat) (x : ClassCtor), x ∈ (renameClassGen r id w.gen).ctors.getD c [] →
    x.kinds.length = x.nF := by
  intro c x hx
  rw [ctors_getD_rename] at hx
  obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
  exact cert.kinds c x0 hx0

include cert in
theorem minors_field :
    ((renameClassRead r w.read).slots.filter ClassSlot.isMinor).length =
      ((renameClassGen r id w.gen).ctors.map List.length).sum :=
  minors_rename r w.read w.gen cert.minors

include cert hr in
theorem records_field :
    ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs.length = (renameClassRead r w.read).recCls.length := by
  rw [shapeAt_withSort, ← shape_renamed hr, recs_length_rename]
  exact cert.records

include cert hr in
theorem gtysLen_field :
    ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs.length = (w.gtys.map (renameExpr r id)).length := by
  rw [shapeAt_withSort, ← shape_renamed hr, recs_length_rename, List.length_map]
  exact cert.generatedLengths.1.symm

include cert hr in
theorem gensLen_field :
    ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs.length =
      (w.gens.map (List.map (renameExpr r id))).length := by
  rw [shapeAt_withSort, ← shape_renamed hr, recs_length_rename, List.length_map]
  exact cert.generatedLengths.2.symm


/-! ## The leaves at the constructors' environment -/

include cert full suffix previous seen r hr in
/-- **The constructor-recursor bundle's typed callback**, from its leaf agreement. -/
theorem ctor_callback (ready : s.NestedReady) :
    BundleCallback before.1 (PublicCheck.ctorRecBundle roles src p) RunCmp
      (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) r :=
  fun _ _ _ h =>
    (agreement_ctor cert full suffix previous seen base s ready r hr w.sort (recursorFormals p.original)).termInfer
      s.model s.agreements.environment (keeps_ctor cert full seen base s w.sort) h

include cert full seen in
/-- **The block's recursor names are vacant in the constructors' environment.** -/
theorem ctor_rec_vacant : ∀ c ∈ Rc p,
    (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort).find? ((HN xs base).constant c.index) = none := by
  intro c hc
  have h := (ctor_pushed (HN xs base) s (w := w.toWitness) w.sort).old
    (key := (HN xs base).constant c.index) (by
      intro cv hcv e
      exact relaxed_idx_disjoint_FCR cert (HN xs base) (hn_inj full base) c hc cv hcv e)
  rw [h]
  exact block_vacant cert full seen base s c (Rc_mem hc)

include cert full suffix previous seen r hr in
theorem compared_field (ready : s.NestedReady) :
    ∀ (i : Nat) (rc' : RecShape) (c : Nat) (t' : ConLeche.Expr),
      ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs[i]? = some rc' →
      (renameClassRead r w.read).recCls[i]? = some c → (w.gtys.map (renameExpr r id))[i]? = some t' →
      RunCmp (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) 0 rc'.cvR.type t' := by
  intro i rc' c t' hrc' hc ht'
  rw [shapeAt_withSort, ← shape_renamed hr] at hrc'
  obtain ⟨rc, hrc, rfl⟩ := rec_of_rename r _ hrc'
  simp only [List.getElem?_map] at ht'
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ht'
  obtain ⟨-, -, -, -, -, -, hcmp⟩ := cert.generatedTypes i rc c t hrc hc ht
  exact (agreement_ctor cert full suffix previous seen base s ready r hr w.sort
    (recursorFormals p.original)).compare hcmp

include cert full suffix previous seen r hr in
theorem consts_field (ready : s.NestedReady) :
    ∀ rc ∈ ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs,
      VLean.FamilySoundness.NestedLiteralInference.ConstantSyntax
        (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) rc.cvR ∧
      ∃ u, TermInfer RunCmp (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) 0 rc.cvR.type (.sort u) := by
  intro rc hrc
  have hrc' : rc ∈ (shapeAt (HN xs base) p w.sort).recs := hrc
  have hmem : rc.cvR ∈ RCV (HN xs base) p := by
    rw [← VLean.FamilySoundness.NestedStagedTypes.recCVs_eq (HN xs base) p w.sort]
    exact List.mem_map.mpr ⟨rc, hrc', rfl⟩
  obtain ⟨c0, hc0, hcv⟩ := List.mem_map.mp hmem
  have root := VLean.FamilySoundness.NestedConstantGuards.root_of_historyNames full seen
    (base.consts.map (·.name))
  have cb := ctor_callback cert full suffix previous seen base s r hr ready
  have fresh := ctor_rec_vacant cert full seen base s (w := w)
  have guards := relaxed_recs_guards cert (HN xs base) (hn_inj full base) r hr root
    (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) cb fresh c0 hc0
  rw [← hcv]
  exact guards

include cert full suffix previous seen r hr hanon in
theorem types_field (ready : s.NestedReady) :
    ∀ (i : Nat) (rc' : RecShape) (c : Nat) (t' : ConLeche.Expr),
      ((shapeAt (HN xs base) p w.sort).withSort w.sort).recs[i]? = some rc' →
      (renameClassRead r w.read).recCls[i]? = some c → (w.gtys.map (renameExpr r id))[i]? = some t' →
      (rc'.tgt = ((renameClassGen r id w.gen).cls.getD c default).member.getD
          ((shapeAt (HN xs base) p w.sort).withSort w.sort).k ∧
        rc'.rP = (renameClassGen r id w.gen).nP + (renameClassGen r id w.gen).slots.length ∧
        rc'.mI = rc'.rP + ((renameClassGen r id w.gen).cls.getD c default).nIdx) ∧
      classGenRecTy (renameClassGen r id w.gen) c = some t' ∧
      VLean.FamilySoundness.NestedLiteralInference.ConstantSyntax
        (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) { rc'.cvR with type := t' } ∧
      ∃ u, TermInfer RunCmp (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort) 0 t' (.sort u) := by
  intro i rc' c t' hrc' hc ht'
  rw [shapeAt_withSort, ← shape_renamed hr] at hrc'
  obtain ⟨rc, hrc, rfl⟩ := rec_of_rename r _ hrc'
  simp only [List.getElem?_map] at ht'
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ht'
  obtain ⟨⟨htgt, hrP, hmI⟩, hty, hb, hf, hp, ⟨u, hu⟩, -⟩ := cert.generatedTypes i rc c t hrc hc ht
  have hmem : rc ∈ (PublicCheck.shape p w.sort).recs := List.mem_of_getElem? hrc
  have hk : ((shapeAt (HN xs base) p w.sort).withSort w.sort).k = (PublicCheck.shape p w.sort).k := by
    rw [shapeAt_withSort, ← shape_renamed hr]; exact renameBlockShape_k r _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [cls_getD_rename r hanon w.gen c, hk]
    exact htgt
  · show rc.rP = w.gen.nP + (w.gen.slots.map (renameClassSlot r id)).length
    rw [List.length_map]; exact hrP
  · rw [cls_getD_rename r hanon w.gen c]
    exact hmI
  · simpa [hty] using (classGenRecTy_rename r id hanon w.gen c).symm
  · obtain ⟨c0, hc0, hname⟩ := shape_rec_name hmem
    have e : r rc.cvR.name = (HN xs base).constant c0.index := by rw [hname, hr]
    have fresh0 := ctor_rec_vacant cert full seen base s c0 hc0
    have root0 := VLean.FamilySoundness.NestedConstantGuards.root_of_historyNames full seen
      (base.consts.map (·.name)) c0 (Rc_mem hc0)
    rw [← e] at fresh0 root0
    obtain ⟨g1, g2⟩ := generatedRec_guards r (ctor_callback cert full suffix previous seen base s r hr ready)
      (cv := { rc.cvR with type := t }) (rec_levelParams_nodup hmem) hb hf hp hu fresh0 root0
    exact ⟨g1, u, g2⟩

include cert full seen in
theorem keeps_bare (sort : ConLeche.Level) (Ms : List TargetMajor) (recCls : List Nat)
    (hlen : (PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs
      (w.gtys.map (renameExpr r id))).length ≤ recCls.length) :
    Keeps s.env (classFeR ((shapeAt (HN xs base) p w.sort).withSort sort) Ms
      (PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs (w.gtys.map (renameExpr r id)))
      recCls (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) sort))).env :=
  keeps_of_pushed cert full seen base s
    ((bare_pushed base s sort Ms recCls _ hlen).trans (ctor_pushed (HN xs base) s (w := w.toWitness) sort))
    (by
      intro cv hcv
      rcases List.mem_append.mp hcv with h | h
      · obtain ⟨c, hc, e⟩ := generated_names (HN xs base) w.sort _ cv h
        exact ⟨c, Rc_mem hc, e⟩
      · exact fccv_names base cv h)

theorem generatedConsts_getElem? (recs : List RecShape) (gtys : List ConLeche.Expr) {i : Nat}
    {cv : ConstantVal} (h : (PublicCheck.generatedConsts recs gtys)[i]? = some cv) :
    ∃ rc t, recs[i]? = some rc ∧ gtys[i]? = some t ∧ cv = { rc.cvR with type := t } := by
  unfold PublicCheck.generatedConsts at h
  simp only [List.getElem?_map] at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rc, t⟩ := q
  have := List.getElem?_zip_eq_some.mp hq
  exact ⟨rc, t, this.1, this.2, rfl⟩

set_option maxHeartbeats 1000000 in
include cert full suffix previous seen r hr inj hanon in
theorem rules_field (ready : s.NestedReady) :
    ∀ (i : Nat) (cv : ConstantVal) (c : Nat) (gens' : List ConLeche.Expr),
      (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id)))[i]? = some cv →
      (renameClassRead r w.read).recCls[i]? = some c →
      (w.gens.map (List.map (renameExpr r id)))[i]? = some gens' →
      GeneratedRulesTyped (TermInfer RunCmp)
        (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort))
        (classFeR ((shapeAt (HN xs base) p w.sort).withSort w.sort) (renameClassGen r id w.gen).cls
          (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id)))
          (renameClassRead r w.read).recCls
          (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort)))
        (renameClassGen r id w.gen)
        (classRecOf (renameClassRead r w.read).recCls
          (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id))))
        cv c gens' := by
  intro i cv c gens' hcv hc hg'
  have hconv : convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id)) =
      (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys).map (renameConstantVal r id) := by
    rw [shapeAt_withSort, ← shape_renamed hr]
    exact generatedConsts_rename r _ _
  have hconv' : convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id)) =
      PublicCheck.generatedConsts (shapeAt (HN xs base) p w.sort).recs (w.gtys.map (renameExpr r id)) := rfl
  rw [hconv] at hcv
  simp only [List.getElem?_map] at hcv hg'
  obtain ⟨cv0, hcv0, rfl⟩ := Option.map_eq_some_iff.mp hcv
  obtain ⟨gens0, hg0, rfl⟩ := Option.map_eq_some_iff.mp hg'
  obtain ⟨rc, t, hrc, ht, rfl⟩ := generatedConsts_getElem? _ _ hcv0
  obtain ⟨hlen, hall⟩ := cert.generatedRules i rc c gens0 hrc hc hg0
  refine ⟨?_, ?_⟩
  · rw [ctors_getD_rename, List.length_map, List.length_map]; exact hlen
  · intro j x' gen' hx' hgen'
    rw [ctors_getD_rename] at hx'
    simp only [List.getElem?_map] at hx' hgen'
    obtain ⟨x0, hx0, rfl⟩ := Option.map_eq_some_iff.mp hx'
    obtain ⟨g0, hg0j, rfl⟩ := Option.map_eq_some_iff.mp hgen'
    obtain ⟨hrule, hb, hf, hp, hbind, hty⟩ := hall j x0 g0 hx0 hg0j
    have hgood : GoodRule r w.gen x0 := fun _ _ _ _ e => inj e
    have e := classGenRule_rename r id hanon w.gen
      (classRecOf w.read.recCls (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys))
      (rc.cvR.levelParams.map ConLeche.Level.param) c x0 hgood
    rw [hrule] at e
    have hrecOf : classRecOf (renameClassRead r w.read).recCls
        (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id))) =
        mapRecOf r (classRecOf w.read.recCls
          (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys)) := by
      funext t'
      rw [hconv]
      exact classRecOf_rename r hanon w.read.recCls _ t'
    have hlv : (renameConstantVal r id { rc.cvR with type := t }).levelParams.map ConLeche.Level.param =
        (rc.cvR.levelParams.map ConLeche.Level.param).map (renameLevel id) := by
      simp [renameConstantVal, List.map_map, Function.comp_def, renameLevel]
    have hrule' : classGenRule (renameClassGen r id w.gen)
        (classRecOf (renameClassRead r w.read).recCls
          (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id))))
        ((renameConstantVal r id { rc.cvR with type := t }).levelParams.map ConLeche.Level.param) c
        (renameClassCtor r id x0) = some (renameExpr r id g0) := by
      rw [hrecOf, hlv]
      exact e.symm
    have hrc' : (renameClassRead r w.read).recCls.length =
        (shapeAt (HN xs base) p w.sort).recs.length :=
      (records_field cert base r hr).symm
    have cbR : ∀ d e' ty', PublicCheck.InferAt before.1 (PublicCheck.ruleStage before p roles)
        (recursorFormals p.original)
        (PublicCheck.generatedView (PublicCheck.ctorView src p)
          (PublicCheck.generatedConsts (PublicCheck.shape p w.sort).recs w.gtys)) d e' ty' →
        TermInfer RunCmp (classFeR ((shapeAt (HN xs base) p w.sort).withSort w.sort)
          (renameClassGen r id w.gen).cls
          (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id)))
          (renameClassRead r w.read).recCls
          (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort))).env d
          (renameExpr r id e') (renameExpr r id ty') :=
      fun _ _ _ h =>
        (agreement_generated_bare cert full suffix previous seen base s ready r hr w.sort
          (renameClassGen r id w.gen).cls (renameClassRead r w.read).recCls hrc').termInfer
          s.model s.agreements.environment
          (keeps_bare cert full seen base s r w.sort _ _ (generatedConsts_length cert base r hr _ hrc')) h
    have hsyn := generatedRule_syntax (V := V) (cmp := RunCmp) (n := HN xs base) (r := r)
      (feT := mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort))
      (feR := classFeR ((shapeAt (HN xs base) p w.sort).withSort w.sort) (renameClassGen r id w.gen).cls
        (convGs ((shapeAt (HN xs base) p w.sort).withSort w.sort) (w.gtys.map (renameExpr r id)))
        (renameClassRead r w.read).recCls (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort)))
      (mkFEnv_find?_env _) (classFeR_find? _ _ _ _ _) cbR s.model s.agreements.environment
      (keeps_ctor cert full seen base s w.sort)
      (relaxed_ctorView_lookups cert (HN xs base) (hn_inj full base) s r hr w.sort)
      (cvR := { rc.cvR with type := t }) (nb := w.gen.nP + w.gen.slots.length + x0.nF) hb hf hp hbind hty
    have hnb : (renameClassGen r id w.gen).nP + (renameClassGen r id w.gen).slots.length +
        (renameClassCtor r id x0).nF = w.gen.nP + w.gen.slots.length + x0.nF := by
      simp [renameClassGen, renameClassCtor]
    refine ⟨hrule', ?_, hsyn.2⟩
    rw [hnb]
    exact hsyn.1

include cert full suffix previous seen r hr inj hanon in
/-- **The raw relaxed certificate's generator readings, as the compared generator certificate** at
the renamed public shape, parameters, class reading, walked data, classes, generator, computed
generated types and rules, over the target constructors' environment. The generator is the source's
own `pubGenWithData`, renamed; nothing is identified with the stream's types or rules. The
structural lookups `hF`, `hR`, `hQ` between the source view and the target are theorem-side. -/
theorem genCertCompared_of_relaxed (ready : s.NestedReady)
    (hF : VLean.FamilySoundness.NestedWalkContexts.FamilyLookups r (mkFEnv src.environment).find?
      (mkFEnv (ctorEnv s.env (shapeAt (HN xs base) p w.sort) w.sort)).find?)
    (hR : VLean.FamilySoundness.NestedWalkContexts.ConstructorsResolve (mkFEnv src.environment).find?)
    (hQ : VLean.FamilySoundness.NestedLiteralWalkRename.QuotAvoid r (mkFEnv src.environment).find?) :
    GenCertCompared (TermInfer RunCmp) RunCmp s.env (shapeAt (HN xs base) p w.sort) w.sort
      (w.params.map (renameExpr r id)) (renameClassRead r w.read)
      (w.data.map (List.map (renameExpr r id))) (w.classes.map (renameTargetMajor r id))
      (renameClassGen r id w.gen) (w.gtys.map (renameExpr r id))
      (w.gens.map (List.map (renameExpr r id))) where
  gen := gen_field cert base s r hr inj hanon hF hR hQ
  nested := nested_field cert base r hr
  large := large_field cert base r hr
  classes := classes_field cert r
  slot := slot_field cert r inj
  kinds := kinds_field cert r
  minors := minors_field cert r
  records := records_field cert base r hr
  gtysLen := gtysLen_field cert base r hr
  gensLen := gensLen_field cert base r hr
  compared := compared_field cert full suffix previous seen base s r hr ready
  consts := consts_field cert full suffix previous seen base s r hr ready
  types := types_field cert full suffix previous seen base s r hr hanon ready
  rules := rules_field cert full suffix previous seen base s r hr inj hanon ready

end Fields

end VLean.FamilySoundness.NestedRelaxedGeneratorBridge
