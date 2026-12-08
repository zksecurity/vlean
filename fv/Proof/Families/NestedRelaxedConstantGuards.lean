import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.Families.NestedConstantGuards
import Proof.Families.NestedRelaxedStagedTypes
import Proof.Families.NestedTermRename
import Proof.Families.NestedPublicResolution
import Proof.Families.NestedRigidRename

/-!
# The declaration guards of the relaxed certificate's constants

`NestedConstantGuards` derives the guards of a block constant (`ConstantSyntax`) from a literal
typing of its type in a stage view. The relaxed certificate types a constant's type by `InferAt` at a
stage bundle instead. Here the guards come from the stored syntax bounds and a *typed callback* that
renames the bundle's `InferAt` to the finite target judgment `TermInfer cmp` at the stage's
environment:

* `constantSyntax_of_termInfer`: the guards and the target typing of one constant. The constants of the
  renamed type resolve by `constsResolve_of_termInfer` (`crAll`: constants, literal bases, `let`), the
  loose-variable, free-variable and level-parameter guards by `syntax_guards`, the reserved names by a
  positive numeric root, and the name is vacant;
* `relaxed_formers_guards`, `relaxed_ctors_guards`, `relaxed_recs_guards`, `relaxed_block_guards`: the
  block's formers (at the preceding bundle), constructors (at the former bundle) and stream
  recursors (at the constructor-recursor bundle), at their actual stage environments;
* `generatedRec_guards`: a generated recursor constant, whose computed type has its own boolean
  guards in the certificate, at the constructors' environment;
* `generatedRule_syntax`: the syntax guards of a generated right-hand side at the rule-less
  recursors' environment, with its binders resolved at the constructors' view
  (`resolvesAt_renamed`). The generated syntax is kept apart from the stream's.

The typed callbacks are hypotheses of the theorems, produced elsewhere from the environment facts.
The vacancy and root facts are plain hypotheses discharged by the history helpers
(`vacant_of_historyNames`, `root_of_historyNames`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedConstantGuards
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Families.Nested.PublicCheck (Syntax encode)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups)
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)
open VLean.FamilySoundness.NestedConstantGuards (syntax_guards guards_of_root)
open VLean.FamilySoundness.NestedTermRename (constsResolve_of_termInfer)
open VLean.FamilySoundness.NestedTermInference (TermInfer)
open VLean.FamilySoundness.NestedRelaxedInference (Cmp)
open VLean.TermAdmission (rootNumber)
open VLean.TermAdmission.PublicRename (renameExpr renameConstantVal)

/-! ## One constant -/

/-- **The guards and the target typing of a constant** whose type is typed in a stage bundle,
given the callback from that bundle's `InferAt` to the finite judgment at the stage environment. -/
theorem constantSyntax_of_termInfer {source : VLean.Core.Environment}
    {stage : VLean.Core.Families.Context} {view T : ConLeche.Env} {cmp : Cmp}
    (n : Names) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i) (ps : List ConLeche.Name)
    (callback : ∀ d e ty, PublicCheck.InferAt source stage ps view d e ty →
      TermInfer cmp T d (renameExpr r id e) (renameExpr r id ty))
    (c : Constant) (hps : ps.Nodup) (bound : Syntax ps.length c.type) (u : ConLeche.Level)
    (typed : PublicCheck.InferAt source stage ps view 0 (encode ps c.type) (.sort u))
    (fresh : T.find? (n.constant c.index) = none) (root : rootNumber (n.constant c.index) ≠ 0) :
    ConstantSyntax T (c.translate n ps) ∧ TermInfer cmp T 0 (c.translate n ps).type (.sort u) := by
  have ren := callback 0 _ _ typed
  have e1 : renameExpr r id (encode ps c.type) = term (declarationNames n ps) id c.type :=
    VLean.FamilySoundness.NestedSourceEnv.rename_term r PublicCheck.indexNames n hr ps c.type
  have e2 : renameExpr r id (.sort u) = .sort u := by
    simp [renameExpr, VLean.FamilySoundness.NestedLiteralRename.renameLevel_id]
  rw [e1, e2] at ren
  obtain ⟨fv, lb, df⟩ := syntax_guards n ps c.type bound
  obtain ⟨g1, g2, g3, g4⟩ := guards_of_root (n.constant c.index) ps
    (term (declarationNames n ps) id c.type) root
  exact ⟨⟨fresh, g1, g2, g3, g4, hps, lb, fv, df, constsResolve_of_termInfer ren fv⟩, ren⟩


/-! ## The block's constants at their stages -/

open VLean.FamilySoundness.NestedStagedTypes
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.Core.Admission VLean.TermAdmission
open VLean.FamilySoundness.NestedRelaxedStagedTypes

/-- **The typed callback of a stage bundle**: its `InferAt` renames to the finite judgment at the
stage's environment. -/
def BundleCallback (source : VLean.Core.Environment) (b : PublicCheck.StageBundle) (cmp : Cmp)
    (T : ConLeche.Env) (r : ConLeche.Name → ConLeche.Name) : Prop :=
  ∀ d e ty, PublicCheck.InferAt source b.stage b.formals b.view d e ty →
    TermInfer cmp T d (renameExpr r id e) (renameExpr r id ty)

section Stages
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
  {a : Nat → List Nat → V} {base : ConLeche.Env}
  (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)
  {cmp : Cmp}
  (vacant : ∀ c ∈ p.constants, s.env.find? (n.constant c.index) = none)
  (root : ∀ c ∈ p.constants, rootNumber (n.constant c.index) ≠ 0)

include cert inj hr vacant root in
/-- **The formers' guards and typing**, at the prefix environment. -/
theorem relaxed_formers_guards (cb : BundleCallback before.1 (PublicCheck.beforeBundle src p) cmp s.env r) :
    ∀ c ∈ Fc p, ConstantSyntax s.env (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, TermInfer cmp s.env 0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u) := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨m, hm, hmc⟩ : ∃ m ∈ p.original.members, m.former = e.constant := by
    have := formers_const p.original
    have mem : e.constant ∈ p.original.formers.map (·.constant) := List.mem_map.mpr ⟨e, he, rfl⟩
    rw [this] at mem
    obtain ⟨m, hm, h⟩ := List.mem_map.mp mem
    exact ⟨m, hm, h⟩
  have inShape : (⟨PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m.former,
      PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m.former, m.numIndices,
      m.ctors.map fun k => (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses)
        k.toConstant, k.numFields)⟩ : ConLeche.MemberShape) ∈ (PublicCheck.shape p w.sort).members := by
    simp only [PublicCheck.shape]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨u, typed⟩ := cert.formersTyped _ inShape
  have typed' : PublicCheck.InferAt before.1 (PublicCheck.beforeBundle src p).stage
      (PublicCheck.beforeBundle src p).formals (PublicCheck.beforeBundle src p).view 0
      (encode (PublicCheck.formals p.original.numUniverses) e.constant.type) (.sort u) := by
    rw [← hmc]; exact typed
  have mem : e.constant ∈ p.constants := Fc_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨g, t⟩ := constantSyntax_of_termInfer n r hr (PublicCheck.formals p.original.numUniverses) cb
    e.constant (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _)
    (by
      rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
      exact cert.bounds.1 e (List.mem_append_left _ he)) u typed' (vacant _ mem) (root _ mem)
  exact ⟨g, u, t⟩

include cert inj hr root in
/-- **The constructors' guards and typing**, at an environment `T` against the former bundle. -/
theorem relaxed_ctors_guards (T : ConLeche.Env)
    (cb : BundleCallback before.1 (PublicCheck.formerBundle roles src p) cmp T r)
    (fresh : ∀ c ∈ Cc p, T.find? (n.constant c.index) = none) :
    ∀ c ∈ Cc p, ConstantSyntax T (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, TermInfer cmp T 0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u) := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have flat : e.constant ∈ p.original.members.flatMap fun m => m.ctors.map (·.toConstant) := by
    rw [← ctors_const]; exact hc
  obtain ⟨m, hm, hk⟩ := List.mem_flatMap.mp flat
  obtain ⟨k, hk, hkc⟩ := List.mem_map.mp hk
  have inShape : (⟨PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m.former,
      PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) m.former, m.numIndices,
      m.ctors.map fun k => (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses)
        k.toConstant, k.numFields)⟩ : ConLeche.MemberShape) ∈ (PublicCheck.shape p w.sort).members := by
    simp only [PublicCheck.shape]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  have kIn : (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) k.toConstant,
      k.numFields) ∈ m.ctors.map (fun k => (PublicCheck.encodeConstant
        (PublicCheck.formals p.original.numUniverses) k.toConstant, k.numFields)) :=
    List.mem_map.mpr ⟨k, hk, rfl⟩
  obtain ⟨u, typed⟩ := (cert.ctors _ inShape _ kIn).typed
  have typed' : PublicCheck.InferAt before.1 (PublicCheck.formerBundle roles src p).stage
      (PublicCheck.formerBundle roles src p).formals (PublicCheck.formerBundle roles src p).view 0
      (encode (PublicCheck.formals p.original.numUniverses) e.constant.type) (.sort u) := by
    rw [← hkc]; exact typed
  have mem : e.constant ∈ p.constants := Cc_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨g, t⟩ := constantSyntax_of_termInfer n r hr (PublicCheck.formals p.original.numUniverses) cb
    e.constant (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _)
    (by
      rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
      exact cert.bounds.1 e (List.mem_append_right _ he)) u typed'
    (fresh _ (List.mem_map.mpr ⟨e, he, rfl⟩)) (root _ mem)
  exact ⟨g, u, t⟩

include cert inj hr root in
/-- **The stream recursors' guards and typing**, at an environment `T` against the
constructor-recursor bundle. -/
theorem relaxed_recs_guards (T : ConLeche.Env)
    (cb : BundleCallback before.1 (PublicCheck.ctorRecBundle roles src p) cmp T r)
    (fresh : ∀ c ∈ Rc p, T.find? (n.constant c.index) = none) :
    ∀ c ∈ Rc p, ConstantSyntax T (c.translate n p.original.recFormals) ∧
      ∃ u, TermInfer cmp T 0 (c.translate n p.original.recFormals).type (.sort u) := by
  intro c hc
  obtain ⟨rr, hr', rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr'
  obtain ⟨rc, hrc, hcv⟩ : ∃ rc ∈ (PublicCheck.shape p w.sort).recs,
      rc.cvR = PublicCheck.encodeConstant (PublicCheck.recursorFormals p.original) rr.constant :=
    ⟨_, by
      simp only [PublicCheck.shape]
      exact List.mem_map.mpr ⟨(rr, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, rfl⟩, rfl⟩
  obtain ⟨u, typed⟩ := cert.streamTyped rc hrc
  have typed' : PublicCheck.InferAt before.1 (PublicCheck.ctorRecBundle roles src p).stage
      (PublicCheck.ctorRecBundle roles src p).formals (PublicCheck.ctorRecBundle roles src p).view 0
      (encode (PublicCheck.recursorFormals p.original) rr.constant.type) (.sort u) := by
    have : rc.cvR.type = encode (PublicCheck.recursorFormals p.original) rr.constant.type := by
      rw [hcv]; rfl
    rw [← this]; exact typed
  have mem : rr.constant ∈ p.constants := Rc_mem (List.mem_map.mpr ⟨rr, hr', rfl⟩)
  obtain ⟨g, t⟩ := constantSyntax_of_termInfer n r hr (PublicCheck.recursorFormals p.original) cb
    rr.constant (recursorFormals_nodup _)
    (by rw [recursorFormals_length]; exact (cert.bounds.2 rr hr').1) u typed'
    (fresh _ (List.mem_map.mpr ⟨rr, hr', rfl⟩)) (root _ mem)
  exact ⟨g, u, t⟩

include cert inj in
theorem relaxed_idx_disjoint_FC : ∀ c ∈ Cc p, ∀ cv ∈ FCV n p, cv.name ≠ n.constant c.index := by
  intro c hc cv hcv e
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hcv
  have idx := cert.fresh.1
  rw [constants_split] at idx
  have idx' : (((Fc p ++ Cc p) ++ Rc p).map (·.index)).Nodup := idx
  have d1 := (List.nodup_append.mp (by
    have := (List.nodup_append.mp (by simpa only [List.map_append] using idx')).1
    simpa using this : (((Fc p).map (·.index)) ++ ((Cc p).map (·.index))).Nodup)).2.2
  exact d1 _ (List.mem_map_of_mem (f := (·.index)) hf) _ (List.mem_map_of_mem (f := (·.index)) hc)
    (inj _ _ (by simpa [Constant.translate] using e))

include cert inj in
theorem relaxed_idx_disjoint_FCR : ∀ c ∈ Rc p, ∀ cv ∈ FCV n p ++ CCV n p, cv.name ≠ n.constant c.index := by
  intro c hc cv hcv e
  have idx := cert.fresh.1
  rw [constants_split] at idx
  have idx' : (((Fc p ++ Cc p) ++ Rc p).map (·.index)).Nodup := idx
  have idx'' : ((Fc p ++ Cc p).map (·.index) ++ (Rc p).map (·.index)).Nodup := by
    rw [← List.map_append]; exact idx'
  have d := (List.nodup_append.mp idx'').2.2
  rcases List.mem_append.mp hcv with hcv | hcv
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hcv
    exact d _ (List.mem_map_of_mem (f := (·.index)) (List.mem_append_left _ hf)) _
      (List.mem_map_of_mem (f := (·.index)) hc) (inj _ _ (by simpa [Constant.translate] using e))
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hcv
    exact d _ (List.mem_map_of_mem (f := (·.index)) (List.mem_append_right _ hf)) _
      (List.mem_map_of_mem (f := (·.index)) hc) (inj _ _ (by simpa [Constant.translate] using e))

include cert inj hr vacant root in
/-- **Every constant of the block satisfies its declaration guards at its own stage**, and its type
is typed there by the finite judgment, from the three bundles' typed callbacks. -/
theorem relaxed_block_guards (sort : ConLeche.Level) (isRec : Bool)
    (tyB : BundleCallback before.1 (PublicCheck.beforeBundle src p) cmp s.env r)
    (tyF : BundleCallback before.1 (PublicCheck.formerBundle roles src p) cmp
      (VLean.FamilySoundness.NestedLiteralPass.formerEnv s.env (shapeAt n p w.sort) sort isRec) r)
    (tyR : BundleCallback before.1 (PublicCheck.ctorRecBundle roles src p) cmp
      (VLean.FamilySoundness.NestedLiteralBlock.ctorEnv s.env (shapeAt n p w.sort) sort) r) :
    (∀ c ∈ Fc p, ConstantSyntax s.env (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, TermInfer cmp s.env 0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u)) ∧
    (∀ c ∈ Cc p, ConstantSyntax (VLean.FamilySoundness.NestedLiteralPass.formerEnv s.env
        (shapeAt n p w.sort) sort isRec) (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, TermInfer cmp (VLean.FamilySoundness.NestedLiteralPass.formerEnv s.env
        (shapeAt n p w.sort) sort isRec)
        0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u)) ∧
    (∀ c ∈ Rc p, ConstantSyntax (VLean.FamilySoundness.NestedLiteralBlock.ctorEnv s.env
        (shapeAt n p w.sort) sort) (c.translate n p.original.recFormals) ∧
      ∃ u, TermInfer cmp (VLean.FamilySoundness.NestedLiteralBlock.ctorEnv s.env
        (shapeAt n p w.sort) sort) 0 (c.translate n p.original.recFormals).type (.sort u)) := by
  refine ⟨relaxed_formers_guards cert n inj s r hr vacant root tyB, ?_, ?_⟩
  · refine relaxed_ctors_guards cert n inj r hr root _ tyF ?_
    intro c hc
    rw [(former_pushed n s (p := p) (w := w.toWitness) sort isRec).old
      (relaxed_idx_disjoint_FC cert n inj c hc)]
    exact vacant _ (Cc_mem hc)
  · refine relaxed_recs_guards cert n inj r hr root _ tyR ?_
    intro c hc
    rw [(ctor_pushed n s (p := p) (w := w.toWitness) sort).old
      (relaxed_idx_disjoint_FCR cert n inj c hc)]
    exact vacant _ (Rc_mem hc)

end Stages


/-! ## The generated recursor constants -/

/-- **A generated recursor constant's guards and typing**: its computed type carries its own boolean
guards and a typing at the constructor-recursor bundle; the name is vacant at the constructors'
environment and has a positive root. -/
theorem generatedRec_guards {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
    {ps : List ConLeche.Name} {view T : ConLeche.Env} {cmp : Cmp} (r : ConLeche.Name → ConLeche.Name)
    (callback : ∀ d e ty, PublicCheck.InferAt source stage ps view d e ty →
      TermInfer cmp T d (renameExpr r id e) (renameExpr r id ty))
    {cv : ConLeche.ConstantVal} (hps : cv.levelParams.Nodup)
    (bvars : cv.type.looseBVarsBounded 0 = true) (fvars : cv.type.hasFvar = false)
    (params : cv.type.allLevelParamsDefined cv.levelParams = true)
    {u : ConLeche.Level} (typed : PublicCheck.InferAt source stage ps view 0 cv.type (.sort u))
    (fresh : T.find? (r cv.name) = none) (root : rootNumber (r cv.name) ≠ 0) :
    ConstantSyntax T (renameConstantVal r id cv) ∧
      TermInfer cmp T 0 (renameConstantVal r id cv).type (.sort u) := by
  have ren := callback 0 _ _ typed
  have e2 : renameExpr r id (.sort u) = .sort u := by
    simp [renameExpr, VLean.FamilySoundness.NestedLiteralRename.renameLevel_id]
  rw [e2] at ren
  have fv' : (renameExpr r id cv.type).hasFvar = false := by
    rw [VLean.FamilySoundness.NestedFinishRename.hasFvar_rename]; exact fvars
  obtain ⟨g1, g2, g3, g4⟩ := guards_of_root (r cv.name) cv.levelParams (renameExpr r id cv.type) root
  refine ⟨⟨fresh, g1, g2, g3, ?_, ?_, ?_, fv', ?_, constsResolve_of_termInfer ren fv'⟩, ren⟩
  · simpa [renameConstantVal, ConLeche.ConstantInfo.toConstantVal] using g4
  · simpa [renameConstantVal] using hps
  · rw [show (renameConstantVal r id cv).type = renameExpr r id cv.type from rfl,
      VLean.FamilySoundness.NestedRigidRename.rename_looseBVarsBounded]
    exact bvars
  · simp only [renameConstantVal, List.map_id]
    rw [VLean.FamilySoundness.NestedFinishRename.allLevelParamsDefined_rename]
    exact params

/-- The level parameters of a stream recursor of the block are its recursor formals. -/
theorem rec_levelParams_nodup {p : PublicBlock} {s : ConLeche.Level} {rc : ConLeche.RecShape}
    (h : rc ∈ (PublicCheck.shape p s).recs) : rc.cvR.levelParams.Nodup := by
  simp only [PublicCheck.shape] at h
  obtain ⟨⟨rr, i⟩, -, rfl⟩ := List.mem_map.mp h
  exact recursorFormals_nodup _

/-! ## The generated right-hand sides -/

theorem stripLams_rename (r : ConLeche.Name → ConLeche.Name) :
    ∀ (k : Nat) (e : ConLeche.Expr), (renameExpr r id e).stripLams k =
      (e.stripLams k).map fun q => (q.1.map (renameExpr r id), renameExpr r id q.2)
  | 0, e => rfl
  | k + 1, e => by
    cases e with
    | lam t b =>
      simp only [renameExpr, ConLeche.Expr.stripLams, stripLams_rename r k, Option.map_map]
      rfl
    | _ => simp [renameExpr, ConLeche.Expr.stripLams]

theorem constsResolveF_of_find {fe : ConLeche.FEnv} (h : ∀ k, fe.find? k = fe.env.find? k) :
    ∀ e : ConLeche.Expr, e.constsResolveF fe = e.constsResolve fe.env
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => by simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve, h]
  | .lit (.strVal _) => by simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve, h]
  | .const n _ => by simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve, h]
  | .fvar _ ty => by
    simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve, constsResolveF_of_find h ty]
  | .app f a => by
    simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve,
      constsResolveF_of_find h f, constsResolveF_of_find h a]
  | .lam ty b => by
    simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve,
      constsResolveF_of_find h ty, constsResolveF_of_find h b]
  | .forallE ty b => by
    simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve,
      constsResolveF_of_find h ty, constsResolveF_of_find h b]
  | .letE ty v b => by
    simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve,
      constsResolveF_of_find h ty, constsResolveF_of_find h v, constsResolveF_of_find h b]
  | .proj s _ e => by
    simp only [ConLeche.Expr.constsResolveF, ConLeche.Expr.constsResolve, h,
      constsResolveF_of_find h e]

/-- **The syntax guards of a generated right-hand side**, renamed: the bound-variable, free-variable
and level-parameter guards by renaming; the constants resolve at the rule-less recursors' environment
by the typing callback; the binders resolve at the constructors' view (`resolvesAt_renamed`). The
lookups of the two finite environments agree with their indexes (`hfT`, `hfR`). -/
theorem generatedRule_syntax {V : Type _} [ConLeche.SetTheory V] {source : VLean.Core.Environment}
    {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name} {view viewB oldEnv : ConLeche.Env}
    {cmp : Cmp} {n : Names} {r : ConLeche.Name → ConLeche.Name} {feT feR : ConLeche.FEnv}
    (hfT : ∀ k, feT.find? k = feT.env.find? k) (hfR : ∀ k, feR.find? k = feR.env.find? k)
    (callback : ∀ d e ty, PublicCheck.InferAt source stage ps view d e ty →
      TermInfer cmp feR.env d (renameExpr r id e) (renameExpr r id ty))
    (model : ConLeche.Model.EnvModel V oldEnv) (agree : EnvironmentAgreement source n oldEnv)
    (keep : ∀ c ci, oldEnv.find? c = some ci → feT.env.find? c = some ci)
    (types : InstRenamedLookups r viewB feT.env)
    {cvR : ConLeche.ConstantVal} {nb : Nat} {g : ConLeche.Expr}
    (bvars : g.looseBVarsBounded 0 = true) (fvars : g.hasFvar = false)
    (params : g.allLevelParamsDefined cvR.levelParams = true)
    (binders : ∃ rbs body, g.stripLams nb = some (rbs, body) ∧
      ∀ b ∈ rbs, PublicCheck.ResolvesAt source viewB b)
    (typed : ∃ ty, PublicCheck.InferAt source stage ps view 0 g ty) :
    VLean.FamilySoundness.NestedPublicGenerator.RuleSyntax feT feR (renameConstantVal r id cvR) nb
        (renameExpr r id g) ∧
      ∃ ty, TermInfer cmp feR.env 0 (renameExpr r id g) ty := by
  obtain ⟨ty, hty⟩ := typed
  have ren := callback 0 _ _ hty
  have fv' : (renameExpr r id g).hasFvar = false := by
    rw [VLean.FamilySoundness.NestedFinishRename.hasFvar_rename]; exact fvars
  refine ⟨⟨?_, fv', ?_, ?_, ?_⟩, _, ren⟩
  · rw [VLean.FamilySoundness.NestedRigidRename.rename_looseBVarsBounded]; exact bvars
  · simp only [renameConstantVal, List.map_id]
    rw [VLean.FamilySoundness.NestedFinishRename.allLevelParamsDefined_rename]
    exact params
  · rw [constsResolveF_of_find hfR]
    exact constsResolve_of_termInfer ren fv'
  · obtain ⟨rbs, body, hs, hb⟩ := binders
    refine ⟨rbs.map (renameExpr r id), renameExpr r id body, ?_, ?_⟩
    · rw [stripLams_rename, hs]; rfl
    · intro b hbm
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hbm
      rw [constsResolveF_of_find hfT]
      exact VLean.FamilySoundness.NestedPublicResolution.resolvesAt_renamed model agree keep types
        (hb b0 hb0)


/-! ## Resolution survives opening a telescope -/

/-- **Opening `k` leading `∀`s keeps constants resolved**: every opened variable's annotation resolves
(the binder domain, instantiated with the earlier variables, whose annotations resolve), and so does
the residue. -/
theorem openPisAtFvars_resolve {env : ConLeche.Env} :
    ∀ (k : Nat) (T : ConLeche.Expr) (d : Nat) (fvs : List ConLeche.Expr) (rest : ConLeche.Expr),
      T.constsResolve env = true → ConLeche.openPisAtFvars k T d = some (fvs, rest) →
      (∀ fv ∈ fvs, fv.fvarTypeD.constsResolve env = true) ∧ rest.constsResolve env = true
  | 0, T, d, fvs, rest, h, hopen => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hopen
    obtain ⟨rfl, rfl⟩ := hopen
    exact ⟨by simp, h⟩
  | k + 1, T, d, fvs, rest, h, hopen => by
    cases T with
    | forallE dom body =>
      simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
      cases hrec : ConLeche.openPisAtFvars k (body.instantiate1 (.fvar d dom)) (d + 1) with
      | none => simp [ConLeche.openPisAtFvars, hrec] at hopen
      | some q =>
        obtain ⟨fvs', rest'⟩ := q
        simp only [ConLeche.openPisAtFvars, hrec, Option.some.injEq, Prod.mk.injEq] at hopen
        obtain ⟨rfl, rfl⟩ := hopen
        have inst : (body.instantiate1 (.fvar d dom)).constsResolve env = true :=
          ConLeche.Expr.constsResolve_instantiate1 h.1 0 h.2
        obtain ⟨hf, hr⟩ := openPisAtFvars_resolve k _ _ _ _ inst hrec
        refine ⟨?_, hr⟩
        intro fv hfv
        rcases List.mem_cons.mp hfv with rfl | hfv
        · exact h.1
        · exact hf fv hfv
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
      simp [ConLeche.openPisAtFvars] at hopen

/-- Every argument of a resolved application spine resolves. -/
theorem getAppArgs_resolve {env : ConLeche.Env} :
    ∀ (e : ConLeche.Expr), e.constsResolve env = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f a, h, x, hx => by
    simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact getAppArgs_resolve f h.1 x hx
    · exact h.2
  | .bvar _, _, x, hx | .fvar _ _, _, x, hx | .sort _, _, x, hx | .const _ _, _, x, hx
  | .lam _ _, _, x, hx | .forallE _ _, _, x, hx | .letE _ _ _, _, x, hx | .lit _, _, x, hx
  | .proj _ _ _, _, x, hx => by simp [ConLeche.Expr.getAppArgs] at hx

/-- **The opened constructor, resolved**: if the whole constructor type resolves at `env`, then the
parameter and field variables opened by `CtorCertAt`'s `opened` reading have resolved annotations, the
residue resolves, and so do the residue's arguments (the parameters and the index arguments). -/
theorem ctorOpened_resolve {env : ConLeche.Env} {ty restE resid : ConLeche.Expr} {nP nF : Nat}
    {ps xs : List ConLeche.Expr} (h : ty.constsResolve env = true)
    (o1 : ConLeche.openPisAtFvars nP ty 0 = some (ps, restE))
    (o2 : ConLeche.openPisAtFvars nF restE nP = some (xs, resid)) :
    (∀ fv ∈ ps ++ xs, fv.fvarTypeD.constsResolve env = true) ∧ resid.constsResolve env = true ∧
      ∀ a ∈ resid.getAppArgs, a.constsResolve env = true := by
  obtain ⟨hps, hrest⟩ := openPisAtFvars_resolve nP ty 0 ps restE h o1
  obtain ⟨hxs, hresid⟩ := openPisAtFvars_resolve nF restE nP xs resid hrest o2
  refine ⟨?_, hresid, getAppArgs_resolve resid hresid⟩
  intro fv hfv
  rcases List.mem_append.mp hfv with hfv | hfv
  · exact hps fv hfv
  · exact hxs fv hfv

end VLean.FamilySoundness.NestedRelaxedConstantGuards
