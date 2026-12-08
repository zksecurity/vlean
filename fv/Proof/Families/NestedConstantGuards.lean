import Proof.Families.NestedStagedTypes
import Proof.Families.NestedLiteralConstant
import Proof.Families.NestedPublicWalkBridge
import Proof.TermAdmission.PublicPointModel
import Proof.Families.NestedLiteralRules

/-!
# The declaration guards of the block's constants

`ConstantSyntax` (the guards of a constant check other than its typing) for a constant of the
public block, at the environment it is checked in, from

* the stored syntax bounds of its raw type (`Syntax`), which give the loose-variable, free-variable
  and level-parameter guards of the translated type;
* a literal derivation of its type in the stage view, transported to the actual stage environment
  by a renamed lookup, which gives that every constant of the type resolves;
* that its internal name has a positive numeric root, which keeps it off every name the checker
  reserves (the `Nat` operations, the reduce operations, `sorryAx`, the literal-support names);
* that its internal name is vacant in the environment it is checked in.

Nothing here runs the checker, and no kind or capability of a stored constant is read.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedConstantGuards
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.Core.Families.Nested.PublicCheck (Syntax encode)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups)
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)

/-! ## The syntax guards of a translated type -/

theorem syntax_guards (nm : Names) (ps : List ConLeche.Name) (t : Expr) (h : Syntax ps.length t) :
    (term (declarationNames nm ps) id t).hasFvar = false ∧
    (term (declarationNames nm ps) id t).looseBVarsBounded 0 = true ∧
    (term (declarationNames nm ps) id t).allLevelParamsDefined ps = true := by
  obtain ⟨lbr, fvb, lpb⟩ := h
  refine ⟨?_, ?_, VLean.TermAdmission.termLevelsDefined nm ps t lpb⟩
  · clear lbr lpb
    induction t <;> simp_all [Expr.fvb, term, ConLeche.Expr.hasFvar]
  · exact ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm, lbr]; exact Nat.le_refl _)

/-! ## Resolution from a literal derivation -/

/-- Resolution of the constants, free-variable annotations and literals ignored (a literal never
occurs in a literal derivation). -/
def crNf (env : ConLeche.Env) : ConLeche.Expr → Bool
  | .bvar _ | .sort _ | .fvar _ _ => true
  | .const n _ => (env.find? n).isSome
  | .app f a => crNf env f && crNf env a
  | .lam ty b | .forallE ty b => crNf env ty && crNf env b
  | .lit _ | .letE .. | .proj .. => false

theorem crNf_of_instantiate1 {env : ConLeche.Env} {v : ConLeche.Expr} :
    ∀ (e : ConLeche.Expr) (k : Nat), crNf env (e.instantiate1 v k) = true → crNf env e = true := by
  intro e
  induction e with
  | bvar i => intro k h; rfl
  | sort u => intro k h; rfl
  | fvar i t => intro k h; rfl
  | const c us => intro k h; simpa [ConLeche.Expr.instantiate1, crNf] using h
  | lit l => intro k h; simp [ConLeche.Expr.instantiate1, crNf] at h
  | app f a ihf iha =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crNf, Bool.and_eq_true] at h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crNf, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crNf, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v' b iht ihv ihb =>
    intro k h
    simp [ConLeche.Expr.instantiate1, crNf] at h
  | proj s i e ih =>
    intro k h
    simp [ConLeche.Expr.instantiate1, crNf] at h

theorem literalInfer_crNf {env : ConLeche.Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty) :
    crNf env e = true := by
  induction h with
  | sort d u => rfl
  | fvar d i ty scope => rfl
  | const d n us ci stored arity => simp [crNf, stored]
  | app d f a dom body fn arg ihf iha => simp [crNf, ihf, iha]
  | pi d dom body u v domain range ihd ihr =>
    simp [crNf, ihd, crNf_of_instantiate1 _ _ ihr]
  | lam d dom body ty u domain range ihd ihr =>
    simp [crNf, ihd, crNf_of_instantiate1 _ _ ihr]

theorem constsResolve_of_crNf {env : ConLeche.Env} :
    ∀ (e : ConLeche.Expr), crNf env e = true → e.hasFvar = false → e.constsResolve env = true := by
  intro e
  induction e <;> intro h hf <;>
    simp_all [crNf, ConLeche.Expr.hasFvar, ConLeche.Expr.constsResolve]

/-- **A closed literally typed term resolves.** -/
theorem constsResolve_of_infer {env : ConLeche.Env} {e ty : ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env 0 e ty)
    (hf : e.hasFvar = false) : e.constsResolve env = true :=
  constsResolve_of_crNf e (literalInfer_crNf h) hf

/-! ## The reserved names -/

open VLean.TermAdmission (rootNumber)

/-- **A name with a positive numeric root is none of the checker's reserved names.** -/
theorem guards_of_root (name : ConLeche.Name) (lps : List ConLeche.Name) (ty : ConLeche.Expr)
    (h : rootNumber name ≠ 0) :
    ConLeche.natOpName name = false ∧ ConLeche.reduceOpNames.contains name = false ∧
      ConLeche.sorryAxNameAt name = false ∧
      ConLeche.litShapeOk (.axiomInfo ⟨name, lps, ty⟩) = true := by
  have ne : ∀ a, rootNumber a = 0 → name ≠ a := fun a ha e => h (e ▸ ha)
  have zeroOp : ∀ a ∈ ConLeche.natOpNames, rootNumber a = 0 := by decide
  have zeroDiv : ∀ a ∈ ConLeche.natDivModNames, rootNumber a = 0 := by decide
  have zeroRed : ∀ a ∈ ConLeche.reduceOpNames, rootNumber a = 0 := by decide
  have notMem {l : List ConLeche.Name} (z : ∀ a ∈ l, rootNumber a = 0) : l.contains name = false := by
    cases hc : l.contains name
    · rfl
    · exact absurd (z _ (List.contains_iff_mem.mp hc)) h
  refine ⟨?_, notMem zeroRed, ?_, ?_⟩
  · unfold ConLeche.natOpName
    rw [notMem zeroOp, notMem zeroDiv]; rfl
  · unfold ConLeche.sorryAxNameAt
    exact beq_false_of_ne (ne _ (by decide))
  · have n1 : name ≠ ConLeche.natName := ne _ (by decide)
    have n2 : name ≠ ConLeche.natZeroName := ne _ (by decide)
    have n3 : name ≠ ConLeche.natSuccName := ne _ (by decide)
    have n4 : name ≠ ConLeche.stringName := ne _ (by decide)
    have n5 : name ≠ ConLeche.stringOfListName := ne _ (by decide)
    have n6 : name ≠ ConLeche.listName := ne _ (by decide)
    have n7 : name ≠ ConLeche.listNilName := ne _ (by decide)
    have n8 : name ≠ ConLeche.listConsName := ne _ (by decide)
    have n9 : name ≠ ConLeche.charName := ne _ (by decide)
    have n10 : name ≠ ConLeche.charOfNatName := ne _ (by decide)
    simp [ConLeche.litShapeOk, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
      n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]

/-! ## One constant -/

/-- **The guards and the typing of a block constant at the environment it is checked in.** Its type
is literally typed in the stage view, the view's lookups are renamed into the environment, the type
is within its universe names, and its internal name is vacant there and has a positive root. -/
theorem constantSyntax_of_infer {T view : ConLeche.Env} (n : Names) (r : ConLeche.Name → ConLeche.Name)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)
    (hv : InstRenamedLookups r view T) (c : Constant) (ps : List ConLeche.Name) (hps : ps.Nodup)
    (bound : Syntax ps.length c.type) (u : ConLeche.Level)
    (typed : PublicCheck.Infer view 0 (encode ps c.type) (.sort u))
    (fresh : T.find? (n.constant c.index) = none) (root : rootNumber (n.constant c.index) ≠ 0) :
    ConstantSyntax T (c.translate n ps) ∧
      VLean.FamilySoundness.NestedLiteralInference.LiteralInfer T 0 (c.translate n ps).type (.sort u) := by
  have lit := VLean.Core.Families.Nested.PublicCheck.Infer.toLiteral typed
  have ren := VLean.FamilySoundness.NestedLiteralRename.literalInferI_rename hv lit
  have e1 : VLean.TermAdmission.PublicRename.renameExpr r id (encode ps c.type) =
      term (declarationNames n ps) id c.type :=
    VLean.FamilySoundness.NestedSourceEnv.rename_term r PublicCheck.indexNames n hr ps c.type
  have e2 : VLean.TermAdmission.PublicRename.renameExpr r id (.sort u) = .sort u := by
    simp [VLean.TermAdmission.PublicRename.renameExpr,
      VLean.FamilySoundness.NestedLiteralRename.renameLevel_id]
  rw [e1, e2] at ren
  obtain ⟨fv, lb, df⟩ := syntax_guards n ps c.type bound
  obtain ⟨g1, g2, g3, g4⟩ := guards_of_root (n.constant c.index) ps
    (term (declarationNames n ps) id c.type) root
  exact ⟨⟨fresh, g1, g2, g3, g4, hps, lb, fv, df, constsResolve_of_infer ren fv⟩, ren⟩

/-! ## The block's constants at their stages -/

open VLean.FamilySoundness.NestedStagedTypes
open VLean.FamilySoundness.NestedPublicShape (shapeAt)
open VLean.FamilySoundness.NestedLiteralInference (LiteralInfer)
open VLean.Core.Admission VLean.TermAdmission

section Stages
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {src : PublicCheck.Sources before groups} {w : PublicCheck.Witness} {after : Context}
  (cert : PublicCheck.PublicCertificate roles groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
  {a : Nat → List Nat → V} {base : ConLeche.Env}
  (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)
  (vacant : ∀ c ∈ p.constants, s.env.find? (n.constant c.index) = none)
  (root : ∀ c ∈ p.constants, rootNumber (n.constant c.index) ≠ 0)

include cert hr in
/-- The prefix environment reads the source table's types renamed. -/
theorem sources_lookups : InstRenamedLookups r src.environment s.env :=
  VLean.FamilySoundness.NestedSourceView.instRenamedLookups_of_typeLookup
    (VLean.FamilySoundness.NestedSourcesBridge.sources_sourceView src)
    (fun c ar q t h => s.agreements.environment.typeLookup c ar q t h) r hr

include cert inj hr vacant root in
/-- **The formers' guards and typing**, at the prefix environment. -/
theorem formers_guards : ∀ c ∈ Fc p, ConstantSyntax s.env (c.translate n (familyFormals p.original.numUniverses)) ∧
    ∃ u, LiteralInfer s.env 0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u) := by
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
  have typed' : PublicCheck.Infer src.environment 0
      (encode (PublicCheck.formals p.original.numUniverses) e.constant.type) (.sort u) := by
    rw [← hmc]; exact typed
  have mem : e.constant ∈ p.constants := Fc_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨g, t⟩ := constantSyntax_of_infer n r hr (sources_lookups cert n s r hr) e.constant
    (PublicCheck.formals p.original.numUniverses)
    (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _)
    (by
      rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
      exact cert.bounds.1 e (List.mem_append_left _ he)) u typed' (vacant _ mem) (root _ mem)
  exact ⟨g, u, t⟩

include cert inj hr root in
/-- **The constructors' guards and typing**, at an environment reading the former view's types. -/
theorem ctors_guards (T : ConLeche.Env) (hv : InstRenamedLookups r (PublicCheck.formerView src p) T)
    (fresh : ∀ c ∈ Cc p, T.find? (n.constant c.index) = none) :
    ∀ c ∈ Cc p, ConstantSyntax T (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, LiteralInfer T 0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u) := by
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
  have typed' : PublicCheck.Infer (PublicCheck.formerView src p) 0
      (encode (PublicCheck.formals p.original.numUniverses) e.constant.type) (.sort u) := by
    rw [← hkc]; exact typed
  have mem : e.constant ∈ p.constants := Cc_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨g, t⟩ := constantSyntax_of_infer n r hr hv e.constant
    (PublicCheck.formals p.original.numUniverses)
    (VLean.FamilySoundness.NestedSourcesBridge.formals_nodup _)
    (by
      rw [VLean.FamilySoundness.NestedSourcesBridge.formals_length]
      exact cert.bounds.1 e (List.mem_append_right _ he)) u typed' (fresh _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    (root _ mem)
  exact ⟨g, u, t⟩

include cert inj hr root in
/-- **The recursors' guards and typing**, at an environment reading the constructor view's types. -/
theorem recs_guards (T : ConLeche.Env) (hv : InstRenamedLookups r (PublicCheck.ctorView src p) T)
    (fresh : ∀ c ∈ Rc p, T.find? (n.constant c.index) = none) :
    ∀ c ∈ Rc p, ConstantSyntax T (c.translate n p.original.recFormals) ∧
      ∃ u, LiteralInfer T 0 (c.translate n p.original.recFormals).type (.sort u) := by
  intro c hc
  obtain ⟨rr, hr', rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr'
  obtain ⟨rc, hrc, hcv⟩ : ∃ rc ∈ (PublicCheck.shape p w.sort).recs,
      rc.cvR = PublicCheck.encodeConstant (PublicCheck.recursorFormals p.original) rr.constant :=
    ⟨_, by
      simp only [PublicCheck.shape]
      exact List.mem_map.mpr ⟨(rr, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, rfl⟩, rfl⟩
  obtain ⟨u, typed⟩ := cert.recursorsTyped rc hrc
  rw [hcv] at typed
  have mem : rr.constant ∈ p.constants := Rc_mem (List.mem_map.mpr ⟨rr, hr', rfl⟩)
  obtain ⟨g, t⟩ := constantSyntax_of_infer n r hr hv rr.constant
    (PublicCheck.recursorFormals p.original) (recursorFormals_nodup _)
    (by rw [recursorFormals_length]; exact (cert.bounds.2 rr hr').1) u typed
    (fresh _ (List.mem_map.mpr ⟨rr, hr', rfl⟩)) (root _ mem)
  exact ⟨g, u, t⟩

include cert inj in
theorem idx_disjoint_FC : ∀ c ∈ Cc p, ∀ cv ∈ FCV n p, cv.name ≠ n.constant c.index := by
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
theorem idx_disjoint_FCR : ∀ c ∈ Rc p, ∀ cv ∈ FCV n p ++ CCV n p, cv.name ≠ n.constant c.index := by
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
is literally typed there. -/
theorem block_guards (sort : ConLeche.Level) (isRec : Bool) :
    (∀ c ∈ Fc p, ConstantSyntax s.env (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, LiteralInfer s.env 0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u)) ∧
    (∀ c ∈ Cc p, ConstantSyntax (VLean.FamilySoundness.NestedLiteralPass.formerEnv s.env
        (shapeAt n p w.sort) sort isRec) (c.translate n (familyFormals p.original.numUniverses)) ∧
      ∃ u, LiteralInfer (VLean.FamilySoundness.NestedLiteralPass.formerEnv s.env
        (shapeAt n p w.sort) sort isRec)
        0 (c.translate n (familyFormals p.original.numUniverses)).type (.sort u)) ∧
    (∀ c ∈ Rc p, ConstantSyntax (VLean.FamilySoundness.NestedLiteralBlock.ctorEnv s.env
        (shapeAt n p w.sort) sort) (c.translate n p.original.recFormals) ∧
      ∃ u, LiteralInfer (VLean.FamilySoundness.NestedLiteralBlock.ctorEnv s.env
        (shapeAt n p w.sort) sort) 0 (c.translate n p.original.recFormals).type (.sort u)) := by
  refine ⟨formers_guards cert n inj s r hr vacant root, ?_, ?_⟩
  · refine ctors_guards cert n inj r hr root _
      (formerView_lookups cert n inj s r hr sort isRec) ?_
    intro c hc
    rw [(former_pushed n s (p := p) (w := w) sort isRec).old (idx_disjoint_FC cert n inj c hc)]
    exact vacant _ (Cc_mem hc)
  · refine recs_guards cert n inj r hr root _ (ctorView_lookups cert n inj s r hr sort) ?_
    intro c hc
    rw [(ctor_pushed n s (p := p) (w := w) sort).old (idx_disjoint_FCR cert n inj c hc)]
    exact vacant _ (Rc_mem hc)

end Stages

/-! ## The internal names of a nested block's constants -/

theorem root_of_historyNames {xs : List Declaration} {Γ : Context} {p : PublicBlock}
    (h : Admits xs Γ) (seen : Declaration.nested p ∈ xs) (aux : List ConLeche.Name) :
    ∀ c ∈ p.constants, rootNumber ((historyNames xs aux).constant c.index) ≠ 0 := by
  intro c hc
  have present : (c.index, c.name) ∈ (Declaration.nested p).constants :=
    List.mem_map_of_mem (f := fun x : Constant => (x.index, x.name)) hc
  rw [historyNamesNested h seen present aux, rootNumber_scoped]
  simp [nestedNameRoot]

theorem vacant_of_historyNames {V : Type _} [ConLeche.SetTheory V] {xs prior : List Declaration}
    {Γ : Context} {before : Context} {a : Nat → List Nat → V} {base : ConLeche.Env} {p : PublicBlock}
    (h : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (s : HistoryModel V prior before (historyNames xs (base.consts.map (·.name))) a base)
    (fresh : ∀ c ∈ p.constants, Fresh before c.index) :
    ∀ c ∈ p.constants, s.env.find? ((historyNames xs (base.consts.map (·.name))).constant c.index) = none := by
  intro c hc
  have present : (c.index, c.name) ∈ (Declaration.nested p).constants :=
    List.mem_map_of_mem (f := fun x : Constant => (x.index, x.name)) hc
  rw [s.scope c.index (fresh c hc)]
  exact historyNamesNestedVacant h seen present base

end VLean.FamilySoundness.NestedConstantGuards
