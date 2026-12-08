import Proof.Families.NestedGeneratorRename
import Proof.Families.NestedLiteralWalk
import Proof.Families.NestedLiteralRules

/-!
# Literal certificates transport along a renaming of constants

A literal typing, an inert weak-head normal form and a spine typing of one environment are
literal in a second environment whose lookups are the renamed lookups, pointwise (no equality of
environments). The renaming keeps universe parameters; it maps the constants of the kernel's
records, including an inductive's capabilities (`all`, `ctors`), a constructor's family and a
recursor's rules, unlike `PublicRename.renameConstantInfo`, which keeps the capabilities for the
model's reading.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedLiteralRename
open ConLeche VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedGeneratorRename VLean.Families.NestedLiteralWhnf
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralKeys

/-! ## The kernel's renaming of a stored constant -/

theorem renameLevel_id (l : Level) : renameLevel id l = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [renameLevel, ih]
  | max a b iha ihb => simp [renameLevel, iha, ihb]
  | imax a b iha ihb => simp [renameLevel, iha, ihb]
  | param n => rfl

theorem renameLevels_id (us : List Level) : us.map (renameLevel id) = us := by
  rw [List.map_congr_left (g := id) (fun l _ => renameLevel_id l)]
  exact List.map_id _

theorem renameConstantVal_id (c : Name → Name) (v : ConstantVal) :
    renameConstantVal c id v = ⟨c v.name, v.levelParams, renameExpr c id v.type⟩ := by
  simp [renameConstantVal]

def renameIndCaps (c : Name → Name) (k : IndCaps) : IndCaps :=
  { k with all := k.all.map c, ctors := k.ctors.map c }

/-- The renamed stored constant, capabilities included. -/
def kernelRenameConstantInfo (c : Name → Name) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo (renameConstantVal c id v)
  | .defnInfo v e h => .defnInfo (renameConstantVal c id v) (renameExpr c id e) h
  | .thmInfo v => .thmInfo (renameConstantVal c id v)
  | .indInfo v caps => .indInfo (renameConstantVal c id v) (renameIndCaps c caps)
  | .ctorInfo v np nf ind => .ctorInfo (renameConstantVal c id v) np nf (c ind)
  | .recInfo v mI rP k rules =>
    .recInfo (renameConstantVal c id v) mI rP k (rules.map (renameRecRule c id))

theorem kernelRename_toConstantVal (c : Name → Name) (ci : ConstantInfo) :
    (kernelRenameConstantInfo c ci).toConstantVal = renameConstantVal c id ci.toConstantVal := by
  cases ci <;> rfl

theorem kernelRename_inertKind (c : Name → Name) {ci : ConstantInfo} (h : InertKind ci) :
    InertKind (kernelRenameConstantInfo c ci) := by
  cases ci <;> simp_all [InertKind, kernelRenameConstantInfo]

/-! ## Level instantiation commutes -/

theorem renameExpr_instantiateLevelParams (c : Name → Name) (ks : List Name) (us : List Level) :
    ∀ e : Expr, renameExpr c id (e.instantiateLevelParams ks us) =
      (renameExpr c id e).instantiateLevelParams ks us
  | .bvar i => rfl
  | .fvar i t => by simp [renameExpr, Expr.instantiateLevelParams, renameExpr_instantiateLevelParams c ks us t]
  | .sort l => by simp [renameExpr, Expr.instantiateLevelParams, renameLevel_id]
  | .const n vs => by
    simp [renameExpr, Expr.instantiateLevelParams, renameLevel_id, List.map_map, Function.comp_def]
  | .app f a => by
    simp [renameExpr, Expr.instantiateLevelParams, renameExpr_instantiateLevelParams c ks us f,
      renameExpr_instantiateLevelParams c ks us a]
  | .lam t b => by
    simp [renameExpr, Expr.instantiateLevelParams, renameExpr_instantiateLevelParams c ks us t,
      renameExpr_instantiateLevelParams c ks us b]
  | .forallE t b => by
    simp [renameExpr, Expr.instantiateLevelParams, renameExpr_instantiateLevelParams c ks us t,
      renameExpr_instantiateLevelParams c ks us b]
  | .letE t v b => by
    simp [renameExpr, Expr.instantiateLevelParams, renameExpr_instantiateLevelParams c ks us t,
      renameExpr_instantiateLevelParams c ks us v, renameExpr_instantiateLevelParams c ks us b]
  | .lit l => rfl
  | .proj s i e => by
    simp [renameExpr, Expr.instantiateLevelParams, renameExpr_instantiateLevelParams c ks us e]

/-! ## Literal typing -/

/-- The environments' lookups correspond pointwise under the renaming. -/
def RenamedLookups (c : Name → Name) (env env' : Env) : Prop :=
  ∀ n ci, env.find? n = some ci → env'.find? (c n) = some (kernelRenameConstantInfo c ci)

theorem literalInfer_rename {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env')
    {d : Nat} {e ty : Expr} (h : LiteralInfer env d e ty) :
    LiteralInfer env' d (renameExpr c id e) (renameExpr c id ty) := by
  induction h with
  | sort d u => simpa [renameExpr, renameLevel_id] using LiteralInfer.sort (env := env') d u
  | fvar d i ty scope => exact LiteralInfer.fvar d i (renameExpr c id ty) scope
  | const d n us ci stored arity =>
    have hci := hl n ci stored
    have := LiteralInfer.const (env := env') d (c n) us (kernelRenameConstantInfo c ci) hci
      (by rw [kernelRename_toConstantVal]; simpa [renameConstantVal] using arity)
    rw [kernelRename_toConstantVal] at this
    simpa [renameExpr, renameLevels_id, renameConstantVal, renameExpr_instantiateLevelParams] using this
  | app d f a dom body fn arg ihf iha =>
    have := LiteralInfer.app (env := env') d _ _ _ _ ihf iha
    simpa [renameExpr, renameExpr_instantiate1] using this
  | pi d dom body u v domain range ihd ihr =>
    have ihd' : LiteralInfer env' d (renameExpr c id dom) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using ihd
    have ihr' : LiteralInfer env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (.sort v) := by
      simpa [renameExpr, renameExpr_instantiate1, renameLevel_id] using ihr
    have := LiteralInfer.pi (env := env') d _ _ u v ihd' ihr'
    simpa [renameExpr, renameLevel_id] using this
  | lam d dom body ty u domain range ihd ihr =>
    have ihd' : LiteralInfer env' d (renameExpr c id dom) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using ihd
    have ihr' : LiteralInfer env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (renameExpr c id ty) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := LiteralInfer.lam (env := env') d _ _ _ u ihd' ihr'
    simpa [renameExpr, renameExpr_abstract1] using this

/-! ## Inert weak-head normal forms -/

/-- The renaming keeps the names the head of an inert spine could be mistaken for a `Nat`
operation by, at the finitely many stored inert constants: it never maps a non-operation name
to one of the fifteen. -/
def AvoidsNatOps (c : Name → Name) (env : Env) : Prop :=
  ∀ n ci, env.find? n = some ci → InertKind ci → ¬NatOpName n → ¬NatOpName (c n)

theorem inertSpine_rename {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env')
    (hn : AvoidsNatOps c env) {n : Name} {us : List Level} {e : Expr}
    (h : InertSpine env n us e) : InertSpine env' (c n) us (renameExpr c id e) := by
  induction h with
  | const ci found kind notNat =>
    have := InertSpine.const (env := env') (c n) us (kernelRenameConstantInfo c ci) (hl n ci found)
      (kernelRename_inertKind c kind) (hn n ci found kind notNat)
    simpa [renameExpr, renameLevels_id] using this
  | app h a ih => exact .app ih (renameExpr c id a)

theorem fvarSpine_rename (c : Name → Name) {e : Expr} (h : FvarSpine e) :
    FvarSpine (renameExpr c id e) := by
  induction h with
  | fvar i ty => exact .fvar i (renameExpr c id ty)
  | app _ a ih => exact .app ih (renameExpr c id a)

theorem literalWhnf_rename {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env')
    (hn : AvoidsNatOps c env) {e : Expr} (h : LiteralWhnf env e) :
    LiteralWhnf env' (renameExpr c id e) := by
  cases h with
  | sort u => simpa [renameExpr, renameLevel_id] using LiteralWhnf.sort (env := env') u
  | forallE a b => exact .forallE _ _
  | lam a b => exact .lam _ _
  | lit l => exact .lit l
  | fvar i t => exact .fvar i _
  | spine hs => exact .spine (inertSpine_rename hl hn hs)

theorem WalkWhnf.rename {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env')
    (hn : AvoidsNatOps c env) {e : Expr} (h : WalkWhnf env e) :
    WalkWhnf env' (renameExpr c id e) := by
  rcases h with h | h
  · exact Or.inl (literalWhnf_rename hl hn h)
  · exact Or.inr (fvarSpine_rename c h)

/-! ## Spine typing -/

theorem SpineTyped.rename {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env')
    {d : Nat} {t : Expr} {ds : List Expr} (h : SpineTyped env d t ds) :
    SpineTyped env' d (renameExpr c id t) (ds.map (renameExpr c id)) := by
  induction h with
  | nil t => exact .nil _
  | cons ty body a as arg rest ih =>
    have := SpineTyped.cons (env := env') (d := d) (renameExpr c id ty) (renameExpr c id body)
      (renameExpr c id a) (as.map (renameExpr c id)) (literalInfer_rename hl arg) (by
        simpa [renameExpr_instantiate1] using ih)
    simpa [renameExpr] using this

/-! ## Family keys -/

theorem formerResSort_rename (c : Name → Name) (ty : Expr) :
    formerResSort (renameExpr c id ty) = formerResSort ty := by
  unfold formerResSort
  rw [renameExpr_piResult]
  generalize ty.piResult = r
  cases r <;> simp [renameExpr, renameLevel_id]

theorem formerDefHeaded_rename (c : Name → Name) (cv : ConstantVal) :
    formerDefHeaded (renameConstantVal c id cv) = formerDefHeaded cv := by
  simp [formerDefHeaded, renameConstantVal, formerResSort_rename]

/-- **A family at a key, typed literally, transports**: the context's lookups correspond
pointwise to the renamed context's, and the environment's to the renamed environment's. -/
theorem familyKeyLit_rename {c : Name → Name} {env env' : Env} {ctx ctx' : NestCtx}
    (hctx : ∀ n ci, ctx.find? n = some ci → ctx'.find? (c n) = some (kernelRenameConstantInfo c ci))
    (hl : RenamedLookups c env env') {d : Nat} {n : Name} {us : List Level} {ds : List Expr}
    (h : FamilyKeyLit ctx env d n us ds) :
    FamilyKeyLit ctx' env' d (c n) us (ds.map (renameExpr c id)) := by
  obtain ⟨cv, caps, found, arity, shows, typed⟩ := h
  refine ⟨renameConstantVal c id cv, renameIndCaps c caps, hctx n _ found, ?_, ?_, ?_⟩
  · simpa [renameConstantVal] using arity
  · rw [formerDefHeaded_rename]; exact shows
  · have := SpineTyped.rename hl typed
    simpa [renameConstantVal, renameExpr_instantiateLevelParams] using this

/-! ## Weak lookups: only the specialized types and the arity -/

/-- **The leaf lookups of a literal typing**: a stored constant has a target counterpart of the
same level arity whose type, specialized at any levels of that arity, is the renamed specialized
type. The two level-parameter lists may differ. -/
def InstRenamedLookups (c : Name → Name) (env env' : Env) : Prop :=
  ∀ n ci, env.find? n = some ci → ∃ ci', env'.find? (c n) = some ci' ∧
    ci'.toConstantVal.levelParams.length = ci.toConstantVal.levelParams.length ∧
    ∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
      ci'.toConstantVal.type.instantiateLevelParams ci'.toConstantVal.levelParams us =
        renameExpr c id (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)

/-- The strong correspondence gives the weak one. -/
theorem RenamedLookups.toInst {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env') :
    InstRenamedLookups c env env' := by
  intro n ci found
  refine ⟨kernelRenameConstantInfo c ci, hl n ci found, ?_, ?_⟩
  · rw [kernelRename_toConstantVal]; simp [renameConstantVal]
  · intro us _
    rw [kernelRename_toConstantVal]
    simp [renameConstantVal, renameExpr_instantiateLevelParams]

theorem literalInferI_rename {c : Name → Name} {env env' : Env} (hl : InstRenamedLookups c env env')
    {d : Nat} {e ty : Expr} (h : LiteralInfer env d e ty) :
    LiteralInfer env' d (renameExpr c id e) (renameExpr c id ty) := by
  induction h with
  | sort d u => simpa [renameExpr, renameLevel_id] using LiteralInfer.sort (env := env') d u
  | fvar d i ty scope => exact LiteralInfer.fvar d i (renameExpr c id ty) scope
  | const d n us ci stored arity =>
    obtain ⟨ci', found', hlen, hinst⟩ := hl n ci stored
    have := LiteralInfer.const (env := env') d (c n) us ci' found' (by rw [hlen]; exact arity)
    rw [hinst us arity] at this
    simpa [renameExpr, renameLevels_id] using this
  | app d f a dom body fn arg ihf iha =>
    have := LiteralInfer.app (env := env') d _ _ _ _ ihf iha
    simpa [renameExpr, renameExpr_instantiate1] using this
  | pi d dom body u v domain range ihd ihr =>
    have ihd' : LiteralInfer env' d (renameExpr c id dom) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using ihd
    have ihr' : LiteralInfer env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (.sort v) := by
      simpa [renameExpr, renameExpr_instantiate1, renameLevel_id] using ihr
    have := LiteralInfer.pi (env := env') d _ _ u v ihd' ihr'
    simpa [renameExpr, renameLevel_id] using this
  | lam d dom body ty u domain range ihd ihr =>
    have ihd' : LiteralInfer env' d (renameExpr c id dom) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using ihd
    have ihr' : LiteralInfer env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (renameExpr c id ty) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := LiteralInfer.lam (env := env') d _ _ _ u ihd' ihr'
    simpa [renameExpr, renameExpr_abstract1] using this

/-- **The stored kind of inert heads**: a stored inert constant has a target counterpart of an inert
kind (its type, capabilities and rules may differ). -/
def KindRenamedLookups (c : Name → Name) (env env' : Env) : Prop :=
  ∀ n ci, env.find? n = some ci → InertKind ci → ∃ ci', env'.find? (c n) = some ci' ∧ InertKind ci'

theorem RenamedLookups.toKind {c : Name → Name} {env env' : Env} (hl : RenamedLookups c env env') :
    KindRenamedLookups c env env' := fun n ci found kind =>
  ⟨_, hl n ci found, kernelRename_inertKind c kind⟩

theorem inertSpineK_rename {c : Name → Name} {env env' : Env} (hl : KindRenamedLookups c env env')
    (hn : AvoidsNatOps c env) {n : Name} {us : List Level} {e : Expr}
    (h : InertSpine env n us e) : InertSpine env' (c n) us (renameExpr c id e) := by
  induction h with
  | const ci found kind notNat =>
    obtain ⟨ci', found', kind'⟩ := hl n ci found kind
    have := InertSpine.const (env := env') (c n) us ci' found' kind' (hn n ci found kind notNat)
    simpa [renameExpr, renameLevels_id] using this
  | app h a ih => exact .app ih (renameExpr c id a)

theorem literalWhnfK_rename {c : Name → Name} {env env' : Env} (hl : KindRenamedLookups c env env')
    (hn : AvoidsNatOps c env) {e : Expr} (h : LiteralWhnf env e) :
    LiteralWhnf env' (renameExpr c id e) := by
  cases h with
  | sort u => simpa [renameExpr, renameLevel_id] using LiteralWhnf.sort (env := env') u
  | forallE a b => exact .forallE _ _
  | lam a b => exact .lam _ _
  | lit l => exact .lit l
  | fvar i t => exact .fvar i _
  | spine hs => exact .spine (inertSpineK_rename hl hn hs)

theorem walkWhnfK_rename {c : Name → Name} {env env' : Env} (hl : KindRenamedLookups c env env')
    (hn : AvoidsNatOps c env) {e : Expr} (h : WalkWhnf env e) :
    WalkWhnf env' (renameExpr c id e) := by
  rcases h with h | h
  · exact Or.inl (literalWhnfK_rename hl hn h)
  · exact Or.inr (fvarSpine_rename c h)

theorem spineTypedI_rename {c : Name → Name} {env env' : Env} (hl : InstRenamedLookups c env env')
    {d : Nat} {t : Expr} {ds : List Expr} (h : SpineTyped env d t ds) :
    SpineTyped env' d (renameExpr c id t) (ds.map (renameExpr c id)) := by
  induction h with
  | nil t => exact .nil _
  | cons ty body a as arg rest ih =>
    have := SpineTyped.cons (env := env') (d := d) (renameExpr c id ty) (renameExpr c id body)
      (renameExpr c id a) (as.map (renameExpr c id)) (literalInferI_rename hl arg) (by
        simpa [renameExpr_instantiate1] using ih)
    simpa [renameExpr] using this

/-- **The family lookups of a context**: a stored inductive has a target counterpart of the same
arity, whose specialized type is the renamed one, and which shows its telescope when the source
does. -/
def IndRenamedLookups (c : Name → Name) (ctx ctx' : NestCtx) : Prop :=
  ∀ n cv caps, ctx.find? n = some (.indInfo cv caps) → ∃ cv' caps',
    ctx'.find? (c n) = some (.indInfo cv' caps') ∧ cv'.levelParams.length = cv.levelParams.length ∧
    (formerDefHeaded cv = false → formerDefHeaded cv' = false) ∧
    ∀ us : List Level, us.length = cv.levelParams.length →
      cv'.type.instantiateLevelParams cv'.levelParams us =
        renameExpr c id (cv.type.instantiateLevelParams cv.levelParams us)

theorem familyKeyLitI_rename {c : Name → Name} {env env' : Env} {ctx ctx' : NestCtx}
    (hctx : IndRenamedLookups c ctx ctx') (hl : InstRenamedLookups c env env') {d : Nat} {n : Name}
    {us : List Level} {ds : List Expr} (h : FamilyKeyLit ctx env d n us ds) :
    FamilyKeyLit ctx' env' d (c n) us (ds.map (renameExpr c id)) := by
  obtain ⟨cv, caps, found, arity, hshow, typed⟩ := h
  obtain ⟨cv', caps', found', hlen, hdef, hinst⟩ := hctx n cv caps found
  refine ⟨cv', caps', found', by rw [hlen]; exact arity, hdef hshow, ?_⟩
  have := spineTypedI_rename hl typed
  rw [← hinst us arity] at this
  exact this

end VLean.FamilySoundness.NestedLiteralRename
