import Proof.Families.NestedPublicWalkRun
import Proof.Families.NestedRootRename
import Proof.Families.NestedTypedRoot
import Proof.Families.NestedTypedSeeds
import Proof.Families.NestedPublicPositiveWalkEmbed
import Proof.Families.NestedPublicInferenceRun
import Proof.Families.NestedLiteralRules

/-!
# The raw root and seed certificates, transported to a typed certificate of the target

`RootCertAt`, `RootTeleAt` and `SeedCertAt` (`NestedPublicPositiveWalk`) are the root frame and the
outside seeds of the public positive walk. This module renames each along a constant renaming to the
proof's typed certificate at ANY target leaf judgments `Ty'`, `NF'`, `KT'`, the leaves being carried by
per-node callbacks: the typing (`InferAt`), the normalization (`NormalAt`) and the family keys
(`KeyAt`). The structural pieces (the context, the holes, the uniform-occurrence check, the fuel, the
constructor-telescope reading) are those of `NestedRootRename`; the walk is `walkAt_rename_typed`, and
the field typing of the abstracted constructors is renamed through `hTy`.

The source context's lookup (`find`, the container lookup) is independent of the view's, which types the
leaves: `FamilyLookups` is on `find`, `InstRenamedLookups` on the view, and the target's root context is
the renamed block's at the target's own lookup. `keyAt_typed_renamed` and the concrete corollaries give
the practical instance, `Ty' = TermInfer RunCmp`, `KT' = FamilyKeyTyped (TermInfer RunCmp) RunCmp`,
`NF' = RunNF`, each produced from the raw derivations.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicRootRename
open ConLeche VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedWalkNames
  VLean.FamilySoundness.NestedWalkContexts VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRowsRename
  VLean.FamilySoundness.NestedPublicGeneratorRename VLean.FamilySoundness.NestedRootRename
  VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedTypedWalk
  VLean.Families.NestedTypedRoot VLean.Families.NestedTypedSeeds
  VLean.FamilySoundness.NestedPublicWalkRun VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedPublicInferenceRun
  VLean.FamilySoundness.NestedPublicInferenceBridge VLean.FamilySoundness.NestedPublicNormalizationBridge
  VLean.FamilySoundness.NestedWrapperCompare

section Transport
variable {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
  {ps : List ConLeche.Name} {Ty' : Typing} {NF' : Normalization} {KT' : KeyTyping}
  {c : Name → Name} (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
  {view target : Env} {P P' : NestCtorNf → Prop}

include inj

/-- **The abstracted constructor's fields, typed**: the public field typing renames to the target's. -/
theorem fieldsAt_rename
    (hTy : ∀ d e t, PublicCheck.InferAt source stage ps view d e t →
      Ty' target d (renameExpr c id e) (renameExpr c id t))
    {isProp large : Bool} {s : ConLeche.Level} {nP : Nat} {fvs idx : List ConLeche.Expr}
    (h : PublicCheck.FieldsAt source stage ps view isProp large s nP fvs idx) :
    FieldsTyped Ty' target isProp large s nP (fvs.map (renameExpr c id)) (idx.map (renameExpr c id)) := by
  intro k fv read
  rw [List.getElem?_map] at read
  obtain ⟨old, oldAt, rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨u, typed, le, prop⟩ := h k old oldAt
  refine ⟨u, ?_, le, ?_⟩
  · rw [← renameExpr_fvarTypeD]
    simpa [renameExpr, renameLevel_id] using hTy _ _ _ typed
  · intro hp hl
    have contains : (idx.map (renameExpr c id)).contains (renameExpr c id old) = idx.contains old := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨x, hx, same⟩
        exact renameExpr_injective c inj same ▸ hx
      · intro hx; exact ⟨old, hx, rfl⟩
    rw [contains]
    exact prop hp hl

theorem absCtorAt_rename {ctx : NestCtx} (find' : Name → Option ConstantInfo)
    (hTy : ∀ d e t, PublicCheck.InferAt source stage ps view d e t →
      Ty' target d (renameExpr c id e) (renameExpr c id t))
    {ctor : ConstantVal × Nat} {nf : ConLeche.Expr}
    (h : PublicCheck.AbsCtorAt source stage ps view ctx ctor nf) :
    AbsCtorTyped Ty' target (renameCtx c find' ctx) (renameCtor c ctor) (renameExpr c id nf) := by
  obtain ⟨levels, xs, rest, opened, fields⟩ := h
  refine ⟨?_, xs.map (renameExpr c id), renameExpr c id rest, ?_, ?_⟩
  · simpa only [renameCtx, levelParamsDefined_rename] using levels
  · rw [renameCtx_hiAt]
    have hop := renameExpr_openPisAtFvars c id ctor.2 nf (ctx.hiAt 0)
    rw [opened] at hop
    exact hop.symm
  · rw [renameCtx_hiAt, renameCtx_sort]
    simpa only [List.map_nil] using fieldsAt_rename inj hTy fields

include hanon

theorem rootTeleAt_rename {ctx : NestCtx} (find' : Name → Option ConstantInfo)
    (hquot : QuotAvoid c ctx.find?) (hI : InstRenamedLookups c view target)
    (hTy : ∀ d e t, PublicCheck.InferAt source stage ps view d e t →
      Ty' target d (renameExpr c id e) (renameExpr c id t))
    (hNF : ∀ dep e w, PublicCheck.NormalAt stage ps view e w →
      NF' target dep (renameExpr c id e) (renameExpr c id w))
    (hKT : ∀ d C us ds, PublicCheck.KeyAt source stage ps view ctx d C us ds →
      KT' (renameCtx c find' ctx) target d (c C) us (ds.map (renameExpr c id)))
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    (hrow : ∀ e, P e → P' (renameNf c e)) {holes : List ConLeche.Expr} {ctor : ConstantVal × Nat}
    (h : PublicCheck.RootTeleAt source stage ps view P ctx holes ctor) :
    RootTeleTyped Ty' NF' KT' P' target (renameCtx c find' ctx) (holes.map (renameExpr c id))
      (renameCtor c ctor) := by
  obtain ⟨crest, m, ks, nds, cur, hcrest, walk, fields⟩ := h
  refine ⟨renameExpr c id crest, m, ks, nds.map (renameExpr c id), renameExpr c id cur, ?_, ?_, ?_⟩
  · simp only [renameCtx, renameCtor, renameConstantVal, List.map_id]
    rw [← renameExpr_instantiateLevelParams, crest_rename c inj, hcrest]
    rfl
  · simpa only [renameJR, List.map_nil, renameCtx_hiAt, renameCtor] using
      walkAt_rename_typed inj hanon hquot hI hTy hNF hKT hF hR hrow walk
  · have hf := absCtorAt_rename inj find' hTy fields
    simpa only [renameExpr_closeTelescope, renameCtx_hiAt] using hf

theorem seedCertAt_rename {ctx : NestCtx} (find' : Name → Option ConstantInfo)
    (hquot : QuotAvoid c ctx.find?) (hI : InstRenamedLookups c view target)
    (hTy : ∀ d e t, PublicCheck.InferAt source stage ps view d e t →
      Ty' target d (renameExpr c id e) (renameExpr c id t))
    (hNF : ∀ dep e w, PublicCheck.NormalAt stage ps view e w →
      NF' target dep (renameExpr c id e) (renameExpr c id w))
    (hKT : ∀ d C us ds, PublicCheck.KeyAt source stage ps view ctx d C us ds →
      KT' (renameCtx c find' ctx) target d (c C) us (ds.map (renameExpr c id)))
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    (hrow : ∀ e, P e → P' (renameNf c e)) {s : NestKey × Nat}
    (h : PublicCheck.SeedCertAt source stage ps view P ctx s) :
    SeedCertTyped Ty' NF' KT' P' target (renameCtx c find' ctx) (renameKey c s.1, s.2) := by
  obtain ⟨nI, cty, n, grp, inst, params, walk, head, fuel⟩ := h
  refine ⟨nI, renameExpr c id cty, n, renameGrp c grp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [renameCtx_hiAt] using nestInstLit_rename c inj hF inst.toNestInstLit
  · simpa only [renameKey, List.length_map] using params
  · simpa only [renameJR, List.map_nil, renameKey] using
      walkAt_rename_typed inj hanon hquot hI hTy hNF hKT hF hR hrow walk
  · cases grp with
    | nil =>
      have hc := congrArg c head
      change c .anonymous = c s.1.cname at hc
      change .anonymous = c s.1.cname
      rw [← hanon]
      exact hc
    | cons a rest => simpa [renameGrp, renameKey] using congrArg c head
  · simpa only [renameKey, List.foldl_map, Function.comp_def, fuel_rename] using fuel

/-- **The raw root certificate renames to a typed root certificate** of the target, at any leaf
judgments carried per node. The source's context lookup `find` is independent of the view's. -/
theorem rootCertAt_rename {p : BlockShape} {params holes : List ConLeche.Expr}
    (find : Name → Option ConstantInfo) (hquot : QuotAvoid c find)
    (hI : InstRenamedLookups c view target)
    (hTy : ∀ d e t, PublicCheck.InferAt source stage ps view d e t →
      Ty' target d (renameExpr c id e) (renameExpr c id t))
    (hNF : ∀ dep e w, PublicCheck.NormalAt stage ps view e w →
      NF' target dep (renameExpr c id e) (renameExpr c id w))
    (hKT : ∀ d C us ds, PublicCheck.KeyAt source stage ps view (p.nestCtx params find) d C us ds →
      KT' (renameCtx c target.find? (p.nestCtx params find)) target d (c C) us
        (ds.map (renameExpr c id)))
    (hF : FamilyLookups c find target.find?) (hR : ConstructorsResolve find)
    (hrow : ∀ e, P e → P' (renameNf c e))
    (h : PublicCheck.RootCertAt source stage ps view P p (p.nestCtx params find) params holes) :
    RootCertTyped Ty' NF' KT' P' target (renameBlockShape c p) (params.map (renameExpr c id))
      (holes.map (renameExpr c id)) := by
  constructor
  · obtain ⟨cv, body, head, opened⟩ := h.head
    refine ⟨renameConstantVal c id cv, renameExpr c id body, ?_, ?_⟩
    · rw [formers_rename, List.head?_map, head]
      rfl
    · have hp := renameExpr_openPisAtFvars c id p.nP cv.type 0
      rw [opened] at hp
      exact hp.symm
  · rw [nestCtx_rename c p params find target.find?, nestHoles_rename, h.holesRead]
    rfl
  · intro cs hcs ctor hc
    rw [memberCtors_rename] at hcs
    obtain ⟨oldcs, oldMem, rfl⟩ := List.mem_map.mp hcs
    obtain ⟨oldctor, oldAt, rfl⟩ := List.mem_map.mp hc
    rw [nestCtx_rename c p params find target.find?]
    change nestUniformOk (renameCtx c target.find? (p.nestCtx params find))
      (renameConstantVal c id oldctor.1) = true
    rw [uniform_rename c inj]
    exact h.uniform oldcs oldMem oldctor oldAt
  · intro cs hcs
    rw [memberCtors_rename] at hcs
    obtain ⟨oldcs, oldMem, rfl⟩ := List.mem_map.mp hcs
    obtain ⟨n, bound, walk⟩ := h.walk oldcs oldMem
    refine ⟨n, ?_, ?_⟩
    · intro ctor hc crest hcrest
      obtain ⟨oldctor, oldAt, rfl⟩ := List.mem_map.mp hc
      simp only [renameBlockShape_memberNames, renameBlockShape_lps, renameCtor,
        renameConstantVal, List.map_id] at hcrest
      rw [← renameExpr_instantiateLevelParams, crest_rename c inj] at hcrest
      obtain ⟨oldcrest, oldRead, rfl⟩ := Option.map_eq_some_iff.mp hcrest
      rw [fuel_rename]
      exact bound oldctor oldAt oldcrest oldRead
    · rw [nestCtx_rename c p params find target.find?]
      simpa only [renameJR, List.map_nil, renameBlockShape_lps, renameBlockShape_memberNames,
        renameCtx_hiAt] using walkAt_rename_typed (stage := stage) (ps := ps) inj hanon hquot hI hTy
          hNF hKT hF hR hrow walk
  · intro cs hcs ctor hc
    rw [memberCtors_rename] at hcs
    obtain ⟨oldcs, oldMem, rfl⟩ := List.mem_map.mp hcs
    obtain ⟨oldctor, oldAt, rfl⟩ := List.mem_map.mp hc
    rw [nestCtx_rename c p params find target.find?]
    exact rootTeleAt_rename inj hanon target.find? hquot hI hTy hNF hKT hF hR hrow
      (h.fields oldcs oldMem oldctor oldAt)

end Transport

section Practical
variable {V : Type _} [ConLeche.SetTheory V] {source : VLean.Core.Environment}
  {stage : VLean.Core.Families.Context} {ps : List ConLeche.Name} {view oldEnv target : Env}
  {r : ConLeche.Name → ConLeche.Name} {n0 : VLean.CoreSoundness.Names}

/-- **A public family key is a typed family key of the target** (`FamilyKeyTyped` at
`TermInfer RunCmp`), at the renamed context's lookup. -/
theorem keyAt_typed_renamed {find' : ConLeche.Name → Option ConstantInfo} {ctx : NestCtx}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n0.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target) (hF : FamilyLookups r ctx.find? find')
    {d : Nat} {C : ConLeche.Name} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : PublicCheck.KeyAt source stage ps view ctx d C us ds) :
    FamilyKeyTyped (TermInfer RunCmp) RunCmp (renameCtx r find' ctx) target d (r C) us
      (ds.map (renameExpr r id)) := by
  obtain ⟨cv, caps, found, arity, shows, spine⟩ := h
  obtain ⟨caps', hfind, -, -, -⟩ := hF.former C cv caps found
  have sp := spineAt_translate model agree keep hr types defs notZero rigid inert spine
  refine ⟨renameConstantVal r id cv, caps', hfind, ?_, ?_, ?_⟩
  · simpa [renameConstantVal] using arity
  · rw [formerDefHeaded_rename]; exact shows
  · simpa [renameConstantVal, renameExpr_instantiateLevelParams] using sp

/-- The public typing, at the target, is `TermInfer RunCmp`. -/
theorem inferAt_termInfer
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n0.constant i)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    {d : Nat} {e ty : ConLeche.Expr} (h : PublicCheck.InferAt source stage ps view d e ty) :
    TermInfer RunCmp target d (renameExpr r id e) (renameExpr r id ty) :=
  VLean.FamilySoundness.NestedViewInference.viewInfer_translate (cmp' := RunCmp) model agree keep hr
    types (publicCmp_renamed types defs notZero rigid) (publicNF_renamed inert) (inferAt_viewInfer h)

/-- **The raw root certificate, at the target, is a typed root certificate at the actual leaves**:
`TermInfer RunCmp` typing, `RunNF` normalization, `FamilyKeyTyped (TermInfer RunCmp) RunCmp` keys. -/
theorem rootCertAt_typed {P P' : NestCtorNf → Prop} {p : BlockShape} {params holes : List ConLeche.Expr}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n0.constant i)
    (inj : Function.Injective r) (hanon : r .anonymous = .anonymous)
    (find : ConLeche.Name → Option ConstantInfo) (hquot : QuotAvoid r find)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    (hF : FamilyLookups r find target.find?) (hR : ConstructorsResolve find)
    (hrow : ∀ e, P e → P' (renameNf r e))
    (h : PublicCheck.RootCertAt source stage ps view P p (p.nestCtx params find) params holes) :
    RootCertTyped (TermInfer RunCmp) RunNF (FamilyKeyTyped (TermInfer RunCmp) RunCmp) P' target
      (renameBlockShape r p) (params.map (renameExpr r id)) (holes.map (renameExpr r id)) :=
  rootCertAt_rename inj hanon find hquot types
    (fun _ _ _ hi => inferAt_termInfer model agree keep hr types defs notZero rigid inert hi)
    (fun dep _ _ hn eager => normalAt_whnf inert defs (fun nf rg => rigid nf rg dep) hn eager)
    (fun _ _ _ _ hk => keyAt_typed_renamed model agree keep hr types defs notZero rigid inert hF hk)
    hF hR hrow h

/-- **A raw seed certificate, at the target, is a typed seed certificate at the actual leaves.** -/
theorem seedCertAt_typed {P P' : NestCtorNf → Prop} {ctx : NestCtx}
    {find' : ConLeche.Name → Option ConstantInfo} {s : NestKey × Nat}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n0 oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → target.find? name = some ci)
    (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n0.constant i)
    (inj : Function.Injective r) (hanon : r .anonymous = .anonymous) (hquot : QuotAvoid r ctx.find?)
    (types : InstRenamedLookups r view target) (defs : SpecializedDefs r view target)
    (notZero : ∀ C cv value hint, view.find? C = some (.defnInfo cv value hint) → r C ≠ natZeroName)
    (rigid : ∀ T, PublicCheck.EncodedRigid stage ps T → ∀ d, TRigid target d (renameExpr r id T))
    (inert : InertCallback stage ps r target)
    (hF : FamilyLookups r ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    (hrow : ∀ e, P e → P' (renameNf r e))
    (h : PublicCheck.SeedCertAt source stage ps view P ctx s) :
    SeedCertTyped (TermInfer RunCmp) RunNF (FamilyKeyTyped (TermInfer RunCmp) RunCmp) P' target
      (renameCtx r find' ctx) (renameKey r s.1, s.2) :=
  seedCertAt_rename inj hanon find' hquot types
    (fun _ _ _ hi => inferAt_termInfer model agree keep hr types defs notZero rigid inert hi)
    (fun dep _ _ hn eager => normalAt_whnf inert defs (fun nf rg => rigid nf rg dep) hn eager)
    (fun _ _ _ _ hk => keyAt_typed_renamed model agree keep hr types defs notZero rigid inert hF hk)
    hF hR hrow h

end Practical

end VLean.FamilySoundness.NestedPublicRootRename
