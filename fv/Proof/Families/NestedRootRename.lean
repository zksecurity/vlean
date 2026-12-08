import Proof.Families.NestedPublicWalkBridge
import Proof.Families.NestedPublicGeneratorRename
import Proof.Families.NestedLiteralRoot
import Proof.Families.NestedLiteralSeeds
import Proof.Families.NestedLiteralPass
import Proof.Families.NestedLiteralRules

/-!
Structural transport at the root of the public walk. These facts concern
only names, binder positions, scopes and positive field typing. They keep the
normalization and typing interfaces separate from the model installation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRootRename
open ConLeche VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedWalkNames
  VLean.FamilySoundness.NestedWalkContexts VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRowsRename
  VLean.FamilySoundness.NestedPublicGeneratorRename

theorem nestCtx_rename (c : Name → Name) (p : BlockShape) (params : List ConLeche.Expr)
    (find find' : Name → Option ConstantInfo) :
    (renameBlockShape c p).nestCtx (params.map (renameExpr c id)) find' =
      renameCtx c find' (p.nestCtx params find) := by
  simp only [BlockShape.nestCtx, renameBlockShape_memberNames, renameBlockShape_lps, renameCtx]
  congr 1 <;>
    simp [renameBlockShape, renameMemberShape, BlockShape.nIdxs, List.map_map, Function.comp_def]

theorem nestHoles_rename (c : Name → Name) (ctx : NestCtx) (find' : Name → Option ConstantInfo) :
    nestHoles (renameCtx c find' ctx) = (nestHoles ctx).map (List.map (renameExpr c id)) := by
  let f : Nat → Option ConLeche.Expr := fun mm =>
    match ctx.formers[mm]? with
    | some cv => (instPisWith ctx.params cv.type).map (fun x => ConLeche.Expr.fvar (ctx.nP + mm) x)
    | none => none
  let f' : Nat → Option ConLeche.Expr := fun mm =>
    match (ctx.formers.map (renameConstantVal c id))[mm]? with
    | some cv => (instPisWith (ctx.params.map (renameExpr c id)) cv.type).map (fun x => ConLeche.Expr.fvar (ctx.nP + mm) x)
    | none => none
  have step (mm : Nat) : f' mm = (f mm).map (renameExpr c id) := by
    dsimp [f', f]
    rw [List.getElem?_map]
    cases hc : ctx.formers[mm]? with
    | none => rfl
    | some cv =>
      simp only [Option.map_some, renameConstantVal]
      rw [← renameExpr_instPisWith]
      cases instPisWith ctx.params cv.type <;> rfl
  have H := (mapM_option_map f f' (renameExpr c id) (List.range ctx.names.length)
    (fun mm _ => (step mm).symm)).symm
  unfold nestHoles
  simp only [renameCtx, List.length_map]
  exact H

theorem piDomsOcc_rename (c : Name → Name) (inj : Function.Injective c)
    (names : List Name) (lo hi : Nat) : ∀ (n : Nat) (e : ConLeche.Expr),
    (renameExpr c id e).piDomsOcc (names.map c) lo hi n = e.piDomsOcc names lo hi n
  | 0, _ => rfl
  | n+1, e => by
    cases e <;> simp [Expr.piDomsOcc, renameExpr, nestOcc_rename c inj,
      piDomsOcc_rename c inj names lo hi n]

theorem uniform_rename (c : Name → Name) (inj : Function.Injective c)
    (ctx : NestCtx) (find' : Name → Option ConstantInfo) (cv : ConstantVal) :
    nestUniformOk (renameCtx c find' ctx) (renameConstantVal c id cv) = nestUniformOk ctx cv := by
  have root : nestRootCanon (renameCtx c find' ctx) (renameConstantVal c id cv) =
      (nestRootCanon ctx cv).map (renameExpr c id) := by
    unfold nestRootCanon
    simp only [renameCtx, renameConstantVal, List.map_id]
    rw [← renameExpr_instantiateLevelParams, canonCrest_rename c inj]
  unfold nestUniformOk
  rw [root]
  change (! (renameExpr c id cv.type).piDomsOcc (ctx.names.map c) ctx.nP
    ((renameCtx c find' ctx).hiAt 0) ctx.nP && _) = _
  rw [renameCtx_hiAt, piDomsOcc_rename c inj]
  cases h : nestRootCanon ctx cv <;> simp [h, renameCtx_names, nestOcc_rename c inj]

theorem levelParamsDefined_rename (c : Name → Name) (ps : List Name) (e : ConLeche.Expr) :
    (renameExpr c id e).allLevelParamsDefined ps = e.allLevelParamsDefined ps := by
  induction e <;> simp_all [renameExpr, Expr.allLevelParamsDefined, renameLevel_id, List.map_id, Function.comp_def]

theorem fields_rename {env env' : Env} (c : Name → Name) (inj : Function.Injective c)
    (lookups : InstRenamedLookups c env env') {isProp large : Bool} {s : ConLeche.Level}
    {nP : Nat} {fvs idx : List ConLeche.Expr}
    (h : PublicCheck.FieldsLiteral env isProp large s nP fvs idx) :
    VLean.FamilySoundness.NestedLiteralCtors.FieldsLiteral env' isProp large s nP
      (fvs.map (renameExpr c id)) (idx.map (renameExpr c id)) := by
  intro k fv read
  rw [List.getElem?_map] at read
  obtain ⟨old, oldAt, rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨u, typed, le, prop⟩ := h k old oldAt
  refine ⟨u, ?_, le, ?_⟩
  · rw [← renameExpr_fvarTypeD]
    simpa [renameExpr, renameLevel_id] using literalInferI_rename lookups typed.toLiteral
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

theorem absCtor_rename {env env' : Env} (c : Name → Name) (inj : Function.Injective c)
    (lookups : InstRenamedLookups c env env') {ctx : NestCtx}
    (find' : Name → Option ConstantInfo) {ctor : ConstantVal × Nat} {nf : ConLeche.Expr}
    (h : PublicCheck.AbsCtorLiteral env ctx ctor nf) :
    VLean.Families.NestedLiteralRoot.AbsCtorLiteral env' (renameCtx c find' ctx)
      (renameCtor c ctor) (renameExpr c id nf) := by
  obtain ⟨levels, xs, rest, opened, fields⟩ := h
  refine ⟨?_, xs.map (renameExpr c id), renameExpr c id rest, ?_, ?_⟩
  · simpa only [renameCtx, levelParamsDefined_rename] using levels
  · rw [renameCtx_hiAt]
    have hop := renameExpr_openPisAtFvars c id ctor.2 nf (ctx.hiAt 0)
    rw [opened] at hop
    exact hop.symm
  · rw [renameCtx_hiAt]
    rw [renameCtx_sort]
    simpa only [List.map_nil] using fields_rename c inj lookups fields

theorem rootTele_rename {env env' : Env} {inert : ConLeche.Expr → Prop}
    {P P' : NestCtorNf → Prop} (c : Name → Name) (inj : Function.Injective c)
    (hanon : c .anonymous = .anonymous) {ctx : NestCtx}
    (find' : Name → Option ConstantInfo) (hquot : QuotAvoid c ctx.find?)
    (hI : InstRenamedLookups c env env') (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?)
    (hInert : ∀ e, inert e → VLean.Families.NestedLiteralWalk.WalkWhnf env' (renameExpr c id e))
    (hrow : ∀ e, P e → P' (renameNf c e)) {holes : List ConLeche.Expr} {ctor : ConstantVal × Nat}
    (h : PublicCheck.RootTele inert P env ctx holes ctor) :
    VLean.Families.NestedLiteralRoot.RootTele P' env' (renameCtx c find' ctx)
      (holes.map (renameExpr c id)) (renameCtor c ctor) := by
  obtain ⟨crest, m, ks, nds, cur, hcrest, walk, fields⟩ := h
  refine ⟨renameExpr c id crest, m, ks, nds.map (renameExpr c id), renameExpr c id cur, ?_, ?_, ?_⟩
  · simp only [renameCtx, renameCtor, renameConstantVal, List.map_id]
    rw [← renameExpr_instantiateLevelParams, crest_rename c inj, hcrest]
    rfl
  · simpa only [renameJR, List.map_nil, renameCtx_hiAt, renameCtor] using
      walk.rename c inj hanon hquot hI hF hR hInert hrow
  · have hf := absCtor_rename c inj hI find' fields
    simpa only [renameExpr_closeTelescope, renameCtx_hiAt] using hf

theorem seedCert_rename {env env' : Env} {inert : ConLeche.Expr → Prop}
    {P P' : NestCtorNf → Prop} (c : Name → Name) (inj : Function.Injective c)
    (hanon : c .anonymous = .anonymous) {ctx : NestCtx}
    (find' : Name → Option ConstantInfo) (hquot : QuotAvoid c ctx.find?)
    (hI : InstRenamedLookups c env env') (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?)
    (hInert : ∀ e, inert e → VLean.Families.NestedLiteralWalk.WalkWhnf env' (renameExpr c id e))
    (hrow : ∀ e, P e → P' (renameNf c e)) {s : NestKey × Nat}
    (h : PublicCheck.SeedCert inert P env ctx s) :
    VLean.Families.NestedLiteralSeeds.SeedCert P' env' (renameCtx c find' ctx)
      (renameKey c s.1, s.2) := by
  obtain ⟨nI, cty, n, grp, inst, params, walk, head, fuel⟩ := h
  refine ⟨nI, renameExpr c id cty, n, renameGrp c grp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [renameCtx_hiAt] using nestInstLit_rename c inj hF inst.toNestInstLit
  · simpa only [renameKey, List.length_map] using params
  · simpa only [renameJR, List.map_nil, renameKey] using
      walk.rename c inj hanon hquot hI hF hR hInert hrow
  · cases grp with
    | nil =>
      have hc := congrArg c head
      change c .anonymous = c s.1.cname at hc
      change .anonymous = c s.1.cname
      rw [← hanon]
      exact hc
    | cons a rest => simpa [renameGrp, renameKey] using congrArg c head
  · simpa only [renameKey, List.foldl_map, Function.comp_def, fuel_rename] using fuel

theorem formers_rename (c : Name → Name) (p : BlockShape) :
    (renameBlockShape c p).formers = p.formers.map (renameConstantVal c id) := by
  simp [BlockShape.formers, renameBlockShape, renameMemberShape, List.map_map, Function.comp_def]

theorem memberCtors_rename (c : Name → Name) (p : BlockShape) :
    (renameBlockShape c p).memberCtors = p.memberCtors.map (List.map (renameCtor c)) := by
  simp [BlockShape.memberCtors, renameBlockShape, renameMemberShape, renameCtor,
    List.map_map, Function.comp_def]

theorem rootCert_rename {env env' : Env} {inert : ConLeche.Expr → Prop}
    {P P' : NestCtorNf → Prop} (c : Name → Name) (inj : Function.Injective c)
    (hanon : c .anonymous = .anonymous) {p : BlockShape} {params holes : List ConLeche.Expr}
    (find : Name → Option ConstantInfo) (hquot : QuotAvoid c find)
    (hI : InstRenamedLookups c env env') (hF : FamilyLookups c find env'.find?)
    (hR : ConstructorsResolve find)
    (hInert : ∀ e, inert e → VLean.Families.NestedLiteralWalk.WalkWhnf env' (renameExpr c id e))
    (hrow : ∀ e, P e → P' (renameNf c e))
    (h : PublicCheck.RootCert inert P env p (p.nestCtx params find) params holes) :
    VLean.FamilySoundness.NestedLiteralPass.RootCert P' env' (renameBlockShape c p)
      (params.map (renameExpr c id)) (holes.map (renameExpr c id)) := by
  constructor
  · obtain ⟨cv, body, head, opened⟩ := h.head
    refine ⟨renameConstantVal c id cv, renameExpr c id body, ?_, ?_⟩
    · rw [formers_rename, List.head?_map, head]
      rfl
    · have hp := renameExpr_openPisAtFvars c id p.nP cv.type 0
      rw [opened] at hp
      exact hp.symm
  · rw [nestCtx_rename c p params find env'.find?, nestHoles_rename, h.holesRead]
    rfl
  · intro cs hcs ctor hc
    rw [memberCtors_rename] at hcs
    obtain ⟨oldcs, oldMem, rfl⟩ := List.mem_map.mp hcs
    obtain ⟨oldctor, oldAt, rfl⟩ := List.mem_map.mp hc
    rw [nestCtx_rename c p params find env'.find?]
    change nestUniformOk (renameCtx c env'.find? (p.nestCtx params find))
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
    · rw [nestCtx_rename c p params find env'.find?]
      simpa only [renameJR, List.map_nil, renameBlockShape_lps, renameBlockShape_memberNames,
        renameCtx_hiAt] using walk.rename c inj hanon hquot hI hF hR hInert hrow
  · intro cs hcs ctor hc
    rw [memberCtors_rename] at hcs
    obtain ⟨oldcs, oldMem, rfl⟩ := List.mem_map.mp hcs
    obtain ⟨oldctor, oldAt, rfl⟩ := List.mem_map.mp hc
    rw [nestCtx_rename c p params find env'.find?]
    exact rootTele_rename c inj hanon env'.find? hquot hI hF hR hInert hrow
      (h.fields oldcs oldMem oldctor oldAt)

end VLean.FamilySoundness.NestedRootRename
