import Proof.Families.NestedSelectedBlock
import Proof.Families.NestedLiteralOwn

/-!
# Every public constructor has a matching row, at the selection gate

The pass's table records, at the root frame, one row per member constructor (at the block's own
levels and canonical parameters) and, at each outside class's seed frame, one row per constructor of
the container (at the seed's levels and parameters read back). The class of such a constructor holds
exactly these levels and parameters up to the free variables' annotations. This module reads that
back as a *positive literal key match* (`KeyMatchLiteral`), not as a checker answer: the pairs of the
class's parameters and the row's are literally equal after the canonical move (`ParamPairLit`), whose
only premises are the scoping of the class's parameters and the erasure-equality the walk's read-back
gives. The own-row premise of `checkDecl_of_select` is then derived, the structural scoping from the
well-formedness of the installed prefix.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedSelectedOwn
open ConLeche ConLeche.Model VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralStream VLean.FamilySoundness.NestedLiteralPass
  VLean.FamilySoundness.NestedLiteralBlock VLean.FamilySoundness.NestedLiteralMajors
  VLean.FamilySoundness.NestedLiteralCtors VLean.FamilySoundness.NestedLiteralFormers
  VLean.FamilySoundness.NestedLiteralMatching VLean.FamilySoundness.NestedAliasCompare
  VLean.FamilySoundness.NestedSelectedBlock VLean.FamilySoundness.NestedLiteralOwn
  VLean.Families.NestedLiteralRoot VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralSeeds VLean.Families.NestedOwnRows

/-- **Erasure-equal closed parameters are literally paired.** -/
theorem pairsLit_of_erased {env : Env} {absM : Expr → Expr} {pfvs : List Expr} :
    ∀ (ds eds : List Expr), (∀ a ∈ ds, a.bvarB = 0 ∧ a.fvarB ≤ pfvs.length) → ErasedEqs ds eds →
      PairsLit env absM pfvs ds eds
  | [], [], _, _ => .nil
  | a :: as, b :: bs, h, ⟨hab, hrest⟩ => by
    obtain ⟨h0, hf⟩ := h a List.mem_cons_self
    obtain ⟨hr, hbb⟩ := Expr.ErasedEq.ranges hab
    have hfb : b.fvarB = a.fvarB := by rw [Expr.fvarB_eq, Expr.fvarB_eq, hr]
    have hbb' : b.bvarB = a.bvarB := by rw [Expr.bvarB_eq, Expr.bvarB_eq, hbb]
    exact .cons ⟨h0, by omega, hf, by omega, Or.inl (by rw [targetCanonParams_eq_of_erasedEq hab hf])⟩
      (pairsLit_of_erased as bs (fun x hx => h x (List.mem_cons_of_mem _ hx)) hrest)
  | [], _ :: _, _, he => by simp [ErasedEqs] at he
  | _ :: _, [], _, he => by simp [ErasedEqs] at he

/-- **A class matches, literally, a row at its own levels and parameters up to annotations.** -/
theorem keyMatch_of_erased {env : Env} {p : BlockShape} {formerTys : List Expr} {M : TargetMajor}
    {us : List Level} {eds : List Expr} (hl : M.lvls = us)
    (hs : ∀ a ∈ M.ds, a.bvarB = 0 ∧ a.fvarB ≤ M.pfvs.length) (he : ErasedEqs M.ds eds) :
    KeyMatchLiteral env p formerTys M us eds :=
  ⟨hl ▸ isEquivList_self _, pairsLit_of_erased _ _ hs he⟩


theorem erasedEqs_refl : ∀ ds : List Expr, ErasedEqs ds ds
  | [] => trivial
  | a :: as => ⟨Expr.ErasedEq.rfl a, erasedEqs_refl as⟩

theorem params_index {nP : Nat} {ty : Expr} {params : List Expr} {body : Expr}
    (opened : openPisAtFvars nP ty 0 = some (params, body)) :
    ∀ i, i < nP → ∃ t, params[i]? = some (.fvar i t) := by
  intro i hi
  have hl : params.length = nP := Verify.openPisAtFvars_length _ opened
  obtain ⟨y, hy⟩ : ∃ y, params[i]? = some y := ⟨params[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨t, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ opened i y hy
  exact ⟨t, by simpa using hy⟩

theorem params_scope {nP : Nat} {ty : Expr} {params : List Expr} {body : Expr}
    (opened : openPisAtFvars nP ty 0 = some (params, body)) :
    ∀ a ∈ params, a.bvarB = 0 ∧ a.fvarB ≤ params.length := by
  intro a ha
  have hl : params.length = nP := Verify.openPisAtFvars_length _ opened
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨t, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ opened i a hi
  have hlt : i < params.length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [Expr.bvarB_eq, Expr.fvarB_eq, Expr.bvarBound, Expr.fvarRange]
  exact ⟨trivial, by omega⟩

/-- **The pass's runs, explicitly**: the root run, the seeds' run from its state, and the table the
pass records is the final state's. -/
theorem pass_runs_sel {env : Env} {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen} (pass : PassCertSel env p s params holes rd Ms g) :
    ∃ outs st₀ st₁,
      nestRoot (pureOps .verified) (formerEnv env p s (blockIsRec p))
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        (p.withSort s).memberCtors {} = .ok (outs, st₀) ∧
      nestSeeds (pureOps .verified) (formerEnv env p s (blockIsRec p))
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        (classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes Ms)
        st₀ = .ok st₁ ∧
      ∀ q, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q → q.tbl = st₁.ctorNfs := by
  have formerRun := pass.formers.run (blockIsRec p)
  have ctorRun := checkBlockCtors_of_literal (p := p.withSort s) p.members pass.ctors
  have classRun := pass.classes.run
  have ctxRun := pass.root.context
  obtain ⟨outs, pos, rootRun, inv⟩ := pass.root.run
  obtain ⟨st, seedRun, stInv⟩ := nestSeeds_literalRows _ pos inv pass.seeds
  obtain ⟨cv', params', body', holes', outs', head', opened', holesRead', _, root', _, _, _⟩ :=
    checkBlockPositivity_inv (show PositivityRun (pureOps .verified) (formerEnv env p s (blockIsRec p))
      (formerEnv env p s (blockIsRec p)).find? (p.withSort s) (nestOutKinds outs)
      (outs.map (·.map (·.2))) pos from ⟨outs, rootRun, rfl, rfl⟩)
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  rw [head] at head'
  obtain rfl := Option.some.inj head'
  rw [opened] at opened'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj opened')
  rw [pass.root.holesRead] at holesRead'
  obtain rfl := Option.some.inj holesRead'
  refine ⟨outs', pos, st, root', seedRun, ?_⟩
  intro q hq
  have membersEq : (p.withSort s).members = p.members := rfl
  have ctxParams : ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params = params := rfl
  simp only [checkBlockPass, formerRun, membersEq, ctorRun, ctxRun, ctxParams, classRun, rootRun,
    seedRun, bind, Except.bind, pure, Except.pure] at hq
  have := Except.ok.inj hq
  rw [← this]


/-- **Own rows**: every public constructor of the generator input has a recorded row in the pass's
table. The finite structural premises are the context's (stored types without free variables, whnf
keeps scopes) and the seeds' (their parameters read the canonical variables and the holes, closed
and below the walk's depth). -/
theorem own_match_of_pass {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertSel env p s params holes rd Ms g) (gen : GenCert env p s params rd Ms g)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?))
    (scopes : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) :
    ∀ q : BlockPass Env, checkBlockPass (pureOps .verified) env p (blockIsRec p) = .ok q →
      ∀ (c : Nat) (x : ClassCtor), x ∈ g.ctors.getD c [] → ∃ e ∈ q.tbl.toList, e.ctor = x.cv.name ∧
        KeyMatchLiteral (ctorEnv env p s) (p.withSort s) ((p.withSort s).formers.map (·.type))
          (Ms.getD c default) e.lvls e.ds := by
  intro q hq c x hx
  obtain ⟨outs, st₀, st₁, hroot, hseeds, hqtbl⟩ := pass_runs_sel pass
  rw [hqtbl q hq]
  obtain ⟨hcM, hxM⟩ := class_ctor_mem gen.gen gen.classes hx
  have hh := pass.root.holesRead
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  have hlenPar : params.length = (p.withSort s).nP := Verify.openPisAtFvars_length _ opened
  have hroot' := nestRootOk_of_open (ctx := (p.withSort s).nestCtx params
    (formerEnv env p s (blockIsRec p)).find?) opened
  have hcl : ∀ cs ∈ (p.withSort s).memberCtors, ∀ y ∈ cs, y.1.type.hasFvar = false := by
    intro cs hcs y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcs
    exact (pass.ctors m hm y hy).guards.fvars
  have hpar : ∀ y ∈ params, Expr.WScoped
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y := by
    have hcv : cv ∈ (p.withSort s).formers := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans head)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
    have hws := (ConLeche.openPisAtFvars_WScoped (p.withSort s).nP m.cvT.type 0 opened
      (Expr.WScoped.of_not_hasFvar (pass.formers.guards m hm).fvars)).1
    intro y hy
    refine Expr.WScoped.mono ?_ (hws y hy)
    show 0 + (p.withSort s).nP ≤ (p.withSort s).nP + (p.withSort s).memberNames.length
    omega
  have hok : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params
      (formerEnv env p s (blockIsRec p)).find?) holes Ms, SeedOk ((p.withSort s).nestCtx params
      (formerEnv env p s (blockIsRec p)).find?) sd := fun sd hsd =>
    seedOk_of_cert (pass.seeds sd hsd) (scopes sd hsd)
  obtain ⟨hseedsExt, hseedEntries⟩ := seed_entries hctx hroot' hwsc hh hpar hcl hroot hseeds hok
  obtain ⟨-, hrootEntries⟩ := root_entries hctx hroot' hwsc hh hpar hcl hroot
  have hMget : Ms.getD c default = Ms[c] := by
    simp [List.getD_eq_getElem?_getD, hcM]
  have hMmem : Ms.getD c default ∈ Ms := by rw [hMget]; exact List.getElem_mem hcM
  obtain ⟨key, -, hmaj, -⟩ := pairs_mem_right pass.classes.majors (Ms.getD c default) hMmem
  generalize hMdef : Ms.getD c default = M at hxM hMmem hmaj ⊢
  cases hmaj with
  | member I us args t m hmember hat hlev hparam =>
    have hcs : (p.withSort s).memberCtors[t]? = some m.ctors := by
      have hat' : p.members[t]? = some m := hat
      show (p.members.map (·.ctors))[t]? = _
      rw [List.getElem?_map, hat']
      rfl
    obtain ⟨nds, cur, hmemE⟩ := hrootEntries t m.ctors hcs (x.cv, x.nF) hxM
    obtain ⟨l, hl⟩ := hseedsExt
    refine ⟨_, by rw [hl]; exact List.mem_append_left _ hmemE, rfl, ?_⟩
    rw [rootEntry_form hroot' (x.cv, x.nF) nds cur]
    have hnp : params.take (p.withSort s).nP = params := by
      rw [← hlenPar]; exact List.take_length
    have hs := params_scope opened
    refine keyMatch_of_erased (by exact hlev) (fun a ha => ?_) ?_
    · exact hs a (List.mem_of_mem_take ha)
    · simp only [hnp]; exact erasedEqs_refl _
  | outside I us args np ctors cv caps ty sort notMember notQuot constructors arity scope nested stored
      literal inst sortEq sameLevel =>
    have hsd : nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        I us (args.take np) np ∈ classSeeds ((p.withSort s).nestCtx params
          (formerEnv env p s (blockIsRec p)).find?) holes Ms := by
      unfold classSeeds
      exact List.mem_filterMap.mpr ⟨_, hMmem, by simp⟩
    obtain ⟨grp, ctors', hctors, hcn, hent⟩ := hseedEntries _ hsd
    obtain ⟨-, -, ⟨L, hL⟩, hlen, -, -⟩ := hok _ hsd
    have hfind : ∀ n, ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).find? n =
        (⟨[], [], 0, [], [], .zero, (mkFEnv (formerEnv env p s (blockIsRec p))).find?, []⟩ : NestCtx).find? n :=
      fun n => (mkFEnv_find? _ n).symm
    have hcont : nestContainer ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) I =
        some (np, ctors) := by
      rw [nestContainer_find_congr hfind]
      exact constructors
    have hC : nestContainer ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us
          (args.take np) np).1.cname =
        some ((nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I
          us (args.take np) np).1.ds.length, ctors) := by
      show nestContainer _ I = _
      rw [hlen]
      exact hcont
    obtain ⟨nds, cur, hmemE⟩ := hent (x.cv, x.nF) (groupCtors_mem hctors hcn hC _ hxM)
    obtain ⟨hnm, hquot, -, hlen, hleaf, hbound⟩ := hok _ hsd
    have hform := seedEntry_form (ctx := (p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
      (grpNews (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes
        I us (args.take np) np).1.lvls (nestSeedOf ((p.withSort s).nestCtx params
          (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.ds
        (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) grp).reverse
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0 + grp.length)
      (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.lvls (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) holes I us (args.take np) np).1.ds x.1 nds cur (fun y hy => (hbound y hy).2)
    refine ⟨_, hmemE, hform.1, ?_⟩
    rw [hform.2.1, hform.2.2]
    have hsc : ∀ y ∈ args.take np, y.bvarB = 0 ∧ y.fvarB ≤ (p.withSort s).nP := by
      intro y hy
      have := List.all_eq_true.mp scope y hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact this
    have hdsb : ∀ y ∈ args.take np, y.fvarsBelow
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP :=
      fun y hy => Expr.fvarB_le (hsc y hy).2
    have hpar' : ∀ i, i < ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP →
        ∃ ty, ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params[i]? =
          some (.fvar i ty) := fun i hi => by
      exact params_index opened i hi
    refine keyMatch_of_erased rfl (fun a ha => ?_) (seed_readback hh hpar' hlenPar hdsb)
    exact ⟨(hsc a ha).1, by simpa [hlenPar] using (hsc a ha).2⟩


/-- **The seeds' parameters are scoped**, from the pass's classes, the context and the canonical
parameters (the seeds' `nestSeedOf` reading of the class parameters, which the major literals bound). -/
theorem seedScopes_of_pass_sel {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertSel env p s params holes rd Ms g)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)) :
    ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0 := by
  have hh := pass.root.holesRead
  obtain ⟨cv, body, head, opened⟩ := pass.root.head
  have hcv : cv ∈ (p.withSort s).formers := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans head)
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hcv
  have hfvF : m0.cvT.type.hasFvar = false := (pass.formers.guards m0 hm0).fvars
  have hlenP : params.length = (p.withSort s).nP := Verify.openPisAtFvars_length _ opened
  have hparN : ∀ y ∈ params, Expr.WScoped (p.withSort s).nP y := by
    intro y hy
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    have hw := (ConLeche.openPisAtFvars_WScoped (p.withSort s).nP m0.cvT.type 0 opened
      (Expr.WScoped.of_not_hasFvar hfvF)).1 y hy
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ opened i y hi
    have hilt : i < (p.withSort s).nP := by
      rw [← hlenP]; exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨by omega, hw.2⟩
  have hpar : ∀ y ∈ params, Expr.WScoped
      (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y :=
    fun y hy => Expr.WScoped.mono (by simp only [NestCtx.hiAt, BlockShape.nestCtx]; omega) (hparN y hy)
  have hholes := ConLeche.nestHoles_ok hctx hparN hh
  intro sd hsd x hx
  obtain ⟨M, hMmem, hMo, rfl⟩ := classSeeds_mem hsd
  obtain ⟨key, -, hmaj, -⟩ := pairs_mem_right pass.classes.majors M hMmem
  generalize hMdef : M = M' at hmaj hMo hx ⊢
  cases hmaj with
  | member I us args t m hmember hat hlev hparam => simp at hMo
  | outside I us args np ctors cv caps ty sort notMember notQuot constructors arity scope nested stored
      literal inst sortEq sameLevel =>
    have hsc : ∀ y ∈ args.take np, y.bvarB = 0 ∧ y.fvarB ≤ (p.withSort s).nP := by
      intro y hy
      have := List.all_eq_true.mp scope y hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact this
    have hlenP' : ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).params.length =
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP := hlenP
    have hds : ∀ y ∈ args.take np, y.fvarsBelow
        ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).nP :=
      fun y hy => Expr.fvarB_le (hsc y hy).2
    have hw := ConLeche.nestSeedOf_ds (I := I) (us := us) (nPc := np) hh hlenP' hds
    have hW : ∀ y ∈ (nestSeedOf ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes I us (args.take np) np).1.ds,
        Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) y :=
      fun y hy => (hw y hy).2 (fun z hz => (hholes z hz).1) hpar
    have hB := ConLeche.nestSeedOf_closed (I := I) (us := us) (nPc := np) hh
      (fun a ha => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
        obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ opened i _ hi
        exact ⟨_, ty, rfl⟩)
      (fun y hy => Expr.bvarB_le (Nat.le_of_eq (hsc y hy).1))
    refine ⟨fun hs' hh' l hl => ?_, hW x hx, ?_, ?_⟩
    · rw [hh] at hh'
      obtain rfl := Option.some.inj hh'
      exact (hw x hx).1 l hl
    · have := Expr.looseBVarsBounded_iff.mp (hB x hx)
      rw [Expr.bvarB_eq]; omega
    · rw [Expr.fvarB_eq]
      exact Expr.fvarsBelow_iff.mp (Expr.WScoped.fvarsBelow (hW x hx))

/-- **The context's scoping facts, from the former environment's well-formedness.** -/
theorem context_of_envWF_sel {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen}
    (pass : PassCertSel env p s params holes rd Ms g) (hwf : EnvWF (formerEnv env p s (blockIsRec p))) :
    (∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w) ∧
    NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) :=
  ⟨fun _ _ _ h hs => ConLeche.whnf_WScoped hwf h hs,
    (ConLeche.nestCtx_ok_of_envWF hwf (p.withSort s) params
      (fun ms hms => (pass.formers.guards ms hms).fvars)).1⟩


/-- **The declaration check accepts the block at the selection gate**, from its certificate, the
pins and the structural scoping: the own matching rows are derived. -/
theorem checkDecl_of_select_structural {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertSel env block np p s params holes rd Ms g Q) (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (hwsc : ∀ dep e w, (pureOps .verified).whnf (formerEnv env p s (blockIsRec p)) dep e = .ok w →
      Expr.WScoped dep e → Expr.WScoped dep w)
    (hctx : NestCtxOk ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?))
    (scopes : ∀ sd ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?)
        holes Ms, ∀ x ∈ sd.1.ds,
      SeedLeaves ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?) x ∧
      Expr.WScoped (((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) x ∧
      x.bvarB = 0 ∧ x.fvarB ≤ ((p.withSort s).nestCtx params (formerEnv env p s (blockIsRec p)).find?).hiAt 0) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) :=
  checkDecl_of_select cert read pins (own_match_of_pass cert.pass cert.generator hwsc hctx scopes)

/-- **The same from the well-formedness of the installed former environment.** -/
theorem checkDecl_of_select_envWF {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertSel env block np p s params holes rd Ms g Q) (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ())
    (hwf : EnvWF (formerEnv env p s (blockIsRec p))) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) := by
  obtain ⟨hwsc, hctx⟩ := context_of_envWF_sel cert.pass hwf
  exact checkDecl_of_select_structural cert read pins hwsc hctx (seedScopes_of_pass_sel cert.pass hctx)

/-- **The declaration check accepts the block at the selection gate**, from its certificate, the read,
the pins and the well-formedness of the prefix: nothing else. -/
theorem checkDecl_of_select_prefixWF {env : Env} {block : List ConstantInfo} {np : Nat}
    {p : BlockShape} {s : ConLeche.Level} {params holes : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {Q : List ProjTable}
    (cert : BlockCertSel env block np p s params holes rd Ms g Q) (read : readBlock np block = .ok p)
    (pins : targetRecPins (m := CheckM) (p.withSort s) block = .ok ()) (hwf : EnvWF env) :
    checkDecl .verified (pureOps .verified) [] env (.indDecl block np) =
      .ok (env.pushDelta (blockConstants p) Q) := by
  have declared : ∀ ms ∈ p.members, MemberDeclaredWF env ms := by
    intro ms hms
    exact Or.inl (readBlock_declared read ms hms)
  have formerWF := (direct_block_inds_wf hwf declared (cert.pass.formers.run (blockIsRec p))).1
  exact checkDecl_of_select_envWF cert read pins formerWF

end VLean.FamilySoundness.NestedSelectedOwn
