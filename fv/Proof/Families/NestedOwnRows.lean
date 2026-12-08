import ConLeche.Model.Inductives.PosDerivTie
import ConLeche.Model.Inductives.GenWalkDerKit

/-!
# Every member constructor and every seeded class has its entry in the table

The positivity walk records, at every constructor of every frame it derives, the constructor's
walked normal form (`nestCtorNf`). From the successful root and seed runs alone (no
`checkBlockRec` run) and the standing scoping facts of the walk's context, this file shows:

* `root_entries`: every member constructor has its entry at the block's own levels and canonical
  parameters in the table after the root;
* `seed_entries`: every seed's frame has an entry for every constructor of its group, at the
  seed's levels and parameters read back (`nodeRb`), in the table after the seeds;
* `outsideClass_entry`, `memberClass_entry`: a class (an outside inductive instance, or a block
  member) matching those keys (`targetClassMatch_self`) has an entry of each of its constructors
  that it matches, so `targetMajorNfs` of its constructors is nonempty (`targetMajorNfs_mem`).
-/

set_option autoImplicit false
namespace VLean.Families.NestedOwnRows
open ConLeche ConLeche.Model

section Root

variable {env : Env} {ctx : NestCtx}

/-- **Every member constructor has its entry after the root run.** -/
theorem root_entries {holes : List Expr} (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf env dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w)
    (hh : nestHoles ctx = some holes) (hpar : ∀ x ∈ ctx.params, Expr.WScoped (ctx.hiAt 0) x)
    {css : List (List (ConstantVal × Nat))} {outs : List (List (List NestFieldKind × Expr))}
    {st₀ : NestState} (hcl : ∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false)
    (hrun : nestRoot (pureOps .verified) env ctx holes css {} = .ok (outs, st₀)) :
    DerivCache (pureOps .verified) env ctx st₀ ∧
      ∀ (c : Nat) (cs : List (ConstantVal × Nat)), css[c]? = some cs → ∀ x ∈ cs,
        ∃ nds cur, nestCtorNf ctx [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params x.1 nds cur
          ∈ st₀.ctorNfs.toList := by
  obtain ⟨hI, -, hall⟩ := nestRoot_deriv hctx hroot hwsc hh hpar css {} outs st₀ hrun hcl
    derivCache_empty
  refine ⟨hI, fun c cs hc x hx => ?_⟩
  obtain ⟨os, ts, -, hD, -, hcr, -⟩ := hall c cs hc
  have ht : ∀ x ∈ cs, ∃ crest ks nds cur ts' ty u,
      nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
        (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param)) = some crest ∧
      (pureOps .verified).inferType env (ctx.hiAt 0) crest = .ok ty ∧
      (pureOps .verified).ensureSort env (ctx.hiAt 0) ty = .ok u ∧
      PosD (pureOps .verified) env ctx (.tele [] (ctx.hiAt 0) x.2 0 crest ks nds cur) ts' ∧
        ∀ t ∈ ts', t ∈ ts := posD_ctors_typed hD
  obtain ⟨crest, ks, nds, cur, ts', -, -, hcrest, -, -, htele, -⟩ := ht x hx
  exact ⟨nds, cur, hcr x hx crest ks nds cur ts' hcrest htele⟩

/-- A member constructor's entry, explicitly. -/
theorem rootEntry_form (hroot : NestRootOk ctx) (x : ConstantVal × Nat) (nds : List Expr)
    (cur : Expr) :
    nestCtorNf ctx [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params x.1 nds cur =
      ⟨x.1.name, ctx.lps.map .param, ctx.params,
        (closeTelescope nds (ctx.hiAt 0) cur).replaceFVars (nestHoleImg ctx [])⟩ := by
  unfold nestCtorNf
  rw [params_readback hroot []]

end Root

section Seeds

variable {env : Env} {ctx : NestCtx}

/-- The constructors of every container of a group are among the group's constructors. -/
theorem groupCtors_mem {nPc : Nat} :
    ∀ {names : List Name} {ctors : List (ConstantVal × Nat)},
      groupCtors ctx nPc names = some ctors → ∀ {c : Name}, c ∈ names →
        ∀ {L : List (ConstantVal × Nat)}, nestContainer ctx c = some (nPc, L) → ∀ x ∈ L, x ∈ ctors
  | [], ctors, _, c, hc, _, _, _, _ => by simp at hc
  | n :: ns, ctors, h, c, hc, L, hL, x, hx => by
    simp only [groupCtors] at h
    split at h
    · rename_i nP' L' hn
      split at h
      · rename_i hcond
        obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [hn] at hL
          obtain ⟨-, rfl⟩ : nP' = nPc ∧ L' = L := by simpa using hL
          exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (groupCtors_mem hr hc hL x hx)
      · exact nomatch h
    · exact nomatch h

/-- **A seed's frame entries** (the table after the seeds): every seed's frame has an entry for
every constructor of its group, at the frame's stack, recorded in the final table. -/
theorem seed_entries {holes : List Expr} (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf env dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w)
    (hh : nestHoles ctx = some holes) (hpar : ∀ x ∈ ctx.params, Expr.WScoped (ctx.hiAt 0) x)
    {css : List (List (ConstantVal × Nat))} {outs : List (List (List NestFieldKind × Expr))}
    {st₀ : NestState} (hcl : ∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false)
    (hrun : nestRoot (pureOps .verified) env ctx holes css {} = .ok (outs, st₀))
    {seeds : List (NestKey × Nat)} {st₁ : NestState}
    (hseeds : nestSeeds (pureOps .verified) env ctx seeds st₀ = .ok st₁)
    (hok : ∀ s ∈ seeds, SeedOk ctx s) :
    (∃ l, st₁.ctorNfs.toList = st₀.ctorNfs.toList ++ l) ∧
    ∀ s ∈ seeds, ∃ (grp : List (Name × Expr)) (ctors : List (ConstantVal × Nat)),
      groupCtors ctx s.1.ds.length (grp.map (·.1)) = some ctors ∧ s.1.cname ∈ grp.map (·.1) ∧
      ∀ x ∈ ctors, ∃ nds cur,
        nestCtorNf ctx ((grpNews s.1.lvls s.1.ds (ctx.hiAt 0) grp).reverse ++ [])
          (ctx.hiAt 0 + grp.length) s.1.lvls s.1.ds x.1 nds cur ∈ st₁.ctorNfs.toList := by
  obtain ⟨hI, -, -⟩ := nestRoot_deriv hctx hroot hwsc hh hpar css {} outs st₀ hrun hcl
    derivCache_empty
  obtain ⟨-, hall, hl⟩ := nestSeeds_deriv hctx hroot hwsc seeds st₀ st₁ hseeds hok hI
  refine ⟨hl, fun s hs => ?_⟩
  obtain ⟨grp, ts, hD, hmem, hTR⟩ := hall s hs
  obtain ⟨⟨n, us, ds⟩, nPc⟩ := s
  cases hD with
  | seed hnm hquot hC hds hdsw hleaf hmem' hfr =>
    have hfrec := hTR (.node [] [] ⟨n, us, ds⟩ grp ts) (by
      simp [PosTree.forest, PosTree.nodes])
    have hty := posD_ctors_typed hfr
    obtain ⟨ctors, hctors, hxs⟩ := hty
    refine ⟨grp, ctors, hctors, hmem, fun x hx => ?_⟩
    obtain ⟨crest, ks, nds, cur, ts', -, -, hcrest, -, -, htele, -⟩ := hxs x hx
    exact ⟨nds, cur, hfrec.entry hctors hx hcrest htele⟩

end Seeds

section Classes

variable {env : Env} {ctx : NestCtx}

/-- **A seed frame's entry, read back**: its constructor, levels and parameters are the seed's,
the parameters read back at the empty stack (`nodeRb`). -/
theorem seedEntry_form (X : List NestHole) (hi : Nat) (us : List Level) (ds : List Expr)
    (cv : ConstantVal) (nds : List Expr) (cur : Expr) (hds : ∀ x ∈ ds, x.fvarB ≤ ctx.hiAt 0) :
    (nestCtorNf ctx (X ++ []) hi us ds cv nds cur).ctor = cv.name ∧
    (nestCtorNf ctx (X ++ []) hi us ds cv nds cur).lvls = us ∧
    (nestCtorNf ctx (X ++ []) hi us ds cv nds cur).ds = ds.map (nodeRb ctx []) := by
  refine ⟨rfl, rfl, ?_⟩
  show ds.map (·.replaceFVars (nestHoleImg ctx (X ++ []))) = ds.map (nodeRb ctx [])
  refine List.map_congr_left fun x hx => ?_
  exact replaceFVars_congr_belowD (d := ctx.hiAt 0)
    (fun v hv => nestHoleImg_append X [] hv) x (ConLeche.Expr.fvarB_le (hds x hx))

/-- **An outside class has an entry for each constructor of its container** in the final
table, and matches it: a seeded class `I.{us} ds` (`nestSeedOf`), whose parameters lie below the
walk's parameters and the class's prefix. -/
theorem outsideClass_entry {holes : List Expr} (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf env dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w)
    (hh : nestHoles ctx = some holes) (hpar : ∀ x ∈ ctx.params, Expr.WScoped (ctx.hiAt 0) x)
    {css : List (List (ConstantVal × Nat))} {outs : List (List (List NestFieldKind × Expr))}
    {st₀ : NestState} (hcl : ∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false)
    (hrun : nestRoot (pureOps .verified) env ctx holes css {} = .ok (outs, st₀))
    {seeds : List (NestKey × Nat)} {st₁ : NestState}
    (hseeds : nestSeeds (pureOps .verified) env ctx seeds st₀ = .ok st₁)
    (hok : ∀ s ∈ seeds, SeedOk ctx s)
    (hpar' : ∀ i, i < ctx.nP → ∃ ty, ctx.params[i]? = some (.fvar i ty))
    (hlenP : ctx.params.length = ctx.nP)
    {I : Name} {us : List Level} {ds : List Expr} {nPc : Nat}
    (hmem : nestSeedOf ctx holes I us ds nPc ∈ seeds)
    {L : List (ConstantVal × Nat)} (hC : nestContainer ctx I = some (nPc, L))
    (hdsb : ∀ x ∈ ds, x.fvarsBelow ctx.nP) {pfvs : List Expr}
    (hscope : ∀ a ∈ ds, a.bvarB = 0 ∧ a.fvarB ≤ pfvs.length) {envC : Env} {p : BlockShape}
    {formerTys : List Expr} :
    ∀ x ∈ L, ∃ e ∈ st₁.ctorNfs.toList, e.ctor = x.1.name ∧
      targetClassMatch (pureOps .verified) envC p formerTys pfvs us ds e.lvls e.ds = .ok true := by
  intro x hx
  obtain ⟨-, hall⟩ := seed_entries hctx hroot hwsc hh hpar hcl hrun hseeds hok
  obtain ⟨grp, ctors, hctors, hcn, hent⟩ := hall _ hmem
  obtain ⟨hnm, hquot, -, hlen, hleaf, hbound⟩ := hok _ hmem
  have hC' : nestContainer ctx (nestSeedOf ctx holes I us ds nPc).1.cname =
      some ((nestSeedOf ctx holes I us ds nPc).1.ds.length, L) := by
    show nestContainer ctx I = _
    rw [hlen]; exact hC
  obtain ⟨nds, cur, hmemE⟩ := hent x (groupCtors_mem hctors hcn hC' x hx)
  have hform := seedEntry_form (ctx := ctx) (grpNews (nestSeedOf ctx holes I us ds nPc).1.lvls
      (nestSeedOf ctx holes I us ds nPc).1.ds (ctx.hiAt 0) grp).reverse (ctx.hiAt 0 + grp.length)
    (nestSeedOf ctx holes I us ds nPc).1.lvls (nestSeedOf ctx holes I us ds nPc).1.ds x.1 nds cur
    (fun y hy => (hbound y hy).2)
  refine ⟨_, hmemE, hform.1, ?_⟩
  rw [hform.2.1, hform.2.2]
  exact targetClassMatch_self hscope (seed_readback hh hpar' hlenP hdsb)

/-- **A member class has an entry for each constructor of its member** in the final table, at the
block's own levels and parameters, and matches it. -/
theorem memberClass_entry {holes : List Expr} (hctx : NestCtxOk ctx) (hroot : NestRootOk ctx)
    (hwsc : ∀ dep e w, (pureOps .verified).whnf env dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w)
    (hh : nestHoles ctx = some holes) (hpar : ∀ x ∈ ctx.params, Expr.WScoped (ctx.hiAt 0) x)
    {css : List (List (ConstantVal × Nat))} {outs : List (List (List NestFieldKind × Expr))}
    {st₀ : NestState} (hcl : ∀ cs ∈ css, ∀ x ∈ cs, x.1.type.hasFvar = false)
    (hrun : nestRoot (pureOps .verified) env ctx holes css {} = .ok (outs, st₀))
    {seeds : List (NestKey × Nat)} {st₁ : NestState}
    (hseeds : nestSeeds (pureOps .verified) env ctx seeds st₀ = .ok st₁)
    (hok : ∀ s ∈ seeds, SeedOk ctx s) {c : Nat} {cs : List (ConstantVal × Nat)}
    (hc : css[c]? = some cs) {ds : List Expr} {pfvs : List Expr}
    (hscope : ∀ a ∈ ds, a.bvarB = 0 ∧ a.fvarB ≤ pfvs.length)
    (hds : ConLeche.ErasedEqs ds ctx.params) {envC : Env} {p : BlockShape} {formerTys : List Expr} :
    ∀ x ∈ cs, ∃ e ∈ st₁.ctorNfs.toList, e.ctor = x.1.name ∧
      targetClassMatch (pureOps .verified) envC p formerTys pfvs (ctx.lps.map .param) ds
        e.lvls e.ds = .ok true := by
  intro x hx
  obtain ⟨-, hroots⟩ := root_entries hctx hroot hwsc hh hpar hcl hrun
  obtain ⟨l, hl⟩ := (seed_entries hctx hroot hwsc hh hpar hcl hrun hseeds hok).1
  obtain ⟨nds, cur, hmemE⟩ := hroots c cs hc x hx
  refine ⟨_, by rw [hl]; exact List.mem_append_left _ hmemE, rfl, ?_⟩
  rw [rootEntry_form hroot x nds cur]
  exact targetClassMatch_self hscope hds

set_option linter.unusedSimpArgs false in
/-- **A matched entry makes the class's recorded constructors nonempty**: a table entry of a
constructor of the class, matched by the class, is among `targetMajorNfs`' results (when the run
succeeds). -/
theorem targetMajorNfs_mem {env : Env} {p : BlockShape} {formerTys pfvs : List Expr}
    {us : List Level} {ds : List Expr} {ctors : List (ConstantVal × Nat)} :
    ∀ (es l : List NestCtorNf),
      targetMajorNfs (pureOps .verified) env p formerTys pfvs us ds ctors es = .ok l →
      ∀ e ∈ es, ctors.any (·.1.name == e.ctor) = true →
        targetClassMatch (pureOps .verified) env p formerTys pfvs us ds e.lvls e.ds = .ok true →
        e ∈ l
  | [], l, _, e, he, _, _ => by simp at he
  | e' :: es, l, h, e, he, hany, hmatch => by
    unfold targetMajorNfs at h
    cases hr : targetMajorNfs (pureOps .verified) env p formerTys pfvs us ds ctors es with
    | error err => simp [hr, bind, Except.bind] at h
    | ok rest =>
      simp only [hr, bind, Except.bind] at h
      rcases List.mem_cons.mp he with rfl | he'
      · simp only [hany, ite_true, hmatch, pure, Except.pure] at h
        simp only [Except.ok.injEq] at h
        subst h; exact List.mem_cons_self
      · have ih := targetMajorNfs_mem es rest hr e he' hany hmatch
        by_cases hcond : (ctors.any fun x => x.1.name == e'.ctor) = true
        · simp only [hcond, ite_true] at h
          cases hmm : targetClassMatch (pureOps .verified) env p formerTys pfvs us ds e'.lvls
              e'.ds with
          | error err => simp [hmm, bind, Except.bind] at h
          | ok b =>
            cases b
            · simp [hmm, bind, Except.bind, pure, Except.pure] at h
              subst h; exact ih
            · simp [hmm, bind, Except.bind, pure, Except.pure] at h
              subst h; exact List.mem_cons_of_mem _ ih
        · have hf : (ctors.any fun x => x.1.name == e'.ctor) = false := by simpa using hcond
          simp [hf, pure, Except.pure] at h
          subst h; exact ih

/-- **The class's recorded constructors are nonempty** when one of its constructors has a
matched entry in the table. -/
theorem targetMajorNfs_ne_nil {env : Env} {p : BlockShape} {formerTys pfvs : List Expr}
    {us : List Level} {ds : List Expr} {ctors : List (ConstantVal × Nat)}
    {es l : List NestCtorNf}
    (h : targetMajorNfs (pureOps .verified) env p formerTys pfvs us ds ctors es = .ok l)
    {e : NestCtorNf} (he : e ∈ es) {x : ConstantVal × Nat} (hx : x ∈ ctors)
    (hname : e.ctor = x.1.name)
    (hmatch : targetClassMatch (pureOps .verified) env p formerTys pfvs us ds e.lvls e.ds = .ok true) :
    l ≠ [] := by
  have hany : ctors.any (·.1.name == e.ctor) = true :=
    List.any_eq_true.mpr ⟨x, hx, by simp [hname]⟩
  intro hl
  have := targetMajorNfs_mem es l h e he hany hmatch
  simp [hl] at this

end Classes

end VLean.Families.NestedOwnRows
