import Proof.Families.NestedLiteralWalkRename
import Proof.Families.NestedLiteralRules

/-!
# The renamed walk with whnf support supplied per node

`LiteralWalkQ T TC` is `LiteralWalkP` with the weak-head premise at each leaf node (a constant
field, a hole, a frame hole and a container occurrence) replaced by membership in the predicates
`T` and `TC`. `LiteralWalkQ.rename` transports such a derivation along a constant renaming to a
`LiteralWalkP` of the target environment, given that the renamed terms of `T` and `TC` are weak-head
normal in the TARGET environment. The source environment's inert-head names are not constrained:
the target inertness is a finite certificate for exactly the nodes the derivation uses.
`LiteralWalkP.toQ` embeds an ordinary derivation, with its own whnf certificates as `T` and `TC`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedLiteralWalkLift
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralKeys
  VLean.Families.NestedLiteralWalkRows VLean.FamilySoundness.NestedLiteralInference
  VLean.Families.NestedLiteralWhnf

inductive LiteralWalkQ (T TC : Expr → Prop) (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) :
    Nat → PosJR → Prop where
  | const {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      (hlit : T e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      LiteralWalkQ T TC P env ctx (n + 1) (.field act prog dep kb e .ordinary e)
  | pi {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {a b : Expr}
      {k : NestFieldKind} {nb : Expr}
      (hocc : (Expr.forallE a b).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hm : m < n)
      (hb : LiteralWalkQ T TC P env ctx m
        (.field act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) k nb)) :
      LiteralWalkQ T TC P env ctx n (.field act prog dep kb (.forallE a b) k (.forallE a (nb.abstract1 dep)))
  | hole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr} {i : Nat}
      {ty : Expr}
      (hlit : T e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.nP ≤ i) (hhi : i < ctx.hiAt 0)
      (hlen : e.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      LiteralWalkQ T TC P env ctx (n + 1)
        (.field act prog dep kb e
          (if kb = 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP)) e)
  | frameHole {n : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      {i : Nat} {ty : Expr} {h : NestHole}
      (hlit : T e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .fvar i ty) (hlo : ctx.hiAt 0 ≤ i) (hhi : i < ctx.hiAt prog.length)
      (hk : prog.reverse[i - ctx.hiAt 0]? = some h)
      (hfree : ∀ x ∈ e.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (har : e.getAppArgs.length = h.nIdx) :
      LiteralWalkQ T TC P env ctx (n + 1) (.field act prog dep kb e .inProgress e)
  | cont {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
      {c : Name} {us : List Level} {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr}
      {grp : List (Name × Expr)}
      (hlit : TC e)
      (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hfn : e.getAppFn = .const c us) (hnm : ctx.names.contains c = false)
      (hC : nestContainer ctx c = some (nPc, L)) (hlen : e.getAppArgs.length = nPc + nI)
      (hquot : c ≠ quotName)
      (hidx : ∀ x ∈ e.getAppArgs.drop nPc,
        x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hds : ∀ x ∈ e.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
      (hdsw : ∀ x ∈ e.getAppArgs.take nPc, Expr.WScoped (ctx.hiAt prog.length) x)
      (hsc : ProgScoped ctx prog)
      (hnI : NestInstLit ctx (ctx.hiAt prog.length) ⟨c, us, e.getAppArgs.take nPc⟩ nI cty)
      (hact : ⟨c, us, e.getAppArgs.take nPc⟩ ∉ act)
      (hhead : (grp.headD default).1 = c)
      (hm : m < n)
      (hfr : LiteralWalkQ T TC P env ctx m
        (.frame act (nestWalkStack ctx prog (e.getAppArgs.take nPc)) us (e.getAppArgs.take nPc)
          grp)) :
      LiteralWalkQ T TC P env ctx n (.field act prog dep kb e (.nested (kb != 0)) e)
  | frame {n m : Nat} {act : List NestKey} {prog : List NestHole} {us : List Level}
      {ds : List Expr} {grp : List (Name × Expr)} {ctors : List (ConstantVal × Nat)}
      (hne : grp ≠ [])
      (hhd : ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ quotName)
      (hhdC : ∃ L, nestContainer ctx (grp.headD default).1 = some (ds.length, L))
      (hnd : (grp.map (·.1)).Nodup)
      (hinst : ∀ p ∈ grp, ∃ nI, NestInstLit ctx (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ nI p.2)
      (hblk : ∀ p ∈ grp.tail, (nestBlockOf ctx (grp.headD default).1).contains p.1 = true)
      (hgrp : grp.map (·.1) = (grp.headD default).1 :: nestFrameMates ctx (grp.headD default).1)
      (hctors : groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
      (hkty : ∀ p ∈ grp, FamilyKeyLit ctx env (ctx.hiAt prog.length) p.1 us ds)
      (hm : m ≤ n)
      (hwalk : LiteralWalkQ T TC P env ctx m
        (.ctors (grpKeys us ds grp ++ act)
          ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (grpHoles (ctx.hiAt prog.length) grp) ctors)) :
      LiteralWalkQ T TC P env ctx n (.frame act prog us ds grp)
  | ctorsNil {n : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat} {us : List Level}
      {ds : List Expr} {names : List Name} {holes : List Expr} :
      LiteralWalkQ T TC P env ctx n (.ctors act prog hi us ds names holes [])
  | ctorsCons {n m₁ m₂ : Nat} {act : List NestKey} {prog : List NestHole} {hi : Nat}
      {us : List Level} {ds : List Expr} {names : List Name} {holes : List Expr} {cv : ConstantVal}
      {nF : Nat} {cs : List (ConstantVal × Nat)} {crest : Expr} {sv : Level}
      {ks : List NestFieldKind} {nds : List Expr} {cur : Expr}
      (hnd : Name.nodup cv.levelParams = true)
      (hcrest : nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
        = some crest)
      (hinfer : LiteralInfer env hi crest (.sort sv))
      (hrow : P (nestCtorNf ctx prog hi us ds cv nds cur))
      (hm₁ : m₁ ≤ n)
      (htele : LiteralWalkQ T TC P env ctx m₁ (.tele act prog hi nF 0 crest ks nds cur))
      (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) = false)
      (hres : nestResHead cur = true)
      (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
      (hm₂ : m₂ ≤ n)
      (hrest : LiteralWalkQ T TC P env ctx m₂ (.ctors act prog hi us ds names holes cs)) :
      LiteralWalkQ T TC P env ctx n (.ctors act prog hi us ds names holes ((cv, nF) :: cs))
  | teleNil {n : Nat} {act : List NestKey} {prog : List NestHole} {base j : Nat} {cur : Expr} :
      LiteralWalkQ T TC P env ctx n (.tele act prog base 0 j cur [] [] cur)
  | teleCons {n m₁ m₃ : Nat} {act : List NestKey} {prog : List NestHole} {base nF j : Nat}
      {a b : Expr} {k : NestFieldKind} {nd : Expr} {ks : List NestFieldKind}
      {nds : List Expr} {res : Expr}
      (hm₁ : m₁ ≤ n)
      (ha : LiteralWalkQ T TC P env ctx m₁ (.field act prog (base + j) 0 a k nd))
      (hm₃ : m₃ ≤ n)
      (hb : LiteralWalkQ T TC P env ctx m₃
        (.tele act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) ks nds res)) :
      LiteralWalkQ T TC P env ctx n
        (.tele act prog base (nF + 1) j (.forallE a b) (k :: ks) (nd :: nds) res)



section Main
variable (c : Name → Name) (find' : Name → Option ConstantInfo) (ctx : NestCtx)
variable {c find' ctx}

theorem LiteralWalkQ.rename (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hquot : QuotAvoid c ctx.find?) {env env' : Env} {T TC : Expr → Prop} {P P' : NestCtorNf → Prop}
    (hI : InstRenamedLookups c env env')
    (hT : ∀ e, T e → WalkWhnf env' (renameExpr c id e))
    (hTC : ∀ e, TC e → LiteralWhnf env' (renameExpr c id e)) (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?) (hrow : ∀ e, P e → P' (renameNf c e))
    {n : Nat} {J : PosJR} (h : LiteralWalkQ T TC P env ctx n J) :
    LiteralWalkP P' env' (renameCtx c find' ctx) n (renameJR c J) := by
  induction h with
  | const hlit hocc =>
    exact .const (hT _ hlit) (by rw [occ_rename c find' ctx inj]; exact hocc)
  | @pi n m act prog dep kb a b k nb hocc ha hm hb ihb =>
    have hb' : LiteralWalkP P' env' (renameCtx c find' ctx) m
        (.field (act.map (renameKey c)) (prog.map (renameHole c)) (dep + 1) (kb + 1)
          ((renameExpr c id b).instantiate1 (.fvar dep (renameExpr c id a))) k (renameExpr c id nb)) := by
      simpa [renameJR, renameExpr_instantiate1, renameExpr] using ihb
    have := LiteralWalkP.pi (P := P') (env := env') (ctx := renameCtx c find' ctx)
      (act := act.map (renameKey c)) (prog := prog.map (renameHole c)) (dep := dep) (kb := kb)
      (a := renameExpr c id a) (b := renameExpr c id b) (k := k) (nb := renameExpr c id nb)
      (by
        have := occ_rename c find' ctx inj prog (.forallE a b)
        simp only [renameExpr] at this
        rw [this]; exact hocc)
      (by rw [occ_rename c find' ctx inj]; exact ha) hm hb'
    simpa [renameJR, renameExpr, renameExpr_abstract1] using this
  | @hole n act prog dep kb e i ty hlit hocc hfn hlo hhi hlen hfree =>
    refine .hole (ty := renameExpr c id ty) (hT _ hlit)
      (by rw [occ_rename c find' ctx inj]; exact hocc)
      (by rw [renameExpr_getAppFn, hfn]; rfl) hlo (by rw [renameCtx_hiAt]; exact hhi)
      (by rw [renameExpr_getAppArgs, List.length_map]; exact hlen)
      (fun x hx => by
        rw [renameExpr_getAppArgs, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [occ_rename c find' ctx inj]; exact hfree y hy)
  | @frameHole n act prog dep kb e i ty hh hlit hocc hfn hlo hhi hk hfree har =>
    refine .frameHole (ty := renameExpr c id ty) (h := renameHole c hh) (hT _ hlit)
      (by rw [occ_rename c find' ctx inj]; exact hocc)
      (by rw [renameExpr_getAppFn, hfn]; rfl) (by rw [renameCtx_hiAt]; exact hlo)
      (by rw [renameCtx_hiAt]; simpa using hhi)
      (by
        rw [renameCtx_hiAt, ← List.map_reverse, List.getElem?_map, hk]; rfl)
      (fun x hx => by
        rw [renameExpr_getAppArgs, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [occ_rename c find' ctx inj]; exact hfree y hy)
      (by rw [renameExpr_getAppArgs, List.length_map]; exact har)
  | cont hlit hocc hfn hnm hC hlen hq hidx hds hdsw hsc hnI hact hhead hm hfr ihfr =>
    exact cont_rename c find' ctx inj hanon hquot hF hR (hTC _ hlit) hocc hfn hnm hC hlen hq hidx hds hdsw hsc
      hnI hact hhead hm ihfr
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ihwalk =>
    exact frame_rename c find' ctx inj hquot hI hF hR hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm ihwalk
  | ctorsNil => exact .ctorsNil
  | @ctorsCons n m₁ m₂ act prog hi us ds names holes cv nF cs crest sv ks nds cur hnd hcrest hinfer
      hr hm₁ htele hu4 hres hidx hm₂ hrest ihtele ihrest =>
    have hcrest' : nestCrest (names.map c) us (ds.map (renameExpr c id)) (holes.map (renameExpr c id))
        ((renameConstantVal c id cv).type.instantiateLevelParams
          (renameConstantVal c id cv).levelParams us) = some (renameExpr c id crest) := by
      have := crest_rename c inj names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
      rw [hcrest] at this
      simp only [renameConstantVal, List.map_id, renameExpr_instantiateLevelParams] at this ⊢
      simpa using this
    have hinfer' : LiteralInfer env' hi (renameExpr c id crest) (.sort sv) := by
      simpa [renameExpr, renameLevel_id] using literalInferI_rename hI hinfer
    have hrow' : P' (nestCtorNf (renameCtx c find' ctx) (prog.map (renameHole c)) hi us
        (ds.map (renameExpr c id)) (renameConstantVal c id cv) (nds.map (renameExpr c id))
        (renameExpr c id cur)) := by
      rw [nestCtorNf_rename c find' ctx hanon]; exact hrow _ hr
    refine .ctorsCons (cv := renameConstantVal c id cv) (nF := nF) (crest := renameExpr c id crest)
      (sv := sv) (ks := ks) (nds := nds.map (renameExpr c id)) (cur := renameExpr c id cur)
      (by simpa [renameConstantVal] using hnd) hcrest' hinfer' hrow' hm₁ ihtele ?_ ?_ ?_ hm₂ ihrest
    · rw [← renameExpr_closeTelescope c id nds hi cur]
      simp only [structUsedLater_rename]
      exact hu4
    · rw [nestResHead_rename]; exact hres
    · simp only [renameExpr_getAppArgs, renameCtx_names, renameCtx_nP, List.all_map,
        Function.comp_def, nestOcc_rename c inj]
      exact hidx
  | teleNil => exact .teleNil
  | @teleCons n m₁ m₃ act prog base nF j a b k nd ks nds res hm₁ ha hm₃ hb ihha ihhb =>
    have hb' : LiteralWalkP P' env' (renameCtx c find' ctx) m₃
        (.tele (act.map (renameKey c)) (prog.map (renameHole c)) base nF (j + 1)
          ((renameExpr c id b).instantiate1 (.fvar (base + j) (renameExpr c id a))) ks
          (nds.map (renameExpr c id)) (renameExpr c id res)) := by
      simpa [renameJR, renameExpr_instantiate1, renameExpr] using ihhb
    have := LiteralWalkP.teleCons (P := P') (env := env') (ctx := renameCtx c find' ctx) hm₁ ihha hm₃ hb'
    simpa [renameJR, renameExpr] using this

end Main

/-- An ordinary derivation, with its own whnf certificates. -/
theorem LiteralWalkP.toQ {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx} {n : Nat} {J : PosJR}
    (h : LiteralWalkP P env ctx n J) :
    LiteralWalkQ (WalkWhnf env) (LiteralWhnf env) P env ctx n J := by
  induction h with
  | const hlit hocc => exact .const hlit hocc
  | pi hocc ha hm hb ihb => exact .pi hocc ha hm ihb
  | hole hlit hocc hfn hlo hhi hlen hfree => exact .hole hlit hocc hfn hlo hhi hlen hfree
  | frameHole hlit hocc hfn hlo hhi hk hfree har => exact .frameHole hlit hocc hfn hlo hhi hk hfree har
  | cont hlit hocc hfn hnm hC hlen hq hidx hds hdsw hsc hnI hact hhead hm hfr ihfr =>
    exact .cont hlit hocc hfn hnm hC hlen hq hidx hds hdsw hsc hnI hact hhead hm ihfr
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ihwalk =>
    exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm ihwalk
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hinfer hrow hm₁ htele hu4 hres hidx hm₂ hrest ihtele ihrest =>
    exact .ctorsCons hnd hcrest hinfer hrow hm₁ ihtele hu4 hres hidx hm₂ ihrest
  | teleNil => exact .teleNil
  | teleCons hm₁ ha hm₃ hb ihha ihhb => exact .teleCons hm₁ ihha hm₃ ihhb

end VLean.FamilySoundness.NestedLiteralWalkLift
