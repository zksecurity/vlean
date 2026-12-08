import Proof.Families.NestedLiteralWalkRename
import Proof.Families.NestedTypedWalk

/-!
# The typed walk, transported along a constant renaming

`NestedLiteralWalkRename.LiteralWalkP.rename` carries a literal walk to a renamed context, requiring the
source's inert kinds and the renaming's avoidance of the `Nat` operations. The typed walk keeps its
normalization (`NF`), typing (`Ty`) and family-key (`KT`) leaves as positive judgments, each carried
per node by a callback:

* `hNF`: every source normalization `NF env dep e w` gives `NF' env' dep (rename e) (rename w)`;
* `hTy`: every source typing gives the renamed typing at the target;
* `hKT`: every source key typing gives `KT'` at the renamed context, the renamed constant and parameters.

No `KindRenamedLookups` or `AvoidsNatOps` is needed: every normalization fact is transported per node.
The family lookups, the constructors' resolution, the quotient avoidance, the injective renaming fixing
the anonymous name, and the renamed lookups are as for the literal walk. The recorded rows map to the
target predicate by a row callback. The context, frame and container transports are those of
`NestedLiteralWalkRename`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedTypedWalkRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedInferredStages
  VLean.FamilySoundness.NestedTypedWalk
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralKeys
  VLean.Families.NestedLiteralWalkRows VLean.FamilySoundness.NestedLiteralInference
  VLean.Families.NestedLiteralWhnf

section Main
variable (c : Name → Name) (find' : Name → Option ConstantInfo) (ctx : NestCtx)

theorem frame_rename_typed {Ty' : Typing} {NF' : Normalization} {KT' : KeyTyping} (inj : Function.Injective c) (hquot : QuotAvoid c ctx.find?)
    {env env' : Env} {P' : NestCtorNf → Prop} (hI : InstRenamedLookups c env env')
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    {n m : Nat} {act : List NestKey} {prog : List NestHole} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    {grp : List (Name × ConLeche.Expr)} {ctors : List (ConstantVal × Nat)}
    (hne : grp ≠ [])
    (hhd : ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ quotName)
    (hhdC : ∃ L, nestContainer ctx (grp.headD default).1 = some (ds.length, L))
    (hnd : (grp.map (·.1)).Nodup)
    (hinst : ∀ p ∈ grp, ∃ nI, NestInstLit ctx (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ nI p.2)
    (hblk : ∀ p ∈ grp.tail, (nestBlockOf ctx (grp.headD default).1).contains p.1 = true)
    (hgrp : grp.map (·.1) = (grp.headD default).1 :: nestFrameMates ctx (grp.headD default).1)
    (hctors : groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
    {KT : KeyTyping}
    (hKT : ∀ d C us ds, KT ctx env d C us ds → KT' (renameCtx c find' ctx) env' d (c C) us (ds.map (renameExpr c id)))
    (hkty : ∀ p ∈ grp, KT ctx env (ctx.hiAt prog.length) p.1 us ds)
    (hm : m ≤ n)
    (ihwalk : TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) m
      (renameJR c (.ctors (grpKeys us ds grp ++ act)
        ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
        (grpHoles (ctx.hiAt prog.length) grp) ctors))) :
    TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) n (renameJR c (.frame act prog us ds grp)) := by
  obtain ⟨p0, rest, rfl⟩ : ∃ p rest, grp = p :: rest := by
    cases grp with
    | nil => exact absurd rfl hne
    | cons p rest => exact ⟨p, rest, rfl⟩
  simp only [List.headD_cons] at hhd hhdC hblk hgrp
  obtain ⟨L, hL⟩ := hhdC
  obtain ⟨cv, caps, found⟩ := nestContainer_found hL
  have hw : TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) m
      (.ctors (grpKeys us (ds.map (renameExpr c id)) (renameGrp c (p0 :: rest)) ++
          act.map (renameKey c))
        ((grpNews us (ds.map (renameExpr c id)) ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length)
          (renameGrp c (p0 :: rest))).reverse ++ prog.map (renameHole c))
        ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length + (renameGrp c (p0 :: rest)).length)
        us (ds.map (renameExpr c id)) ((renameGrp c (p0 :: rest)).map (·.1))
        (grpHoles ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length) (renameGrp c (p0 :: rest)))
        (ctors.map (renameCtor c))) := by
    have e : (.ctors (grpKeys us (ds.map (renameExpr c id)) (renameGrp c (p0 :: rest)) ++
          act.map (renameKey c))
        ((grpNews us (ds.map (renameExpr c id)) ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length)
          (renameGrp c (p0 :: rest))).reverse ++ prog.map (renameHole c))
        ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length + (renameGrp c (p0 :: rest)).length)
        us (ds.map (renameExpr c id)) ((renameGrp c (p0 :: rest)).map (·.1))
        (grpHoles ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length) (renameGrp c (p0 :: rest)))
        (ctors.map (renameCtor c)) : PosJR) =
        renameJR c (.ctors (grpKeys us ds (p0 :: rest) ++ act)
          ((grpNews us ds (ctx.hiAt prog.length) (p0 :: rest)).reverse ++ prog)
          (ctx.hiAt prog.length + (p0 :: rest).length) us ds ((p0 :: rest).map (·.1))
          (grpHoles (ctx.hiAt prog.length) (p0 :: rest)) ctors) := by
      simp only [renameJR, grpKeys_rename, grpNews_rename, grpHoles_rename, List.map_append,
        List.map_reverse, renameGrp_map_fst, renameGrp_length, List.length_map, renameCtx_hiAt]
    rw [e]; exact ihwalk
  have hhdn : (renameGrp c (p0 :: rest)).headD default = (c p0.1, renameExpr c id p0.2) := rfl
  refine .frame (ctors := ctors.map (renameCtor c)) (by simp [renameGrp]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hw
  · rw [hhdn]
    refine ⟨?_, hquot p0.1 cv caps found hhd.2⟩
    rw [renameCtx_names, contains_map_injective c inj]; exact hhd.1
  · rw [hhdn]
    exact ⟨_, by simpa using nestContainer_rename' c inj hF hR hL⟩
  · rw [renameGrp_map_fst]; exact List.Pairwise.map c (fun a b hab hcab => hab (inj hcab)) hnd
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨nI, hnI⟩ := hinst q hq
    exact ⟨nI, by simpa [renameKey, renameCtx_hiAt] using nestInstLit_rename c inj hF hnI⟩
  · intro p hp
    have hp' : p ∈ rest.map (fun p => (c p.1, renameExpr c id p.2)) := hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    show (nestBlockOf (renameCtx c find' ctx) (c p0.1)).contains (c q.1) = true
    rw [nestBlockOf_rename c hF found, contains_map_injective c inj]
    exact hblk q hq
  · show (renameGrp c (p0 :: rest)).map (·.1) = c p0.1 :: nestFrameMates (renameCtx c find' ctx) (c p0.1)
    rw [renameGrp_map_fst, nestFrameMates_rename c inj hF found, hgrp]; rfl
  · rw [renameGrp_map_fst, List.length_map]
    exact groupCtors_rename c inj hF hR ds.length _ _ hctors
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [renameCtx_hiAt, List.length_map]
    exact hKT _ _ _ _ (hkty q hq)

theorem cont_rename_typed {Ty' : Typing} {NF' : Normalization} {KT' : KeyTyping} (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hquot : QuotAvoid c ctx.find?) {env' : Env} {P' : NestCtorNf → Prop}
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e0 e : ConLeche.Expr}
    {c0 : Name} {us : List ConLeche.Level} {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : ConLeche.Expr}
    {grp : List (Name × ConLeche.Expr)}
    (hw : NF' env' dep (renameExpr c id e0) (renameExpr c id e))
    (hocc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
    (hfn : e.getAppFn = .const c0 us) (hnm : ctx.names.contains c0 = false)
    (hC : nestContainer ctx c0 = some (nPc, L)) (hlen : e.getAppArgs.length = nPc + nI)
    (hq : c0 ≠ quotName)
    (hidx : ∀ x ∈ e.getAppArgs.drop nPc,
      x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (hds : ∀ x ∈ e.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
    (hdsw : ∀ x ∈ e.getAppArgs.take nPc, Expr.WScoped (ctx.hiAt prog.length) x)
    (hsc : ProgScoped ctx prog)
    (hnI : NestInstLit ctx (ctx.hiAt prog.length) ⟨c0, us, e.getAppArgs.take nPc⟩ nI cty)
    (hact : ⟨c0, us, e.getAppArgs.take nPc⟩ ∉ act)
    (hhead : (grp.headD default).1 = c0) (hm : m < n)
    (ihfr : TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) m
      (renameJR c (.frame act (nestWalkStack ctx prog (e.getAppArgs.take nPc)) us
        (e.getAppArgs.take nPc) grp))) :
    TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) n
      (renameJR c (.field act prog dep kb e0 (.nested (kb != 0)) e)) := by
  have htake : (renameExpr c id e).getAppArgs.take nPc = (e.getAppArgs.take nPc).map (renameExpr c id) := by
    rw [renameExpr_getAppArgs, List.map_take]
  have hfr : TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) m
      (.frame (act.map (renameKey c))
        (nestWalkStack (renameCtx c find' ctx) (prog.map (renameHole c))
          ((renameExpr c id e).getAppArgs.take nPc)) us
        ((renameExpr c id e).getAppArgs.take nPc) (renameGrp c grp)) := by
    rw [htake, nestWalkStack_rename]; exact ihfr
  refine .cont (c := c c0) (us := us) (L := L.map (renameCtor c)) (nPc := nPc) (nI := nI)
    (cty := renameExpr c id cty) (grp := renameGrp c grp) hw
    (by rw [occ_rename c find' ctx inj]; exact hocc)
    (by rw [renameExpr_getAppFn, hfn]; simp [renameExpr, renameLevels_id])
    (by rw [renameCtx_names, contains_map_injective c inj]; exact hnm)
    (nestContainer_rename' c inj hF hR hC)
    (by rw [renameExpr_getAppArgs, List.length_map]; exact hlen)
    (by obtain ⟨cv, caps, found⟩ := nestContainer_found hC; exact hquot c0 cv caps found hq)
    (fun x hx => by
      rw [renameExpr_getAppArgs, ← List.map_drop, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [occ_rename c find' ctx inj]; exact hidx y hy)
    (fun x hx => by
      rw [htake, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [bvarB_rename, renameCtx_hiAt, List.length_map, fvarB_rename]; exact hds y hy)
    (fun x hx => by
      rw [htake, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [renameCtx_hiAt, List.length_map]; exact wscoped_rename c y _ (hdsw y hy))
    (progScoped_rename c find' hsc)
    (by
      have := nestInstLit_rename c inj hF hnI
      rw [htake]; simpa [renameKey, renameCtx_hiAt] using this)
    (by
      intro hmem
      rw [htake] at hmem
      obtain ⟨k, hk, hkeq⟩ := List.mem_map.mp hmem
      have : renameKey c k = renameKey c ⟨c0, us, e.getAppArgs.take nPc⟩ := by
        rw [hkeq]; simp [renameKey]
      exact hact (renameKey_injective c inj this ▸ hk))
    (by
      cases grp with
      | nil =>
        simp only [List.headD_nil] at hhead
        have h0 : c0 = Name.anonymous := hhead.symm
        simp only [renameGrp, List.map_nil, List.headD_nil]
        rw [h0, hanon]; rfl
      | cons p rest => simp [renameGrp, ← hhead])
    hm hfr


variable {c find' ctx}

/-- **A typed walk renames to a typed walk of the target**, the normalization, typing and key leaves
carried by per-node callbacks. -/
theorem TypedWalk.rename {Ty Ty' : Typing} {NF NF' : Normalization} {KT KT' : KeyTyping}
    (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hquot : QuotAvoid c ctx.find?) {env env' : Env} {P P' : NestCtorNf → Prop}
    (hI : InstRenamedLookups c env env')
    (hTy : ∀ dep e t, Ty env dep e t → Ty' env' dep (renameExpr c id e) (renameExpr c id t))
    (hNF : ∀ dep e w, NF env dep e w → NF' env' dep (renameExpr c id e) (renameExpr c id w))
    (hKT : ∀ d C us ds, KT ctx env d C us ds →
      KT' (renameCtx c find' ctx) env' d (c C) us (ds.map (renameExpr c id)))
    (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?) (hrow : ∀ e, P e → P' (renameNf c e))
    {n : Nat} {J : PosJR} (h : TypedWalk Ty NF KT P env ctx n J) :
    TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) n (renameJR c J) := by
  induction h with
  | @const n act prog dep kb e w hw hocc =>
    have hocc' : (renameExpr c id w).nestOcc (renameCtx c find' ctx).names (renameCtx c find' ctx).nP
        ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length) = false := by
      rw [occ_rename c find' ctx inj]; exact hocc
    have := TypedWalk.const (Ty := Ty') (NF := NF') (KT := KT') (P := P') (env := env')
      (ctx := renameCtx c find' ctx) (n := n) (act := act.map (renameKey c))
      (prog := prog.map (renameHole c)) (dep := dep) (kb := kb) (e := renameExpr c id e)
      (w := renameExpr c id w) (hNF dep e w hw) hocc'
    have key : renameExpr c id (if e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true then w else e) =
        if (renameExpr c id e).nestOcc (renameCtx c find' ctx).names (renameCtx c find' ctx).nP
          ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length) = true
        then renameExpr c id w else renameExpr c id e := by
      rw [occ_rename c find' ctx inj]
      split <;> rfl
    simpa [renameJR, key] using this
  | @pi n m act prog dep kb e a b k nb hw hocc ha hm hb ihb =>
    have hb' : TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) m
        (.field (act.map (renameKey c)) (prog.map (renameHole c)) (dep + 1) (kb + 1)
          ((renameExpr c id b).instantiate1 (.fvar dep (renameExpr c id a))) k (renameExpr c id nb)) := by
      simpa [renameJR, renameExpr_instantiate1, renameExpr] using ihb
    have hw' : NF' env' dep (renameExpr c id e) (.forallE (renameExpr c id a) (renameExpr c id b)) := by
      simpa [renameExpr] using hNF dep e _ hw
    have := TypedWalk.pi (Ty := Ty') (NF := NF') (KT := KT') (P := P') (env := env')
      (ctx := renameCtx c find' ctx)
      (act := act.map (renameKey c)) (prog := prog.map (renameHole c)) (dep := dep) (kb := kb)
      (e := renameExpr c id e) (a := renameExpr c id a) (b := renameExpr c id b) (k := k)
      (nb := renameExpr c id nb) hw'
      (by
        have := occ_rename c find' ctx inj prog (.forallE a b)
        simp only [renameExpr] at this
        rw [this]; exact hocc)
      (by rw [occ_rename c find' ctx inj]; exact ha) hm hb'
    simpa [renameJR, renameExpr, renameExpr_abstract1] using this
  | @hole n act prog dep kb e w i ty hw hocc hfn hlo hhi hlen hfree =>
    refine .hole (ty := renameExpr c id ty) (hNF dep e w hw)
      (by rw [occ_rename c find' ctx inj]; exact hocc)
      (by rw [renameExpr_getAppFn, hfn]; rfl) hlo (by rw [renameCtx_hiAt]; exact hhi)
      (by rw [renameExpr_getAppArgs, List.length_map]; exact hlen)
      (fun x hx => by
        rw [renameExpr_getAppArgs, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [occ_rename c find' ctx inj]; exact hfree y hy)
  | @frameHole n act prog dep kb e w i ty hh hw hocc hfn hlo hhi hk hfree har =>
    refine .frameHole (ty := renameExpr c id ty) (h := renameHole c hh) (hNF dep e w hw)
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
  | @cont n m act prog dep kb e w c0 us L nPc nI cty grp hw hocc hfn hnm hC hlen hq hidx hds hdsw hsc
      hnI hact hhead hm hfr ihfr =>
    exact cont_rename_typed c find' ctx inj hanon hquot hF hR (hNF dep e w hw) hocc hfn hnm hC hlen hq
      hidx hds hdsw hsc hnI hact hhead hm ihfr
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hm hwalk ihwalk =>
    exact frame_rename_typed c find' ctx inj hquot hI hF hR hne hhd hhdC hnd hinst hblk hgrp hctors hKT
      hkty hm ihwalk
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
    have hinfer' : Ty' env' hi (renameExpr c id crest) (.sort sv) := by
      simpa [renameExpr, renameLevel_id] using hTy hi crest _ hinfer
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
    have hb' : TypedWalk Ty' NF' KT' P' env' (renameCtx c find' ctx) m₃
        (.tele (act.map (renameKey c)) (prog.map (renameHole c)) base nF (j + 1)
          ((renameExpr c id b).instantiate1 (.fvar (base + j) (renameExpr c id a))) ks
          (nds.map (renameExpr c id)) (renameExpr c id res)) := by
      simpa [renameJR, renameExpr_instantiate1, renameExpr] using ihhb
    have := TypedWalk.teleCons (Ty := Ty') (NF := NF') (KT := KT') (P := P') (env := env')
      (ctx := renameCtx c find' ctx) hm₁ ihha hm₃ hb'
    simpa [renameJR, renameExpr] using this

end Main

end VLean.FamilySoundness.NestedTypedWalkRename
