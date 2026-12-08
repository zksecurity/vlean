import Proof.Families.NestedLiteralWalkRows
import Proof.Families.NestedWalkContexts
import ConLeche.Verify.LooseBVar

/-!
# The literal walk with rows, transported along a constant renaming

Every rule of `LiteralWalkP` transports to the renamed context (`renameCtx`), the renamed
environment's weak lookups and the renamed judgment (`renameJR`: keys, holes, constructors and
groups mapped). Levels, depths, binder counts and fuel stay fixed. The constant map is globally
injective and fixes the anonymous name and `quotName`; the recorded rows are only required to
map to rows of the target predicate.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedLiteralWalkRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralKeys
  VLean.Families.NestedLiteralWalkRows VLean.FamilySoundness.NestedLiteralInference
  VLean.Families.NestedLiteralWhnf

/-! ## Expressions -/

theorem fvarRange_rename (c : Name → Name) (e : Expr) :
    (renameExpr c id e).fvarRange = e.fvarRange := by
  induction e <;> simp_all [renameExpr, Expr.fvarRange]

theorem bvarBound_rename (c : Name → Name) (e : Expr) :
    (renameExpr c id e).bvarBound = e.bvarBound := by
  induction e <;> simp_all [renameExpr, Expr.bvarBound]

theorem fvarB_rename (c : Name → Name) (e : Expr) : (renameExpr c id e).fvarB = e.fvarB := by
  rw [Expr.fvarB_eq, Expr.fvarB_eq, fvarRange_rename]

theorem bvarB_rename (c : Name → Name) (e : Expr) : (renameExpr c id e).bvarB = e.bvarB := by
  rw [Expr.bvarB_eq, Expr.bvarB_eq, bvarBound_rename]

theorem hasLooseBVar_rename (c : Name → Name) (e : Expr) :
    ∀ i, (renameExpr c id e).hasLooseBVar i = e.hasLooseBVar i := by
  induction e <;> simp_all [renameExpr, Expr.hasLooseBVar]

theorem hasLooseBVarB_rename (c : Name → Name) (i : Nat) (e : Expr) :
    (renameExpr c id e).hasLooseBVarB i = e.hasLooseBVarB i := by
  rw [Expr.hasLooseBVarB_eq, Expr.hasLooseBVarB_eq, hasLooseBVar_rename]

theorem wscoped_rename (c : Name → Name) (e : Expr) :
    ∀ d, Expr.WScoped d e → Expr.WScoped d (renameExpr c id e) := by
  induction e with
  | fvar i ty ih => intro d h; simp only [renameExpr, Expr.WScoped] at h ⊢; exact ⟨h.1, ih _ h.2⟩
  | app f a ihf iha => intro d h; simp only [renameExpr, Expr.WScoped] at h ⊢; exact ⟨ihf _ h.1, iha _ h.2⟩
  | lam t b iht ihb => intro d h; simp only [renameExpr, Expr.WScoped] at h ⊢; exact ⟨iht _ h.1, ihb _ h.2⟩
  | forallE t b iht ihb => intro d h; simp only [renameExpr, Expr.WScoped] at h ⊢; exact ⟨iht _ h.1, ihb _ h.2⟩
  | letE t v b iht ihv ihb =>
    intro d h; simp only [renameExpr, Expr.WScoped] at h ⊢; exact ⟨iht _ h.1, ihv _ h.2.1, ihb _ h.2.2⟩
  | proj s i e ih => intro d h; simp only [renameExpr, Expr.WScoped] at h ⊢; exact ih _ h
  | bvar _ => intro d h; trivial
  | sort _ => intro d h; simp only [renameExpr, Expr.WScoped]
  | const _ _ => intro d h; simp only [renameExpr, Expr.WScoped]
  | lit _ => intro d h; trivial

theorem renameExpr_injective (c : Name → Name) (inj : Function.Injective c) :
    Function.Injective (renameExpr c id) := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [renameExpr]
  | fvar i t ih =>
    intro b h
    cases b <;> simp only [renameExpr, reduceCtorEq, Expr.fvar.injEq] at h
    rename_i j u
    obtain ⟨h1, h2⟩ := h
    rw [h1, ih h2]
  | sort u => intro b h; cases b <;> simp_all [renameExpr, renameLevel_id]
  | const n us =>
    intro b h; cases b <;> simp_all [renameExpr, renameLevels_id, inj.eq_iff]
  | app f a ihf iha =>
    intro b h
    cases b <;> simp only [renameExpr, reduceCtorEq, Expr.app.injEq] at h
    rw [ihf h.1, iha h.2]
  | lam t x iht ihx =>
    intro b h
    cases b <;> simp only [renameExpr, reduceCtorEq, Expr.lam.injEq] at h
    rw [iht h.1, ihx h.2]
  | forallE t x iht ihx =>
    intro b h
    cases b <;> simp only [renameExpr, reduceCtorEq, Expr.forallE.injEq] at h
    rw [iht h.1, ihx h.2]
  | letE t v x iht ihv ihx =>
    intro b h
    cases b <;> simp only [renameExpr, reduceCtorEq, Expr.letE.injEq] at h
    rw [iht h.1, ihv h.2.1, ihx h.2.2]
  | lit l => intro b h; cases b <;> simp_all [renameExpr]
  | proj s i e ih =>
    intro b h
    cases b <;> simp only [renameExpr, reduceCtorEq, Expr.proj.injEq] at h
    rw [inj h.1, h.2.1, ih h.2.2]

theorem piBinders_length_rename (c : Name → Name) (e : Expr) :
    (renameExpr c id e).piBinders.1.length = e.piBinders.1.length := by
  induction e with
  | forallE t b _ ihb => simp [renameExpr, Expr.piBinders, ihb]
  | _ => simp [renameExpr, Expr.piBinders]

theorem piBinders_snd_rename (c : Name → Name) (e : Expr) :
    (renameExpr c id e).piBinders.2 = renameExpr c id e.piBinders.2 := by
  induction e with
  | forallE t b _ ihb => simp [renameExpr, Expr.piBinders, ihb]
  | _ => simp [renameExpr, Expr.piBinders]

theorem piBinders_any_rename (c : Name → Name) (inj : Function.Injective c) (names : List Name)
    (lo hi : Nat) (e : Expr) :
    ((renameExpr c id e).piBinders.1.any fun b => b.nestOcc (names.map c) lo hi) =
      (e.piBinders.1.any fun b => b.nestOcc names lo hi) := by
  induction e with
  | forallE t b _ ihb => simp [renameExpr, Expr.piBinders, ihb, nestOcc_rename c inj]
  | _ => simp [renameExpr, Expr.piBinders]

theorem structUsedLater_rename (c : Name → Name) (cty : Expr) (nP j : Nat) :
    structUsedLater (renameExpr c id cty) nP j = structUsedLater cty nP j := by
  simp only [structUsedLater, renameExpr_stripPis]
  cases cty.stripPis (nP + j + 1) with
  | none => rfl
  | some p => simp [hasLooseBVarB_rename]

theorem nestResHead_rename (c : Name → Name) (e : Expr) :
    nestResHead (renameExpr c id e) = nestResHead e := by
  simp only [nestResHead, renameExpr_getAppFn]
  cases h : e.getAppFn <;> simp [renameExpr, h]

/-! ## The renamed judgment -/

def renameNf (c : Name → Name) (e : NestCtorNf) : NestCtorNf :=
  ⟨c e.ctor, e.lvls, e.ds.map (renameExpr c id), renameExpr c id e.ty⟩

def renameGrp (c : Name → Name) (grp : List (Name × Expr)) : List (Name × Expr) :=
  grp.map fun p => (c p.1, renameExpr c id p.2)

def renameJR (c : Name → Name) : PosJR → PosJR
  | .field act prog dep kb e k nf =>
    .field (act.map (renameKey c)) (prog.map (renameHole c)) dep kb (renameExpr c id e) k
      (renameExpr c id nf)
  | .tele act prog base nF j cur ks nds res =>
    .tele (act.map (renameKey c)) (prog.map (renameHole c)) base nF j (renameExpr c id cur) ks
      (nds.map (renameExpr c id)) (renameExpr c id res)
  | .ctors act prog hi us ds names holes cs =>
    .ctors (act.map (renameKey c)) (prog.map (renameHole c)) hi us (ds.map (renameExpr c id))
      (names.map c) (holes.map (renameExpr c id)) (cs.map (renameCtor c))
  | .frame act prog us ds grp =>
    .frame (act.map (renameKey c)) (prog.map (renameHole c)) us (ds.map (renameExpr c id))
      (renameGrp c grp)

section Ctx
variable (c : Name → Name) (find' : Name → Option ConstantInfo) (ctx : NestCtx)

theorem renameCtx_hiAt (k : Nat) : (renameCtx c find' ctx).hiAt k = ctx.hiAt k := by
  simp [NestCtx.hiAt, renameCtx]

theorem renameCtx_names : (renameCtx c find' ctx).names = ctx.names.map c := rfl
theorem renameCtx_nP : (renameCtx c find' ctx).nP = ctx.nP := rfl
theorem renameCtx_find : (renameCtx c find' ctx).find? = find' := rfl
theorem renameCtx_sort : (renameCtx c find' ctx).sort = ctx.sort := rfl
theorem renameCtx_nIdxs : (renameCtx c find' ctx).nIdxs = ctx.nIdxs := rfl

theorem getD_map_anon (hanon : c .anonymous = .anonymous) (l : List Name) (k : Nat) :
    (l.map c).getD k .anonymous = c (l.getD k .anonymous) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hanon]

theorem nestHoleImg_rename (hanon : c .anonymous = .anonymous) :
    ∀ (prog : List NestHole) (i : Nat),
      nestHoleImg (renameCtx c find' ctx) (prog.map (renameHole c)) i =
        (nestHoleImg ctx prog i).map (renameExpr c id)
  | [], i => by
    simp only [nestHoleImg, List.map_nil, renameCtx_hiAt, renameCtx_nP, renameCtx_names]
    split
    · simp only [renameCtx, getD_map_anon c hanon, Option.map_some, renameExpr_mkAppN, renameExpr,
        List.map_map, renameLevels_id]
      congr 2
    · rfl
  | h :: prog, i => by
    simp only [nestHoleImg, List.map_cons, List.length_map, renameCtx_hiAt, renameHole, renameKey]
    split
    · simp only [Option.map_some, renameExpr_mkAppN, renameExpr, List.map_map]
      congr 2
      · simp [renameLevels_id]
      · apply List.map_congr_left
        intro x _
        simp only [Function.comp_apply]
        rw [replaceFVars_rename]
        congr 1
        funext j
        exact nestHoleImg_rename hanon prog j
    · exact nestHoleImg_rename hanon prog i

theorem nestCtorNf_rename (hanon : c .anonymous = .anonymous) (prog : List NestHole) (hi : Nat)
    (us : List Level) (ds : List Expr) (cv : ConstantVal) (nds : List Expr) (cur : Expr) :
    nestCtorNf (renameCtx c find' ctx) (prog.map (renameHole c)) hi us (ds.map (renameExpr c id))
      (renameConstantVal c id cv) (nds.map (renameExpr c id)) (renameExpr c id cur) =
      renameNf c (nestCtorNf ctx prog hi us ds cv nds cur) := by
  have himg : (fun i => (nestHoleImg ctx prog i).map (renameExpr c id)) =
      nestHoleImg (renameCtx c find' ctx) (prog.map (renameHole c)) := by
    funext i; exact (nestHoleImg_rename c find' ctx hanon prog i).symm
  simp only [nestCtorNf, renameNf, renameConstantVal, List.map_map, Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro x _
    rw [replaceFVars_rename, himg]
  · rw [replaceFVars_rename, himg, renameExpr_closeTelescope]

end Ctx

/-! ## Name lists -/

theorem eraseDups_map_injective (c : Name → Name) (inj : Function.Injective c) :
    ∀ (n : Nat) (l : List Name), l.length ≤ n → (l.map c).eraseDups = l.eraseDups.map c
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | n + 1, [], _ => rfl
  | n + 1, a :: as, h => by
    have e1 : (a :: as).eraseDups = a :: (as.filter fun b => (b == a) = false).eraseDups := by
      unfold List.eraseDups; rw [List.eraseDupsBy_cons]
    have e2 : ((a :: as).map c).eraseDups =
        c a :: ((as.map c).filter fun b => (b == c a) = false).eraseDups := by
      rw [List.map_cons]; unfold List.eraseDups; rw [List.eraseDupsBy_cons]
    rw [e1, e2, List.map_cons]
    have hf : (as.map c).filter (fun b => (b == c a) = false) =
        (as.filter fun b => (b == a) = false).map c := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro b _
      simp only [Function.comp_apply, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq,
        inj.eq_iff]
    rw [hf]
    have hl : (as.filter fun b => (b == a) = false).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega)
    rw [eraseDups_map_injective c inj n _ hl]

theorem filter_ne_map (c : Name → Name) (inj : Function.Injective c) (C : Name) (l : List Name) :
    (l.map c).filter (· != c C) = (l.filter (· != C)).map c := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, bne_iff_ne, ne_eq, inj.eq_iff]

section Group
variable (c : Name → Name) {find' : Name → Option ConstantInfo} {ctx : NestCtx}

theorem nestBlockOf_rename (hF : FamilyLookups c ctx.find? find') {C : Name} {cv : ConstantVal}
    {caps : IndCaps} (found : ctx.find? C = some (.indInfo cv caps)) :
    nestBlockOf (renameCtx c find' ctx) (c C) = (nestBlockOf ctx C).map c := by
  obtain ⟨caps', target, hall, -, -⟩ := hF.former C cv caps found
  simp [nestBlockOf, renameCtx, found, target, hall]

theorem nestFrameMates_rename (inj : Function.Injective c) (hF : FamilyLookups c ctx.find? find') {C : Name} {cv : ConstantVal}
    {caps : IndCaps} (found : ctx.find? C = some (.indInfo cv caps)) :
    nestFrameMates (renameCtx c find' ctx) (c C) = (nestFrameMates ctx C).map c := by
  simp only [nestFrameMates, nestBlockOf_rename c hF found, eraseDups_map_injective c inj _ _ (Nat.le_refl _),
    filter_ne_map c inj]

end Group

section Frames
variable (c : Name → Name) {find' : Name → Option ConstantInfo} {ctx : NestCtx}

theorem nestContainer_found {C : Name} {x : Nat × List (ConstantVal × Nat)}
    (h : nestContainer ctx C = some x) : ∃ cv caps, ctx.find? C = some (.indInfo cv caps) := by
  unfold nestContainer at h
  split at h
  · rename_i cv caps hf; exact ⟨cv, caps, hf⟩
  · exact nomatch h

theorem nestContainer_rename' (inj : Function.Injective c) (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?) {C : Name} {nPc : Nat} {L : List (ConstantVal × Nat)}
    (h : nestContainer ctx C = some (nPc, L)) :
    nestContainer (renameCtx c find' ctx) (c C) = some (nPc, L.map (renameCtor c)) := by
  obtain ⟨cv, caps, found⟩ := nestContainer_found h
  rw [container_rename c inj hF hR found, h]
  rfl

theorem groupCtors_rename (inj : Function.Injective c) (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?) (nPc : Nat) :
    ∀ (l : List Name) (r : List (ConstantVal × Nat)), groupCtors ctx nPc l = some r →
      groupCtors (renameCtx c find' ctx) nPc (l.map c) = some (r.map (renameCtor c))
  | [], r, h => by
    simp only [groupCtors, Option.some.injEq] at h
    subst h; rfl
  | C :: cs, r, h => by
    simp only [groupCtors] at h
    cases hc : nestContainer ctx C with
    | none => rw [hc] at h; exact nomatch h
    | some q =>
      obtain ⟨nP', L⟩ := q
      rw [hc] at h
      simp only at h
      split at h
      · rename_i hcond
        cases hr : groupCtors ctx nPc cs with
        | none => rw [hr] at h; exact nomatch h
        | some r' =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := groupCtors_rename inj hF hR nPc cs r' hr
          simp only [List.map_cons, groupCtors, nestContainer_rename' c inj hF hR hc]
          simp only [List.isEmpty_map, hcond, ite_true, ih, Option.map_some, List.map_append]
      · exact nomatch h

theorem nestWalkStack_rename (find' : Name → Option ConstantInfo) (prog : List NestHole)
    (ds : List Expr) :
    nestWalkStack (renameCtx c find' ctx) (prog.map (renameHole c)) (ds.map (renameExpr c id)) =
      (nestWalkStack ctx prog ds).map (renameHole c) := by
  simp only [nestWalkStack, List.all_map, renameCtx_hiAt, Function.comp_def, fvarB_rename]
  split <;> rfl

theorem progScoped_rename (find' : Name → Option ConstantInfo) {prog : List NestHole}
    (h : ProgScoped ctx prog) : ProgScoped (renameCtx c find' ctx) (prog.map (renameHole c)) := by
  intro i hk hget x hx
  rw [← List.map_reverse, List.getElem?_map] at hget
  cases hp : prog.reverse[i]? with
  | none => rw [hp] at hget; exact nomatch hget
  | some h0 =>
    rw [hp] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    subst hget
    simp only [renameHole, renameKey, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [renameCtx_hiAt]
    simp only [List.length_map]
    exact wscoped_rename c y _ (h i h0 hp y hy)

end Frames

section Lits
variable (c : Name → Name) {find' : Name → Option ConstantInfo} {ctx : NestCtx}

theorem nestInstLit_rename (inj : Function.Injective c) (hF : FamilyLookups c ctx.find? find')
    {hi : Nat} {key : NestKey} {nI : Nat} {cty : Expr} (h : NestInstLit ctx hi key nI cty) :
    NestInstLit (renameCtx c find' ctx) hi (renameKey c key) nI (renameExpr c id cty) := by
  obtain ⟨cvC, capsC, s, found, arity, shows, binds, inst, sortEnd, noMember, same, rfl⟩ := h
  obtain ⟨caps', target, -, -, -⟩ := hF.former key.cname cvC capsC found
  refine ⟨renameConstantVal c id cvC, caps', s, target, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [renameConstantVal, renameKey] using arity
  · rw [formerDefHeaded_rename]; exact shows
  · simp only [renameConstantVal, renameKey, List.length_map, renameExpr_stripPis]
    simpa using binds
  · have := renameExpr_instPisWith c id key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls)
    rw [inst] at this
    simp only [renameConstantVal, renameKey, renameExpr_instantiateLevelParams, List.map_id,
      Option.map_some] at this ⊢
    exact this.symm
  · rw [piBinders_snd_rename, sortEnd]; simp [renameExpr, renameLevel_id]
  · rw [renameCtx_names, renameCtx_nP, piBinders_any_rename c inj]; exact noMember
  · exact same
  · exact (piBinders_length_rename c cty).symm

theorem indRenamed_of_family (hF : FamilyLookups c ctx.find? find') :
    IndRenamedLookups c ctx (renameCtx c find' ctx) := by
  intro n cv caps found
  obtain ⟨caps', target, -, -, -⟩ := hF.former n cv caps found
  refine ⟨renameConstantVal c id cv, caps', target, by simp [renameConstantVal],
    fun h => by rw [formerDefHeaded_rename]; exact h, ?_⟩
  intro us _
  simp [renameConstantVal, renameExpr_instantiateLevelParams]

theorem familyKeyLit_rename' (hF : FamilyLookups c ctx.find? find') {env env' : Env}
    (hI : InstRenamedLookups c env env') {d : Nat} {n : Name} {us : List Level} {ds : List Expr}
    (h : FamilyKeyLit ctx env d n us ds) :
    FamilyKeyLit (renameCtx c find' ctx) env' d (c n) us (ds.map (renameExpr c id)) :=
  familyKeyLitI_rename (indRenamed_of_family c hF) hI h

end Lits

section Grp
variable (c : Name → Name)

theorem grpKeys_rename (us : List Level) (ds : List Expr) (grp : List (Name × Expr)) :
    grpKeys us (ds.map (renameExpr c id)) (renameGrp c grp) =
      (grpKeys us ds grp).map (renameKey c) := by
  simp [grpKeys, renameGrp, renameKey, List.map_map, Function.comp_def]

theorem grpNews_rename (us : List Level) (ds : List Expr) (hi : Nat) (grp : List (Name × Expr)) :
    grpNews us (ds.map (renameExpr c id)) hi (renameGrp c grp) =
      (grpNews us ds hi grp).map (renameHole c) := by
  simp [grpNews, renameGrp, renameHole, renameKey, List.map_map, Function.comp_def,
    piBinders_length_rename]

theorem grpHoles_rename (hi : Nat) (grp : List (Name × Expr)) :
    grpHoles hi (renameGrp c grp) = (grpHoles hi grp).map (renameExpr c id) := by
  unfold grpHoles renameGrp
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases grp[k]? <;> simp [renameExpr]

theorem renameGrp_map_fst (grp : List (Name × Expr)) : (renameGrp c grp).map (·.1) = (grp.map (·.1)).map c := by
  simp [renameGrp, List.map_map, Function.comp_def]

end Grp

/-! ## The transport -/

/-- The renaming keeps `Quot`'s name for no stored container other than `Quot` itself. -/
def QuotAvoid (c : Name → Name) (find : Name → Option ConstantInfo) : Prop :=
  ∀ C cv caps, find C = some (.indInfo cv caps) → C ≠ quotName → c C ≠ quotName

theorem QuotAvoid.of_fixed {c : Name → Name} (inj : Function.Injective c)
    (hquot : c quotName = quotName) (find : Name → Option ConstantInfo) : QuotAvoid c find :=
  fun _ _ _ _ hne h => hne (inj (h.trans hquot.symm))

section Main
variable (c : Name → Name) (find' : Name → Option ConstantInfo) (ctx : NestCtx)

theorem occ_rename (inj : Function.Injective c) (prog : List NestHole) (e : Expr) :
    (renameExpr c id e).nestOcc (renameCtx c find' ctx).names (renameCtx c find' ctx).nP
      ((renameCtx c find' ctx).hiAt (prog.map (renameHole c)).length) =
      e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) := by
  simp [renameCtx_hiAt, renameCtx_names, renameCtx_nP, nestOcc_rename c inj]

theorem renameKey_injective (inj : Function.Injective c) : Function.Injective (renameKey c) := by
  intro a b h
  obtain ⟨n1, l1, d1⟩ := a
  obtain ⟨n2, l2, d2⟩ := b
  simp only [renameKey, NestKey.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have := (List.map_inj_right (fun x y hxy => renameExpr_injective c inj hxy)).mp h3
  rw [inj h1, h2, this]


theorem renameGrp_length (grp : List (Name × Expr)) : (renameGrp c grp).length = grp.length := by
  simp [renameGrp]

theorem frame_rename (inj : Function.Injective c) (hquot : QuotAvoid c ctx.find?)
    {env env' : Env} {P' : NestCtorNf → Prop} (hI : InstRenamedLookups c env env')
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    {n m : Nat} {act : List NestKey} {prog : List NestHole} {us : List Level} {ds : List Expr}
    {grp : List (Name × Expr)} {ctors : List (ConstantVal × Nat)}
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
    (ihwalk : LiteralWalkP P' env' (renameCtx c find' ctx) m
      (renameJR c (.ctors (grpKeys us ds grp ++ act)
        ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
        (grpHoles (ctx.hiAt prog.length) grp) ctors))) :
    LiteralWalkP P' env' (renameCtx c find' ctx) n (renameJR c (.frame act prog us ds grp)) := by
  obtain ⟨p0, rest, rfl⟩ : ∃ p rest, grp = p :: rest := by
    cases grp with
    | nil => exact absurd rfl hne
    | cons p rest => exact ⟨p, rest, rfl⟩
  simp only [List.headD_cons] at hhd hhdC hblk hgrp
  obtain ⟨L, hL⟩ := hhdC
  obtain ⟨cv, caps, found⟩ := nestContainer_found hL
  have hw : LiteralWalkP P' env' (renameCtx c find' ctx) m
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
    exact familyKeyLit_rename' c hF hI (hkty q hq)

theorem cont_rename (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hquot : QuotAvoid c ctx.find?) {env env' : Env} {P' : NestCtorNf → Prop}
    (hK : KindRenamedLookups c env env') (hN : AvoidsNatOps c env)
    (hF : FamilyLookups c ctx.find? find') (hR : ConstructorsResolve ctx.find?)
    {n m : Nat} {act : List NestKey} {prog : List NestHole} {dep kb : Nat} {e : Expr}
    {c0 : Name} {us : List Level} {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr}
    {grp : List (Name × Expr)}
    (hlit : LiteralWhnf env e)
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
    (ihfr : LiteralWalkP P' env' (renameCtx c find' ctx) m
      (renameJR c (.frame act (nestWalkStack ctx prog (e.getAppArgs.take nPc)) us
        (e.getAppArgs.take nPc) grp))) :
    LiteralWalkP P' env' (renameCtx c find' ctx) n
      (renameJR c (.field act prog dep kb e (.nested (kb != 0)) e)) := by
  have htake : (renameExpr c id e).getAppArgs.take nPc = (e.getAppArgs.take nPc).map (renameExpr c id) := by
    rw [renameExpr_getAppArgs, List.map_take]
  have hfr : LiteralWalkP P' env' (renameCtx c find' ctx) m
      (.frame (act.map (renameKey c))
        (nestWalkStack (renameCtx c find' ctx) (prog.map (renameHole c))
          ((renameExpr c id e).getAppArgs.take nPc)) us
        ((renameExpr c id e).getAppArgs.take nPc) (renameGrp c grp)) := by
    rw [htake, nestWalkStack_rename]; exact ihfr
  refine .cont (c := c c0) (us := us) (L := L.map (renameCtor c)) (nPc := nPc) (nI := nI)
    (cty := renameExpr c id cty) (grp := renameGrp c grp) (literalWhnfK_rename hK hN hlit)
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

theorem LiteralWalkP.rename (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
    (hquot : QuotAvoid c ctx.find?) {env env' : Env} {P P' : NestCtorNf → Prop}
    (hI : InstRenamedLookups c env env') (hK : KindRenamedLookups c env env')
    (hN : AvoidsNatOps c env) (hF : FamilyLookups c ctx.find? find')
    (hR : ConstructorsResolve ctx.find?) (hrow : ∀ e, P e → P' (renameNf c e))
    {n : Nat} {J : PosJR} (h : LiteralWalkP P env ctx n J) :
    LiteralWalkP P' env' (renameCtx c find' ctx) n (renameJR c J) := by
  induction h with
  | const hlit hocc =>
    exact .const (walkWhnfK_rename hK hN hlit) (by rw [occ_rename c find' ctx inj]; exact hocc)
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
    refine .hole (ty := renameExpr c id ty) (walkWhnfK_rename hK hN hlit)
      (by rw [occ_rename c find' ctx inj]; exact hocc)
      (by rw [renameExpr_getAppFn, hfn]; rfl) hlo (by rw [renameCtx_hiAt]; exact hhi)
      (by rw [renameExpr_getAppArgs, List.length_map]; exact hlen)
      (fun x hx => by
        rw [renameExpr_getAppArgs, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [occ_rename c find' ctx inj]; exact hfree y hy)
  | @frameHole n act prog dep kb e i ty hh hlit hocc hfn hlo hhi hk hfree har =>
    refine .frameHole (ty := renameExpr c id ty) (h := renameHole c hh) (walkWhnfK_rename hK hN hlit)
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
    exact cont_rename c find' ctx inj hanon hquot hK hN hF hR hlit hocc hfn hnm hC hlen hq hidx hds hdsw hsc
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

end VLean.FamilySoundness.NestedLiteralWalkRename
