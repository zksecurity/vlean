import Proof.Families.NestedPublicRows
import Proof.Families.NestedLiteralWalkRename
import Proof.Families.NestedGeneratorRename
import Proof.Families.NestedLiteralRules

/-!
# Public rows and literal class matches, transported along a constant renaming

The finite readings of a public row (`RowP`, `RowMatchLiteral`, `KeyMatchLiteral`) read names
only through equality comparisons: the member list, class keys, the constructor names of the
minor slots, and the aliases the literal parameter pairs may use. They therefore transport along a
globally injective constant map that fixes `Nat.zero`, to the renamed block shape, class generator,
class reading and recorded row.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicRowsRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedLiteralWalkRename
  VLean.FamilySoundness.NestedPublicRows VLean.FamilySoundness.NestedAliasCompare
  VLean.FamilySoundness.NestedLiteralMatching VLean.FamilySoundness.NestedDatumIndependence
  VLean.FamilySoundness.NestedPublicGenerator VLean.Families.NestedGeneratedRule

/-! ## The renamed block shape -/

def renameMemberShape (c : Name → Name) (m : MemberShape) : MemberShape :=
  { cvT := renameConstantVal c id m.cvT, declared := renameConstantVal c id m.declared,
    nIdx := m.nIdx, ctors := m.ctors.map fun x => (renameConstantVal c id x.1, x.2) }

def renameRecShape (c : Name → Name) (r : RecShape) : RecShape :=
  { cvR := renameConstantVal c id r.cvR, rP := r.rP, mI := r.mI, tgt := r.tgt,
    rules := r.rules.map (renameRecRule c id), isK := r.isK }

def renameBlockShape (c : Name → Name) (p : BlockShape) : BlockShape :=
  { members := p.members.map (renameMemberShape c), recs := p.recs.map (renameRecShape c),
    nP := p.nP, elim := p.elim, resSort := p.resSort, large := p.large, isProp := p.isProp }

theorem renameBlockShape_memberNames (c : Name → Name) (p : BlockShape) :
    (renameBlockShape c p).memberNames = p.memberNames.map c := by
  simp [BlockShape.memberNames, renameBlockShape, renameMemberShape, renameConstantVal,
    List.map_map, Function.comp_def]

theorem renameBlockShape_lps (c : Name → Name) (p : BlockShape) :
    (renameBlockShape c p).lps = p.lps := by
  unfold BlockShape.lps
  cases h : p.members with
  | nil => simp [renameBlockShape, h]
  | cons m ms => simp [renameBlockShape, h, renameMemberShape, renameConstantVal]

theorem renameBlockShape_k (c : Name → Name) (p : BlockShape) :
    (renameBlockShape c p).k = p.k := by simp [BlockShape.k, renameBlockShape]

theorem renameBlockShape_nP (c : Name → Name) (p : BlockShape) :
    (renameBlockShape c p).nP = p.nP := rfl

/-- What the finite readings consume of a block shape: its member names (renamed), level
parameters, parameter and member counts. -/
structure ShapeNames (c : Name → Name) (p p' : BlockShape) : Prop where
  names : p'.memberNames = p.memberNames.map c
  lps : p'.lps = p.lps
  nP : p'.nP = p.nP
  k : p'.k = p.k

theorem shapeNames_rename (c : Name → Name) (p : BlockShape) :
    ShapeNames c p (renameBlockShape c p) :=
  ⟨renameBlockShape_memberNames c p, renameBlockShape_lps c p, rfl, renameBlockShape_k c p⟩

/-- The renamed class reading. -/
def renameClassRead (c : Name → Name) (rd : ClassRead) : ClassRead :=
  ⟨rd.slots.map (renameClassSlot c id), rd.recCls⟩

/-! ## Erasure, defaults, name tests -/

theorem er_rename (c : Name → Name) (e : ConLeche.Expr) : (renameExpr c id e).eraseFVarTys =
    renameExpr c id e.eraseFVarTys := by
  induction e <;> simp_all [renameExpr, Expr.eraseFVarTys, Expr.replaceFVars, renameLevel_id]

theorem rename_default (c : Name → Name) : renameExpr c id (default : ConLeche.Expr) = default := rfl

theorem beq_rename (c : Name → Name) (inj : Function.Injective c) (a b : ConLeche.Expr) :
    (renameExpr c id a == renameExpr c id b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact (renameExpr_injective c inj).eq_iff

/-! ## Telescope relations -/

section Syntax
variable (c : Name → Name) (inj : Function.Injective c)
include inj

theorem fieldRelB_rename (n : Nat) :
    ∀ (k : Nat) (a b : ConLeche.Expr),
      fieldRelB n k (renameExpr c id a) (renameExpr c id b) = fieldRelB n k a b
  | 0, a, b => by
    simp only [fieldRelB, renameExpr_getAppFn, renameExpr_getAppArgs, List.length_map,
      ← List.map_drop]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [(renameExpr_injective c inj).eq_iff]
    rw [(List.map_inj_right (fun x y hxy => renameExpr_injective c inj hxy))]
  | k + 1, a, b => by
    cases a <;> cases b <;> simp only [renameExpr, fieldRelB]
    rename_i A B A' B'
    rw [beq_rename c inj, fieldRelB_rename n k B B']

theorem teleRelB_rename :
    ∀ (ss : List (Option (Nat × Nat))) (a b : ConLeche.Expr),
      teleRelB ss (renameExpr c id a) (renameExpr c id b) = teleRelB ss a b
  | [], a, b => rfl
  | s :: ss, a, b => by
    cases a <;> cases b <;> simp only [renameExpr, teleRelB]
    rename_i A B A' B'
    rw [teleRelB_rename ss B B']
    cases s with
    | none => rfl
    | some nk => obtain ⟨n, k⟩ := nk; simp only [fieldRelB_rename c inj]

end Syntax

/-! ## Specs, openings, leaves, minor slots, field kinds -/

section Readings
variable (c : Name → Name)

theorem cls_getD_rename (hanon : c .anonymous = .anonymous) (g : ClassGen) (t : Nat) :
    (renameClassGen c id g).cls.getD t default = renameTargetMajor c id (g.cls.getD t default) := by
  show (g.cls.map (renameTargetMajor c id)).getD t default = _
  exact getD_map_default _ (renameTargetMajor_default c id hanon) g.cls t

theorem specsOf_rename (hanon : c .anonymous = .anonymous) (g : ClassGen) (x : ClassCtor) :
    specsOf (renameClassGen c id g) (renameClassCtor c id x) = specsOf g x := by
  unfold specsOf
  apply List.map_congr_left
  intro i _
  simp only [rcc_kinds, rcc_nF, cls_getD_rename c hanon]
  cases x.kinds.getD i .ordinary <;> rfl

theorem cfvs_rename (d k : Nat) : (cfvs d k).map (renameExpr c id) = cfvs d k := by
  simp [cfvs, List.map_map, Function.comp_def, renameExpr, renameLevel_id]

theorem canonLeaf_rename (d nF : Nat) (T : ConLeche.Expr) (i tele : Nat) :
    canonLeaf d nF (renameExpr c id T) i tele =
      (canonLeaf d nF T i tele).map (fun q => (q.1.map (renameExpr c id), renameExpr c id q.2)) := by
  unfold canonLeaf
  have h := renameExpr_targetPiDomsWith c id (cfvs d nF) (ER T)
  rw [cfvs_rename] at h
  have hd : targetPiDomsWith (cfvs d nF) (ER (renameExpr c id T)) =
      (targetPiDomsWith (cfvs d nF) (ER T)).map (List.map (renameExpr c id)) := by
    have e : ER (renameExpr c id T) = renameExpr c id (ER T) := er_rename c T
    rw [e]; exact h.symm
  rw [hd]
  cases hw : targetPiDomsWith (cfvs d nF) (ER T) with
  | none => rfl
  | some ws =>
    simp only [Option.map_some, bind, Option.bind]
    rw [getD_map_default (renameExpr c id) (rename_default c) ws i, renameExpr_stripPis]

theorem openPis_rename (n : Nat) (T : ConLeche.Expr) (d : Nat) {fvs : List ConLeche.Expr}
    {r : ConLeche.Expr} (h : openPisAtFvars n T d = some (fvs, r)) :
    openPisAtFvars n (renameExpr c id T) d = some (fvs.map (renameExpr c id), renameExpr c id r) := by
  have := renameExpr_openPisAtFvars c id n T d
  rw [h] at this
  exact this.symm

/-- The hits of a class's constructor among the minor slots. -/
def minorHits (rd : ClassRead) (cls : Nat) (C : Name) : List (Nat × List (Nat × Nat)) :=
  (List.range rd.slots.length).filterMap fun s =>
    match (rd.slots[s]? : Option ClassSlot) with
    | some (.minor c' C' ihs) => if c' == cls && C' == C then some (s, ihs) else none
    | _ => none

theorem classMinorSlot_ok_iff (rd : ClassRead) (cls : Nat) (C : Name) (y : Nat × List (Nat × Nat)) :
    classMinorSlot (m := CheckM) rd cls C = .ok y ↔ minorHits rd cls C = [y] := by
  show (match minorHits rd cls C with
    | [x] => (pure x : CheckM _)
    | _ => throw (CheckError.invalid s!"generated recursor: the recursors' prefix does not have exactly one \
      minor premise for {C} (official: invalid recursor)")) = .ok y ↔ _
  cases h : minorHits rd cls C with
  | nil => simp [throw, throwThe, MonadExceptOf.throw]
  | cons a l =>
    cases l with
    | nil => simp [pure, Except.pure]
    | cons b l => simp [throw, throwThe, MonadExceptOf.throw]

theorem filterMap_congr' {α β : Type} (f g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem minorHits_rename (inj : Function.Injective c) (rd : ClassRead) (cls : Nat) (C : Name) :
    minorHits (renameClassRead c rd) cls (c C) = minorHits rd cls C := by
  unfold minorHits
  simp only [renameClassRead, List.length_map]
  apply filterMap_congr'
  intro s _
  simp only [List.getElem?_map]
  cases hs : rd.slots[s]? with
  | none => rfl
  | some sl =>
    cases sl <;> simp [renameClassSlot, inj.eq_iff]

theorem classMinorSlot_rename (inj : Function.Injective c) (rd : ClassRead) (cls : Nat) (C : Name)
    (y : Nat × List (Nat × Nat)) :
    classMinorSlot (m := CheckM) (renameClassRead c rd) cls (c C) = .ok y ↔
      classMinorSlot (m := CheckM) rd cls C = .ok y := by
  rw [classMinorSlot_ok_iff, classMinorSlot_ok_iff, minorHits_rename c inj]

theorem classFieldsOf_rename (inj : Function.Injective c) {p p' : BlockShape}
    (hp : ShapeNames c p p') (ctor : Name) (ihs : List (Nat × Nat)) :
    ∀ (fvs : List ConLeche.Expr) (i : Nat) (ks : List ClassField),
      classFieldsOf (m := CheckM) p ctor ihs i fvs = .ok ks →
      classFieldsOf (m := CheckM) p' (c ctor) ihs i (fvs.map (renameExpr c id)) = .ok ks
  | [], i, ks, h => by
    simp only [classFieldsOf, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | f :: fs, i, ks, h => by
    have hocc : (renameExpr c id f.fvarTypeD).nestOcc p'.memberNames 0 0 =
        f.fvarTypeD.nestOcc p.memberNames 0 0 := by
      rw [hp.names]; exact nestOcc_rename c inj _ 0 0 _
    simp only [List.map_cons, classFieldsOf, bind, Except.bind, pure, Except.pure]
    rw [← renameExpr_fvarTypeD, hocc, piBinders_length_rename]
    simp only [classFieldsOf, bind, Except.bind, pure, Except.pure] at h
    generalize f.fvarTypeD.nestOcc p.memberNames 0 0 = b at h ⊢
    generalize ihs.filter (·.1 == i) = l at h ⊢
    have ih := classFieldsOf_rename inj hp ctor ihs fs (i + 1)
    cases b with
    | false =>
      cases l with
      | nil =>
        cases hr : classFieldsOf (m := CheckM) p ctor ihs (i + 1) fs with
        | error e => rw [hr] at h; exact nomatch h
        | ok v =>
          rw [hr] at h
          simp only [Except.ok.injEq] at h
          subst h
          rw [ih v hr]
      | cons a l => simp [throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      cases l with
      | nil => simp [throw, throwThe, MonadExceptOf.throw] at h
      | cons a l =>
        cases l with
        | nil =>
          cases hr : classFieldsOf (m := CheckM) p ctor ihs (i + 1) fs with
          | error e => rw [hr] at h; exact nomatch h
          | ok v =>
            rw [hr] at h
            simp only [Except.ok.injEq] at h
            subst h
            rw [ih v hr]
        | cons b l => simp [throw, throwThe, MonadExceptOf.throw] at h

end Readings

/-! ## Aliases and literal class matches -/

/-- The lookups the literal parameter pairs consume: monomorphic definitions and
stored families have counterparts with the renamed type and value. Polymorphic
definition values are transported after specialization in the separate source bridge. -/
def AliasLookups (c : Name → Name) (env env' : Env) : Prop :=
  (∀ N cv e h, env.find? N = some (.defnInfo cv e h) → cv.levelParams = [] →
    ∃ cv' h', env'.find? (c N) = some (.defnInfo cv' (renameExpr c id e) h') ∧
      cv'.levelParams = cv.levelParams ∧ cv'.type = renameExpr c id cv.type) ∧
  (∀ C cv caps, env.find? C = some (.indInfo cv caps) →
    ∃ cv' caps', env'.find? (c C) = some (.indInfo cv' caps') ∧
      cv'.levelParams = cv.levelParams ∧ cv'.type = renameExpr c id cv.type)

/-- The renaming keeps `Nat.zero`'s name for no stored family. -/
def NatAvoid (c : Name → Name) (env : Env) : Prop :=
  ∀ C cv caps, env.find? C = some (ConstantInfo.indInfo cv caps) → C ≠ natZeroName → c C ≠ natZeroName

theorem NatAvoid.of_fixed {c : Name → Name} (inj : Function.Injective c)
    (hnat : c natZeroName = natZeroName) (env : Env) : NatAvoid c env :=
  fun _ _ _ _ hne h => hne (inj (h.trans hnat.symm))

theorem aliasPair_rename (c : Name → Name) (inj : Function.Injective c)
    {env env' : Env} (hnat : NatAvoid c env)
    (hA : AliasLookups c env env')
    {N C : Name} (h : AliasPair env N C) : AliasPair env' (c N) (c C) := by
  obtain ⟨cvN, hint, s, hN, hlN, htN⟩ := h.alias
  obtain ⟨cvC, caps, t, hC, hlC, htC⟩ := h.family
  obtain ⟨cvN', hint', hN', hlN', htN'⟩ := hA.1 N cvN _ hint hN hlN
  obtain ⟨cvC', caps', hC', hlC', htC'⟩ := hA.2 C cvC caps hC
  have hst := h.sameSort cvN cvC hint caps s t hN htN hC htC
  refine ⟨fun e => h.ne (inj e), fun e => hnat C cvC caps hC h.notZero e, ?_, ?_, ?_⟩
  · exact ⟨cvN', hint', s, by simpa [renameExpr] using hN', by rw [hlN', hlN],
      by rw [htN', htN]; simp [renameExpr, renameLevel_id]⟩
  · exact ⟨cvC', caps', t, hC', by rw [hlC', hlC], by rw [htC', htC]; simp [renameExpr, renameLevel_id]⟩
  · intro cvN2 cvC2 hint2 caps2 s2 t2 hN2 htN2 hC2 htC2
    have e1 := Option.some.inj (hN2.symm.trans (by simpa [renameExpr] using hN'))
    simp only [ConstantInfo.defnInfo.injEq] at e1
    obtain ⟨rfl, -, -⟩ := e1
    have e2 := Option.some.inj (hC2.symm.trans hC')
    simp only [ConstantInfo.indInfo.injEq] at e2
    obtain ⟨rfl, -⟩ := e2
    rw [htN', htN] at htN2
    rw [htC', htC] at htC2
    simp only [renameExpr, renameLevel_id, ConLeche.Expr.sort.injEq] at htN2 htC2
    rw [← htN2, ← htC2]; exact hst

section Matching
variable (c : Name → Name)

theorem getD_map_rename (holes : List ConLeche.Expr) (t : Nat) (e : ConLeche.Expr) :
    (holes.map (renameExpr c id)).getD t (renameExpr c id e) = renameExpr c id (holes.getD t e) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases holes[t]? <;> simp

theorem targetAbs_rename (inj : Function.Injective c) (names : List Name)
    (lvls : List ConLeche.Level) (holes : List ConLeche.Expr) :
    ∀ e : ConLeche.Expr, renameExpr c id (targetAbs names lvls holes e) =
      targetAbs (names.map c) lvls (holes.map (renameExpr c id)) (renameExpr c id e) := by
  intro e
  induction e with
  | bvar i => rfl
  | fvar i ty => rfl
  | sort u => rfl
  | lit l => rfl
  | const n us =>
    simp only [targetAbs, renameExpr, renameLevels_id]
    by_cases h : (us == lvls) = true
    · simp only [h, ite_true]
      rw [findIdx_map_injective c inj names n]
      cases hf : names.findIdx? (· == n) with
      | none => simp [renameExpr, renameLevels_id]
      | some t =>
        have := getD_map_rename c holes t (.const n us)
        simpa [renameExpr, renameLevels_id] using this.symm
    · simp [h, renameExpr, renameLevels_id]
  | app a b iha ihb => simp only [targetAbs, renameExpr, iha, ihb]
  | lam a b iha ihb => simp only [targetAbs, renameExpr, iha, ihb]
  | forallE a b iha ihb => simp only [targetAbs, renameExpr, iha, ihb]
  | letE a v b iha ihv ihb => simp only [targetAbs, renameExpr, iha, ihv, ihb]
  | proj s i e ih => simp only [targetAbs, renameExpr, ih]

theorem targetHoles_rename (formerTys : List ConLeche.Expr) (base : Nat) :
    (targetHoles formerTys base).map (renameExpr c id) =
      targetHoles (formerTys.map (renameExpr c id)) base := by
  simp only [targetHoles, List.length_map, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, renameExpr]
  rw [getD_map_default (renameExpr c id) (rename_default c) formerTys t]

theorem canonParams_rename (pfvs : List ConLeche.Expr) (e : ConLeche.Expr) :
    renameExpr c id (targetCanonParams pfvs e) =
      targetCanonParams (pfvs.map (renameExpr c id)) (renameExpr c id e) := by
  unfold targetCanonParams
  rw [replaceFVars_rename]
  congr 1
  funext i
  simp [List.getElem?_map]

theorem paramPairLit_rename (inj : Function.Injective c)
    {env env' : Env} (hnat : NatAvoid c env) (hA : AliasLookups c env env') {absM absM' : ConLeche.Expr → ConLeche.Expr}
    (habs : ∀ e, renameExpr c id (absM e) = absM' (renameExpr c id e))
    {pfvs : List ConLeche.Expr} {a b : ConLeche.Expr} (h : ParamPairLit env absM pfvs a b) :
    ParamPairLit env' absM' (pfvs.map (renameExpr c id)) (renameExpr c id a) (renameExpr c id b) := by
  obtain ⟨ha, hb, hfa, hfb, hm⟩ := h
  refine ⟨by rw [bvarB_rename]; exact ha, by rw [bvarB_rename]; exact hb,
    by rw [fvarB_rename, List.length_map]; exact hfa, by rw [fvarB_rename, List.length_map]; exact hfb, ?_⟩
  have ea : absM' (targetCanonParams (pfvs.map (renameExpr c id)) (renameExpr c id a)) =
      renameExpr c id (absM (targetCanonParams pfvs a)) := by
    rw [habs, canonParams_rename]
  have eb : absM' (targetCanonParams (pfvs.map (renameExpr c id)) (renameExpr c id b)) =
      renameExpr c id (absM (targetCanonParams pfvs b)) := by
    rw [habs, canonParams_rename]
  rw [ea, eb]
  rcases hm with heq | ⟨N, C, hp, ho⟩
  · exact Or.inl (by rw [heq])
  · refine Or.inr ⟨c N, c C, aliasPair_rename c inj hnat hA hp, ?_⟩
    rcases ho with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by rw [e1]; simp [renameExpr], by rw [e2]; simp [renameExpr]⟩
    · exact Or.inr ⟨by rw [e1]; simp [renameExpr], by rw [e2]; simp [renameExpr]⟩

theorem pairsLit_rename (inj : Function.Injective c)
    {env env' : Env} (hnat : NatAvoid c env) (hA : AliasLookups c env env') {absM absM' : ConLeche.Expr → ConLeche.Expr}
    (habs : ∀ e, renameExpr c id (absM e) = absM' (renameExpr c id e))
    {pfvs : List ConLeche.Expr} {as bs : List ConLeche.Expr} (h : PairsLit env absM pfvs as bs) :
    PairsLit env' absM' (pfvs.map (renameExpr c id)) (as.map (renameExpr c id)) (bs.map (renameExpr c id)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (paramPairLit_rename c inj hnat hA habs h) ih

theorem keyMatchLiteral_rename (inj : Function.Injective c)
    {env env' : Env} (hnat : NatAvoid c env) (hA : AliasLookups c env env') {p p' : BlockShape} (hp : ShapeNames c p p')
    {formerTys : List ConLeche.Expr} {M : TargetMajor} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr} (h : KeyMatchLiteral env p formerTys M us ds) :
    KeyMatchLiteral env' p' (formerTys.map (renameExpr c id)) (renameTargetMajor c id M) us
      (ds.map (renameExpr c id)) := by
  obtain ⟨hl, hpairs⟩ := h
  refine ⟨by simpa [renameTargetMajor, renameLevels_id] using hl, ?_⟩
  have habs : ∀ e, renameExpr c id (targetAbs p.memberNames (p.lps.map .param)
      (targetHoles formerTys M.pfvs.length) e) =
      targetAbs p'.memberNames (p'.lps.map .param)
        (targetHoles (formerTys.map (renameExpr c id)) (M.pfvs.map (renameExpr c id)).length)
        (renameExpr c id e) := by
    intro e
    rw [targetAbs_rename c inj, hp.names, hp.lps, List.length_map, targetHoles_rename]
  exact pairsLit_rename c inj hnat hA habs hpairs

end Matching

/-! ## Rows -/

theorem renameNf_ctor (c : Name → Name) (e : NestCtorNf) : (renameNf c e).ctor = c e.ctor := rfl
theorem renameNf_ty (c : Name → Name) (e : NestCtorNf) : (renameNf c e).ty = renameExpr c id e.ty := rfl

section Rows
variable (c : Name → Name) (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
include inj hanon

theorem rowP_rename {p p' : BlockShape} (hp : ShapeNames c p p') {g : ClassGen} {rd : ClassRead}
    {cls : Nat} {x : ClassCtor} {e : NestCtorNf} (h : RowP p g rd cls x e) :
    RowP p' (renameClassGen c id g) (renameClassRead c rd) cls (renameClassCtor c id x)
      (renameNf c e) where
  ctor := by rw [renameNf_ctor, rcc_cvname, h.ctor]
  tele := by
    rw [rcc_tyD, renameNf_ty, specsOf_rename c hanon]
    have e1 : ER (renameExpr c id x.tyD) = renameExpr c id (ER x.tyD) := er_rename c _
    have e2 : ER (renameExpr c id e.ty) = renameExpr c id (ER e.ty) := er_rename c _
    rw [e1, e2, teleRelB_rename c inj]
    exact h.tele
  kinds := by
    intro s ihs hs
    rw [rcc_cvname, classMinorSlot_rename c inj] at hs
    obtain ⟨fvs, r, hopen, hkinds⟩ := h.kinds s ihs hs
    refine ⟨fvs.map (renameExpr c id), renameExpr c id r, ?_, ?_⟩
    · rw [rcc_nF, renameNf_ty, hp.nP, hp.k]
      exact openPis_rename c _ _ _ hopen
    · rw [rcc_cvname, rcc_kinds]
      exact classFieldsOf_rename c inj hp _ ihs fvs 0 _ hkinds
  leaf := by
    intro i t tele hk
    rw [rcc_kinds] at hk
    obtain ⟨bs, l, us, hcl, hhead, hocc⟩ := h.leaf i t tele hk
    refine ⟨bs.map (renameExpr c id), renameExpr c id l, us, ?_, ?_, ?_⟩
    · rw [rcc_nF, renameNf_ty, hp.nP, hp.k, canonLeaf_rename, hcl]; rfl
    · rw [renameExpr_getAppFn, hhead, cls_getD_rename c hanon]
      simp [renameExpr, renameTargetMajor, renameLevels_id]
    · rw [cls_getD_rename c hanon]
      have := nestOcc_rename c inj p.memberNames 0 0
        (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
          (l.getAppArgs.take (g.cls.getD t default).nPc))
      rw [renameExpr_mkAppN] at this
      simp only [renameExpr, renameLevels_id, ← List.map_take] at this
      rw [← hp.names] at this
      simp only [renameTargetMajor]
      rw [renameExpr_getAppArgs, ← List.map_take, this]
      exact hocc

theorem rowMatchLiteral_rename
    {env env' : Env} (hnat : NatAvoid c env)
    (hA : AliasLookups c env env') {p p' : BlockShape} (hp : ShapeNames c p p')
    {formerTys : List ConLeche.Expr} {g : ClassGen} {x : ClassCtor} {e : NestCtorNf}
    (h : RowMatchLiteral env p formerTys g x e) :
    RowMatchLiteral env' p' (formerTys.map (renameExpr c id)) (renameClassGen c id g)
      (renameClassCtor c id x) (renameNf c e) := by
  intro i t tele hk
  rw [rcc_kinds] at hk
  obtain ⟨bs, l, us, hcl, hhead, hkm⟩ := h i t tele hk
  refine ⟨bs.map (renameExpr c id), renameExpr c id l, us, ?_, ?_, ?_⟩
  · rw [rcc_nF, renameNf_ty, hp.nP, hp.k, canonLeaf_rename, hcl]; rfl
  · rw [renameExpr_getAppFn, hhead, cls_getD_rename c hanon]
    simp [renameExpr, renameTargetMajor, renameLevels_id]
  · rw [cls_getD_rename c hanon]
    have := keyMatchLiteral_rename c inj hnat hA hp hkm
    simp only [renameTargetMajor] at this ⊢
    rw [renameExpr_getAppArgs, ← List.map_take]
    exact this

/-- **A recorded row is acceptable**: at every class and constructor of the public generator it
names, it is a public row with literal leaf matches (the input of `genRecCheck_ok`). -/
def RowOK (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (g : ClassGen)
    (rd : ClassRead) (e : NestCtorNf) : Prop :=
  ∀ (cls : Nat) (x : ClassCtor), x ∈ g.ctors.getD cls [] → e.ctor = x.cv.name →
    RowP p g rd cls x e ∧ RowMatchLiteral env p formerTys g x e

omit inj hanon in
theorem ctors_getD_rename (g : ClassGen) (cls : Nat) :
    (renameClassGen c id g).ctors.getD cls [] =
      (g.ctors.getD cls []).map (renameClassCtor c id) := by
  show (g.ctors.map (·.map (renameClassCtor c id))).getD cls [] = _
  exact getD_map_default (fun l => l.map (renameClassCtor c id)) rfl g.ctors cls

theorem rowOK_rename
    {env env' : Env} (hnat : NatAvoid c env)
    (hA : AliasLookups c env env') {p p' : BlockShape} (hp : ShapeNames c p p')
    {formerTys : List ConLeche.Expr} {g : ClassGen} {rd : ClassRead} {e : NestCtorNf}
    (h : RowOK env p formerTys g rd e) :
    RowOK env' p' (formerTys.map (renameExpr c id)) (renameClassGen c id g)
      (renameClassRead c rd) (renameNf c e) := by
  intro cls x' hx' hctor
  rw [ctors_getD_rename] at hx'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
  rw [renameNf_ctor, rcc_cvname] at hctor
  obtain ⟨hrow, hmatch⟩ := h cls x hx (inj hctor)
  exact ⟨rowP_rename c inj hanon hp hrow, rowMatchLiteral_rename c inj hanon hnat hA hp hmatch⟩

end Rows

end VLean.FamilySoundness.NestedPublicRowsRename

