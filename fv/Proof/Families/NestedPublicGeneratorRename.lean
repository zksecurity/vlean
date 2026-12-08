import Proof.Families.NestedPublicRowsRename
import Proof.Families.NestedLiteralRules

/-!
# The computed public generator commutes with a constant renaming

`pubGen` reads the stored environment only through `FEnv.find?`: a family's former record and its
constructors (names, `nparams`, `all`, `ctors`, constructor and former types and universe
parameters). Given a globally injective constant map `c` (fixing the anonymous name), the
renamed block shape, the renamed class reading and a target lookup related to the source one by
`FamilyLookups` (with the constructors resolved at the source), `pubGen` at the target returns the
renamed generator. Source and target environments are not otherwise related, and nothing about
their `env` fields or the checker is assumed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicGeneratorRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedPublicGenerator
  VLean.FamilySoundness.NestedDatumIndependence

/-! ## Lists -/

theorem mapM_transport {α β α' β' : Type} (f : α → Option β) (f' : α' → Option β') (φ : α → α')
    (ψ : β → β') :
    ∀ (L : List α), (∀ a ∈ L, ∀ b, f a = some b → f' (φ a) = some (ψ b)) →
      ∀ bs, L.mapM f = some bs → (L.map φ).mapM f' = some (bs.map ψ)
  | [], _, bs, h => by simp at h; subst h; rfl
  | a :: L, hf, bs, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind] at h
    cases hfa : f a <;> rw [hfa] at h <;> simp at h
    rename_i b
    cases hL : L.mapM f <;> rw [hL] at h <;> simp at h
    rename_i bs'
    subst h
    have ih := mapM_transport f f' φ ψ L (fun x hx => hf x (List.mem_cons_of_mem _ hx)) bs' hL
    simp only [List.map_cons, List.mapM_cons, hf a List.mem_cons_self b hfa, ih, bind, Option.bind,
      pure]

/-! ## Class keys -/

section Keys
variable (c : Name → Name)

theorem classes_rename_aux : ∀ (l : List ClassSlot),
    ((l.map (renameClassSlot c id)).filterMap fun | .motive k => some k | _ => none) =
      (l.filterMap fun | .motive k => some k | _ => none).map (renameClassKey c id)
  | [] => rfl
  | s :: ss => by
    cases s <;> simp [renameClassSlot, classes_rename_aux ss]

theorem classes_rename (rd : ClassRead) :
    (renameClassRead c rd).classes = rd.classes.map (renameClassKey c id) :=
  classes_rename_aux c rd.slots

theorem classKeyOf_rename (nP : Nat) (params : List ConLeche.Expr) (k k' : ClassKey)
    (h : (classKeyOf (m := Except CheckError) nP params k).toOption = some k') :
    (classKeyOf (m := Except CheckError) nP (params.map (renameExpr c id))
      (renameClassKey c id k)).toOption = some (renameClassKey c id k') := by
  unfold classKeyOf at h ⊢
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  have hk : classKeyCanon (params.map (renameExpr c id)) (renameClassKey c id k) =
      renameClassKey c id (classKeyCanon params k) := by
    simp [classKeyCanon, renameClassKey, List.map_map, Function.comp_def, canonParams_rename]
  rw [hk]
  by_cases hc : ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && decide (x.fvarB ≤ nP)) = true
  · have hc' : ((renameClassKey c id (classKeyCanon params k)).ds.all
        fun x => x.bvarB == 0 && decide (x.fvarB ≤ nP)) = true := by
      simpa [renameClassKey, List.all_map, Function.comp_def, bvarB_rename, fvarB_rename] using hc
    simp only [hc, ite_true] at h
    simp only [hc', ite_true]
    simp only [Except.toOption, Option.some.injEq] at h ⊢
    rw [← h]
  · simp only [hc, ite_false] at h
    simp [throw, throwThe, MonadExceptOf.throw, Except.toOption] at h

end Keys

/-! ## Outside classes -/

section Outside
variable (c : Name → Name) (inj : Function.Injective c) {fe fe' : FEnv}
  (hF : FamilyLookups c fe.find? fe'.find?) (hR : ConstructorsResolve fe.find?)
include inj hF hR

theorem targetCtorsOf_rename {I : Name} {nPc : Nat} {L : List (ConstantVal × Nat)}
    (h : targetCtorsOf fe I = some (nPc, L)) :
    targetCtorsOf fe' (c I) = some (nPc, L.map (renameCtor c)) := by
  have := nestContainer_rename' c inj (find' := fe'.find?)
    (ctx := ⟨[], [], 0, [], [], .zero, fe.find?, []⟩) hF hR h
  exact this

omit inj hR in
theorem pubOutsideFormer_rename {I : Name} {us : List ConLeche.Level} {cv : ConstantVal}
    {ty : ConLeche.Expr} (h : pubOutsideFormer fe I us = some (cv, ty)) :
    pubOutsideFormer fe' (c I) us =
      some (renameConstantVal c id cv, renameExpr c id ty) := by
  unfold pubOutsideFormer at h ⊢
  cases hf : fe.find? I with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    rw [hf] at h
    cases ci <;> try (simp at h; done)
    rename_i cv0 caps
    simp only at h
    split at h
    · exact nomatch h
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨caps', target, -, -, -⟩ := hF.former I cv0 caps hf
      rw [target]
      simp only [formerDefHeaded_rename, hd, ite_false]
      simp [renameConstantVal, renameExpr_instantiateLevelParams]

end Outside

section Outside2
variable (c : Name → Name) {fe fe' : FEnv} (hF : FamilyLookups c fe.find? fe'.find?)
include hF

theorem pubOutsideIdx_rename {I : Name} {us : List ConLeche.Level} {ds : List ConLeche.Expr} {n : Nat}
    (h : pubOutsideIdx fe I us ds = some n) :
    pubOutsideIdx fe' (c I) us (ds.map (renameExpr c id)) = some n := by
  unfold pubOutsideIdx at h ⊢
  simp only [bind, Option.bind] at h ⊢
  cases hf : pubOutsideFormer fe I us with
  | none => rw [hf] at h; exact nomatch h
  | some q =>
    obtain ⟨cv, ty⟩ := q
    rw [hf] at h
    rw [pubOutsideFormer_rename c hF hf]
    simp only at h ⊢
    cases hi : instPisWith ds ty with
    | none => rw [hi] at h; exact nomatch h
    | some inst =>
      rw [hi] at h
      have := renameExpr_instPisWith c id ds ty
      rw [hi] at this
      simp only [Option.map_some] at this
      rw [← this]
      simp only at h ⊢
      rcases hb : inst.piBinders with ⟨ibs, res⟩
      rw [hb] at h
      have h1 := piBinders_length_rename c inst
      have h2 := piBinders_snd_rename c inst
      rw [hb] at h1 h2
      cases res <;> try (simp at h; done)
      rename_i s
      simp only [renameExpr, renameLevel_id] at h2
      rcases hb2 : (renameExpr c id inst).piBinders with ⟨ibs', res'⟩
      rw [hb2] at h1 h2
      simp only at h1 h2
      subst h2
      simp only [pure, Option.some.injEq] at h ⊢
      rw [h1]; exact h

end Outside2

/-! ## Classes -/

section Majors
variable (c : Name → Name) (inj : Function.Injective c) {fe fe' : FEnv}
  (hF : FamilyLookups c fe.find? fe'.find?) (hR : ConstructorsResolve fe.find?)
  (hQ : QuotAvoid c fe.find?)

theorem beq_list_rename (hinj : Function.Injective c) (as bs : List ConLeche.Expr) :
    (as.map (renameExpr c id) == bs.map (renameExpr c id)) = (as == bs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact List.map_inj_right (fun x y hxy => renameExpr_injective c hinj hxy)

include inj hF hR hQ

theorem pubMajor_rename (p : BlockShape) (pfvs : List ConLeche.Expr) (key : ClassKey)
    (M : TargetMajor) (h : pubMajor fe p pfvs key = some M) :
    pubMajor fe' (renameBlockShape c p) (pfvs.map (renameExpr c id)) (renameClassKey c id key) =
      some (renameTargetMajor c id M) := by
  unfold pubMajor at h ⊢
  have hnames : (renameBlockShape c p).memberNames.findIdx? (· == (renameClassKey c id key).ind) =
      p.memberNames.findIdx? (· == key.ind) := by
    rw [renameBlockShape_memberNames]
    exact findIdx_map_injective c inj p.memberNames key.ind
  rw [hnames]
  cases hfi : p.memberNames.findIdx? (· == key.ind) with
  | some t =>
    rw [hfi] at h
    simp only at h ⊢
    cases hm : p.members[t]? with
    | none => rw [hm] at h; simp at h
    | some ms =>
      rw [hm] at h
      simp only [bind, Option.bind] at h
      have hm' : (renameBlockShape c p).members[t]? = some (renameMemberShape c ms) := by
        simp [renameBlockShape, hm]
      rw [hm']
      simp only [bind, Option.bind]
      by_cases hcond : (key.lvls == List.map ConLeche.Level.param p.lps &&
          List.take p.nP key.ds == List.take p.nP pfvs) = true
      · simp only [hcond, ite_true, pure, Option.some.injEq] at h
        subst h
        have hcond' : ((renameClassKey c id key).lvls ==
            List.map ConLeche.Level.param (renameBlockShape c p).lps &&
            List.take (renameBlockShape c p).nP (renameClassKey c id key).ds ==
              List.take (renameBlockShape c p).nP (List.map (renameExpr c id) pfvs)) = true := by
          simp only [Bool.and_eq_true] at hcond ⊢
          refine ⟨?_, ?_⟩
          · simpa [renameClassKey, renameLevels_id, renameBlockShape_lps] using hcond.1
          · simp only [renameClassKey, renameBlockShape_nP, ← List.map_take]
            rw [beq_list_rename c inj]
            exact hcond.2
        simp only [hcond', ite_true, pure]
        simp [renameTargetMajor, renameMemberShape, renameClassKey, renameLevels_id, List.map_take,
          renameBlockShape_nP]
      · simp only [hcond, ite_false] at h
        exact nomatch h
  | none =>
    rw [hfi] at h
    simp only at h ⊢
    by_cases hq0 : (key.ind == quotName) = true
    · simp only [hq0, ite_true] at h; exact nomatch h
    · have hq0' : (key.ind == quotName) = false := by simpa using hq0
      simp only [hq0', Bool.false_eq_true, ite_false] at h
      cases hct : targetCtorsOf fe key.ind with
      | none => rw [hct] at h; simp at h
      | some q =>
        obtain ⟨nPc, ctors⟩ := q
        rw [hct] at h
        simp only [bind, Option.bind] at h
        have hct' := targetCtorsOf_rename c inj hF hR hct
        obtain ⟨cv, caps, hfound⟩ := nestContainer_found (ctx := ⟨[], [], 0, [], [], .zero, fe.find?, []⟩) hct
        have hq' : (c key.ind == quotName) = false := by
          have hne : key.ind ≠ quotName := fun e => hq0 (by simp [e])
          simpa using hQ key.ind cv caps hfound hne
        simp only [renameClassKey, hq', hct', Bool.false_eq_true, ite_false, bind, Option.bind,
          renameLevels_id]
        by_cases hcond : (((List.take nPc key.ds).length == nPc &&
              (List.take nPc key.ds).all fun x => x.bvarB == 0 && decide (x.fvarB ≤ p.nP)) &&
            (List.take nPc key.ds).any fun x => Expr.nestOcc p.memberNames 0 0 x) = true
        · simp only [hcond, ite_true] at h
          have hcond' : (((List.take nPc (List.map (renameExpr c id) key.ds)).length == nPc &&
                (List.take nPc (List.map (renameExpr c id) key.ds)).all fun x =>
                  x.bvarB == 0 && decide (x.fvarB ≤ (renameBlockShape c p).nP)) &&
              (List.take nPc (List.map (renameExpr c id) key.ds)).any fun x =>
                Expr.nestOcc (renameBlockShape c p).memberNames 0 0 x) = true := by
            simpa [← List.map_take, List.all_map, List.any_map, Function.comp_def, bvarB_rename,
              fvarB_rename, renameBlockShape_nP, renameBlockShape_memberNames,
              nestOcc_rename c inj] using hcond
          simp only [hcond', ite_true]
          cases hidx : pubOutsideIdx fe key.ind key.lvls (List.take nPc key.ds) with
          | none => rw [hidx] at h; simp at h
          | some nIdx =>
            rw [hidx] at h
            simp only [pure, Option.some.injEq] at h
            subst h
            have := pubOutsideIdx_rename c hF hidx
            rw [← List.map_take] at *
            simp only [this, pure]
            simp [renameTargetMajor, renameLevels_id, List.map_take]
            intro a b _
            rfl
        · simp only [hcond, ite_false] at h; exact nomatch h

end Majors

/-! ## Formers, constructors -/

section Ctors
variable (c : Name → Name)

theorem renameConstantVal_default (hanon : c .anonymous = .anonymous) : renameConstantVal c id (default : ConstantVal) = default := by
  have h1 : (default : ConstantVal).name = .anonymous := rfl
  have h2 : (default : ConstantVal).levelParams = [] := rfl
  have h3 : (default : ConstantVal).type = default := rfl
  simp only [renameConstantVal, h1, h2, h3, hanon, List.map_nil, rename_default]
  rfl

theorem formers_getD_rename (hanon : c .anonymous = .anonymous) (p : BlockShape) (t : Nat) :
    (renameBlockShape c p).formers.getD t default = renameConstantVal c id (p.formers.getD t default) := by
  have : (renameBlockShape c p).formers = p.formers.map (renameConstantVal c id) := by
    simp [BlockShape.formers, renameBlockShape, renameMemberShape, List.map_map, Function.comp_def]
  rw [this]
  exact getD_map_default _ (renameConstantVal_default c hanon) p.formers t

theorem pubFormerTy_rename (hanon : c .anonymous = .anonymous) {fe fe' : FEnv} (hF : FamilyLookups c fe.find? fe'.find?)
    (p : BlockShape) (M : TargetMajor) (T : ConLeche.Expr) (h : pubFormerTy fe p M = some T) :
    pubFormerTy fe' (renameBlockShape c p) (renameTargetMajor c id M) = some (renameExpr c id T) := by
  unfold pubFormerTy at h ⊢
  cases hm : M.member with
  | some t =>
    rw [hm] at h
    simp only [renameTargetMajor, hm, Option.some.injEq] at h ⊢
    rw [← h, formers_getD_rename c hanon]
    rfl
  | none =>
    rw [hm] at h
    simp only [renameTargetMajor, hm]
    cases hf : pubOutsideFormer fe M.ind M.lvls with
    | none => rw [hf] at h; simp at h
    | some q =>
      obtain ⟨cv, ty⟩ := q
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have := pubOutsideFormer_rename c hF hf
      simp only [renameLevels_id, this]
      rfl

theorem targetCtorAt_rename (M : TargetMajor) (cv : ConstantVal) :
    targetCtorAt (renameTargetMajor c id M) (renameConstantVal c id cv) =
      renameExpr c id (targetCtorAt M cv) := by
  unfold targetCtorAt
  cases hm : M.member <;> simp [renameTargetMajor, hm, renameConstantVal,
    renameExpr_instantiateLevelParams, renameLevels_id]

end Ctors

section PubCtor
variable (c : Name → Name) (inj : Function.Injective c)
include inj

theorem pubCtor_rename (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (cls : Nat)
    (ctor : ConstantVal × Nat) (x : ClassCtor) (h : pubCtor p rd M cls ctor = some x) :
    pubCtor (renameBlockShape c p) (renameClassRead c rd) (renameTargetMajor c id M) cls
      (renameCtor c ctor) = some (renameClassCtor c id x) := by
  unfold pubCtor at h ⊢
  simp only [bind, Option.bind] at h ⊢
  cases hi : instPisWith M.ds (targetCtorAt M ctor.1) with
  | none => rw [hi] at h; exact nomatch h
  | some tyD =>
    rw [hi] at h
    have hi' : instPisWith (renameTargetMajor c id M).ds
        (targetCtorAt (renameTargetMajor c id M) (renameCtor c ctor).1) = some (renameExpr c id tyD) := by
      have := renameExpr_instPisWith c id M.ds (targetCtorAt M ctor.1)
      rw [hi] at this
      simp only [Option.map_some] at this
      show instPisWith (renameTargetMajor c id M).ds
        (targetCtorAt (renameTargetMajor c id M) (renameConstantVal c id ctor.1)) = _
      rw [targetCtorAt_rename]
      exact this.symm
    simp only at h ⊢
    rw [hi']
    simp only
    cases hs : (classMinorSlot (m := Except CheckError) rd cls ctor.1.name).toOption with
    | none => rw [hs] at h; exact nomatch h
    | some q =>
      obtain ⟨s, ihs⟩ := q
      rw [hs] at h
      have hs' : (classMinorSlot (m := Except CheckError) (renameClassRead c rd) cls
          (renameCtor c ctor).1.name).toOption = some (s, ihs) := by
        have e : classMinorSlot (m := Except CheckError) rd cls ctor.1.name = .ok (s, ihs) := by
          cases hh : classMinorSlot (m := Except CheckError) rd cls ctor.1.name with
          | error e => rw [hh] at hs; simp [Except.toOption] at hs
          | ok v => rw [hh] at hs; simp [Except.toOption] at hs; rw [hs]
        have := (classMinorSlot_rename c inj rd cls ctor.1.name (s, ihs)).mpr e
        simp only [renameCtor, renameConstantVal] 
        rw [this]; rfl
      rw [hs']
      simp only
      cases ho : openPisAtFvars ctor.2 tyD (p.nP + p.k) with
      | none => rw [ho] at h; exact nomatch h
      | some q2 =>
        obtain ⟨fvs, r2⟩ := q2
        rw [ho] at h
        simp only at h
        have ho' : openPisAtFvars (renameCtor c ctor).2 (renameExpr c id tyD)
            ((renameBlockShape c p).nP + (renameBlockShape c p).k) =
            some (fvs.map (renameExpr c id), renameExpr c id r2) := by
          rw [renameBlockShape_nP, renameBlockShape_k]
          exact openPis_rename c _ _ _ ho
        rw [ho']
        simp only
        cases hk : (classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs).toOption with
        | none => rw [hk] at h; exact nomatch h
        | some kinds =>
          rw [hk] at h
          simp only [pure, Option.some.injEq] at h
          subst h
          have e : classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs = .ok kinds := by
            cases hh : classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs with
            | error e => rw [hh] at hk; simp [Except.toOption] at hk
            | ok v => rw [hh] at hk; simp [Except.toOption] at hk; rw [hk]
          have hk' := classFieldsOf_rename c inj (shapeNames_rename c p) ctor.1.name ihs fvs 0 kinds e
          simp only [renameCtor, renameConstantVal] at hk' ⊢
          rw [hk']
          rfl

end PubCtor

/-! ## The generator -/

section Gen
variable (c : Name → Name) (inj : Function.Injective c)
  {fe fe' : FEnv} (hF : FamilyLookups c fe.find? fe'.find?) (hR : ConstructorsResolve fe.find?)
  (hQ : QuotAvoid c fe.find?)
include inj hF hR hQ

theorem pubMajors_rename (p : BlockShape) (params : List ConLeche.Expr) (rd : ClassRead)
    (Ms : List TargetMajor) (h : pubMajors fe p params rd = some Ms) :
    pubMajors fe' (renameBlockShape c p) (params.map (renameExpr c id)) (renameClassRead c rd) =
      some (Ms.map (renameTargetMajor c id)) := by
  unfold pubMajors at h ⊢
  rw [classes_rename]
  refine mapM_transport _ _ (renameClassKey c id) (renameTargetMajor c id) rd.classes ?_ Ms h
  intro k _ M hk
  simp only [bind, Option.bind] at hk ⊢
  cases hko : (classKeyOf (m := Except CheckError) p.nP params k).toOption with
  | none => rw [hko] at hk; exact nomatch hk
  | some key =>
    rw [hko] at hk
    have := classKeyOf_rename c p.nP params k key hko
    rw [renameBlockShape_nP, this]
    exact pubMajor_rename c inj hF hR hQ p _ key M hk

omit hF hR hQ in
theorem pubCtors_rename (hanon : c .anonymous = .anonymous) (p : BlockShape) (rd : ClassRead) (Ms : List TargetMajor)
    (cs : List (List ClassCtor)) (h : pubCtors p rd Ms = some cs) :
    pubCtors (renameBlockShape c p) (renameClassRead c rd) (Ms.map (renameTargetMajor c id)) =
      some (cs.map (List.map (renameClassCtor c id))) := by
  unfold pubCtors at h ⊢
  rw [List.length_map]
  have := mapM_transport (α := Nat) (α' := Nat)
    (fun cls => (Ms.getD cls default).ctors.mapM (pubCtor p rd (Ms.getD cls default) cls))
    (fun cls => ((Ms.map (renameTargetMajor c id)).getD cls default).ctors.mapM
      (pubCtor (renameBlockShape c p) (renameClassRead c rd)
        ((Ms.map (renameTargetMajor c id)).getD cls default) cls))
    id (List.map (renameClassCtor c id)) (List.range Ms.length) ?_ cs h
  · simpa using this
  · intro cls _ xs hxs
    have hM : (Ms.map (renameTargetMajor c id)).getD cls default =
        renameTargetMajor c id (Ms.getD cls default) :=
      getD_map_default _ (renameTargetMajor_default c id hanon) Ms cls
    simp only [id, hM]
    have := mapM_transport (pubCtor p rd (Ms.getD cls default) cls)
      (pubCtor (renameBlockShape c p) (renameClassRead c rd)
        (renameTargetMajor c id (Ms.getD cls default)) cls)
      (renameCtor c) (renameClassCtor c id) (Ms.getD cls default).ctors
      (fun ctor _ x hx => pubCtor_rename c inj p rd _ cls ctor x hx) xs hxs
    rw [show (renameTargetMajor c id (Ms.getD cls default)).ctors =
      (Ms.getD cls default).ctors.map (renameCtor c) from rfl]
    exact this

theorem pubGen_rename (hanon : c .anonymous = .anonymous) (p : BlockShape) (params : List ConLeche.Expr) (rd : ClassRead)
    (g : ClassGen) (h : pubGen fe p params rd = some g) :
    pubGen fe' (renameBlockShape c p) (params.map (renameExpr c id)) (renameClassRead c rd) =
      some (renameClassGen c id g) := by
  unfold pubGen at h ⊢
  simp only [bind, Option.bind] at h ⊢
  cases hM : pubMajors fe p params rd with
  | none => rw [hM] at h; exact nomatch h
  | some Ms =>
    rw [hM] at h
    rw [pubMajors_rename c inj hF hR hQ p params rd Ms hM]
    simp only at h ⊢
    cases hC : pubCtors p rd Ms with
    | none => rw [hC] at h; exact nomatch h
    | some cs =>
      rw [hC] at h
      rw [pubCtors_rename c inj hanon p rd Ms cs hC]
      simp only at h ⊢
      cases hT : Ms.mapM (pubFormerTy fe p) with
      | none => rw [hT] at h; exact nomatch h
      | some fts =>
        rw [hT] at h
        have hT' := mapM_transport (pubFormerTy fe p) (pubFormerTy fe' (renameBlockShape c p))
          (renameTargetMajor c id) (renameExpr c id) Ms
          (fun M _ T hT0 => pubFormerTy_rename c hanon hF p M T hT0) fts hT
        rw [hT']
        simp only at h ⊢
        let G0 : ClassGen := ⟨p.nP, params, Ms, fts, rd.slots, cs, structElimLevel p.elim p.large, []⟩
        have hG : (⟨(renameBlockShape c p).nP, params.map (renameExpr c id), Ms.map (renameTargetMajor c id),
            fts.map (renameExpr c id), (renameClassRead c rd).slots,
            cs.map (List.map (renameClassCtor c id)),
            structElimLevel (renameBlockShape c p).elim (renameBlockShape c p).large, []⟩ : ClassGen) =
            renameClassGen c id G0 := by
          simp [renameClassGen, renameClassRead, G0, renameBlockShape, renameLevel_id]
        have hgood : GoodRename c G0 := fun _ _ _ _ _ _ _ _ _ e => inj e
        have hpre := prefixBinders_rename c id hanon G0 hgood
        rw [hG, ← hpre]
        cases hP : G0.prefixBinders with
        | none => rw [hP] at h; exact nomatch h
        | some pre =>
          rw [hP] at h
          simp only [pure, Option.some.injEq] at h
          subst h
          simp [renameClassGen, G0, renameClassRead, renameBlockShape, renameLevel_id]

end Gen

theorem pubParams_rename (c : Name → Name) (p : BlockShape) (ps : List ConLeche.Expr)
    (h : pubParams p = some ps) :
    pubParams (renameBlockShape c p) = some (ps.map (renameExpr c id)) := by
  unfold pubParams at h ⊢
  simp only [bind, Option.bind] at h ⊢
  have hf : (renameBlockShape c p).formers = p.formers.map (renameConstantVal c id) := by
    simp [BlockShape.formers, renameBlockShape, renameMemberShape, List.map_map, Function.comp_def]
  cases hh : p.formers.head? with
  | none => rw [hh] at h; exact nomatch h
  | some cv =>
    simp only [hh] at h
    cases ho : openPisAtFvars p.nP cv.type 0 with
    | none => simp only [ho] at h; exact nomatch h
    | some q =>
      obtain ⟨fvs, r⟩ := q
      simp only [ho, pure, Option.some.injEq] at h
      subst h
      rw [hf, List.head?_map, hh]
      have := openPis_rename c p.nP cv.type 0 ho
      simp only [Option.map_some, renameBlockShape_nP, renameConstantVal, this]
      rfl

end VLean.FamilySoundness.NestedPublicGeneratorRename
