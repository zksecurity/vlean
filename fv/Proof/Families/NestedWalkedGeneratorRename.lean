import Proof.Families.NestedPublicGeneratorRename
import Proof.Families.NestedWalkedGenerator

/-!
# The public generator over walked data commutes with a constant renaming

`NestedPublicGeneratorRename.pubGen_rename`, for `pubGenWithData`: under the same finite lookup
hypotheses (`FamilyLookups`, resolved constructors, quotient avoidance, an injective constant map),
the generator over the renamed data at the renamed block is the renamed generator. The data is
renamed term by term.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedWalkedGeneratorRename
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedLiteralWalkRename VLean.FamilySoundness.NestedPublicRows
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedPublicGenerator
  VLean.FamilySoundness.NestedDatumIndependence VLean.FamilySoundness.NestedPublicGeneratorRename
  VLean.FamilySoundness.NestedWalkedGenerator

section PubCtor
variable (c : Name → Name) (inj : Function.Injective c)
include inj

theorem pubCtorWith_rename (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (cls : Nat)
    (ctor : ConstantVal × Nat) (tyN : ConLeche.Expr) (x : ClassCtor)
    (h : pubCtorWith p rd M cls ctor tyN = some x) :
    pubCtorWith (renameBlockShape c p) (renameClassRead c rd) (renameTargetMajor c id M) cls
      (renameCtor c ctor) (renameExpr c id tyN) = some (renameClassCtor c id x) := by
  unfold pubCtorWith at h ⊢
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
      cases ho : openPisAtFvars ctor.2 tyN (p.nP + p.k) with
      | none => rw [ho] at h; exact nomatch h
      | some q2 =>
        obtain ⟨fvs, r2⟩ := q2
        rw [ho] at h
        simp only at h
        have ho' : openPisAtFvars (renameCtor c ctor).2 (renameExpr c id tyN)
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

section Gen
variable (c : Name → Name) (inj : Function.Injective c)
  {fe fe' : FEnv} (hF : FamilyLookups c fe.find? fe'.find?) (hR : ConstructorsResolve fe.find?)
  (hQ : QuotAvoid c fe.find?)
include inj hF hR hQ

omit hF hR hQ in
theorem pubCtorsWith_rename (hanon : c .anonymous = .anonymous) (p : BlockShape) (rd : ClassRead)
    (Ms : List TargetMajor) (data : List (List ConLeche.Expr)) (cs : List (List ClassCtor))
    (h : pubCtorsWith p rd Ms data = some cs) :
    pubCtorsWith (renameBlockShape c p) (renameClassRead c rd) (Ms.map (renameTargetMajor c id))
      (data.map (List.map (renameExpr c id))) = some (cs.map (List.map (renameClassCtor c id))) := by
  unfold pubCtorsWith at h ⊢
  rw [List.length_map]
  have := mapM_transport (α := Nat) (α' := Nat)
    (fun cls => do
      let M := Ms.getD cls default
      let ds := data.getD cls []
      if ds.length = M.ctors.length then
        (M.ctors.zip ds).mapM fun q => pubCtorWith p rd M cls q.1 q.2
      else none)
    (fun cls => do
      let M := (Ms.map (renameTargetMajor c id)).getD cls default
      let ds := (data.map (List.map (renameExpr c id))).getD cls []
      if ds.length = M.ctors.length then
        (M.ctors.zip ds).mapM fun q =>
          pubCtorWith (renameBlockShape c p) (renameClassRead c rd) M cls q.1 q.2
      else none)
    id (List.map (renameClassCtor c id)) (List.range Ms.length) ?_ cs h
  · simpa using this
  · intro cls _ xs hxs
    have hM : (Ms.map (renameTargetMajor c id)).getD cls default =
        renameTargetMajor c id (Ms.getD cls default) :=
      getD_map_default _ (renameTargetMajor_default c id hanon) Ms cls
    have hd : (data.map (List.map (renameExpr c id))).getD cls [] =
        (data.getD cls []).map (renameExpr c id) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases data[cls]? <;> rfl
    simp only [id, hM, hd]
    by_cases hl : (data.getD cls []).length = (Ms.getD cls default).ctors.length
    · rw [if_pos hl] at hxs
      rw [if_pos (by
        show ((data.getD cls []).map (renameExpr c id)).length =
          ((Ms.getD cls default).ctors.map (renameCtor c)).length
        simpa using hl)]
      have hz : ((renameTargetMajor c id (Ms.getD cls default)).ctors.zip
          ((data.getD cls []).map (renameExpr c id))) =
          ((Ms.getD cls default).ctors.zip (data.getD cls [])).map
            (fun (q : (ConstantVal × Nat) × ConLeche.Expr) => (renameCtor c q.1, renameExpr c id q.2)) := by
        show ((Ms.getD cls default).ctors.map (renameCtor c)).zip _ = _
        rw [List.zip_map]
        rfl
      rw [hz]
      exact mapM_transport (fun (q : (ConstantVal × Nat) × ConLeche.Expr) =>
          pubCtorWith p rd (Ms.getD cls default) cls q.1 q.2)
        (fun (q : (ConstantVal × Nat) × ConLeche.Expr) => pubCtorWith (renameBlockShape c p) (renameClassRead c rd)
          (renameTargetMajor c id (Ms.getD cls default)) cls q.1 q.2)
        (fun (q : (ConstantVal × Nat) × ConLeche.Expr) => (renameCtor c q.1, renameExpr c id q.2))
        (renameClassCtor c id) _
        (fun (q : (ConstantVal × Nat) × ConLeche.Expr) _ x hx => pubCtorWith_rename c inj p rd _ cls q.1 q.2 x hx) xs hxs
    · rw [if_neg hl] at hxs
      simp at hxs

theorem pubGenWithData_rename (hanon : c .anonymous = .anonymous) (p : BlockShape)
    (params : List ConLeche.Expr) (rd : ClassRead) (data : List (List ConLeche.Expr))
    (g : ClassGen) (h : pubGenWithData fe p params rd data = some g) :
    pubGenWithData fe' (renameBlockShape c p) (params.map (renameExpr c id)) (renameClassRead c rd)
      (data.map (List.map (renameExpr c id))) = some (renameClassGen c id g) := by
  unfold pubGenWithData at h ⊢
  simp only [bind, Option.bind] at h ⊢
  cases hM : pubMajors fe p params rd with
  | none => rw [hM] at h; exact nomatch h
  | some Ms =>
    rw [hM] at h
    rw [pubMajors_rename c inj hF hR hQ p params rd Ms hM]
    simp only at h ⊢
    cases hC : pubCtorsWith p rd Ms data with
    | none => rw [hC] at h; exact nomatch h
    | some cs =>
      rw [hC] at h
      rw [pubCtorsWith_rename c inj hanon p rd Ms data cs hC]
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

end VLean.FamilySoundness.NestedWalkedGeneratorRename
