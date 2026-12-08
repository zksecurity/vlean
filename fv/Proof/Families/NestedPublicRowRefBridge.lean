import Spec.Rules.Families.NestedPublicSelection
import Proof.Families.NestedPublicRowsRename
import Proof.Families.NestedWalkedGenerator

/-!
# The public row against the walked datum, in the proof's terms and renamed

`NestedPublicSelection` specifies the row of a constructor against the walked datum `T`
(`RowRefAt`: its telescope relation reads `T` and the row, erased, with no reference to the declared
specialization) and the literal key match of a row's recursive leaves (`RowMatch`). The proof's
`NestedWalkedGenerator.RowRef` and `NestedLiteralMatching.RowMatchLiteral` are the same readings in the
proof's own definitions; the specification restates them for the trusted side. This module identifies
them (`rowRefAt_toRowRef`, `rowMatch_toLiteral`: the relations `fieldRelB`, `teleRelB`, `specsOf`,
`canonLeaf` are the same functions, the literal key match differs in the shape of the parameter-pair
list), and carries a row against `T` along a constant renaming (`rowRef_rename`), the reference
renamed with the rest and never compared with the declared specialization.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedPublicRowRefBridge
open ConLeche VLean.TermAdmission.PublicRename
  VLean.FamilySoundness.NestedGeneratorRename VLean.FamilySoundness.NestedLiteralRename
  VLean.FamilySoundness.NestedWalkNames VLean.FamilySoundness.NestedLiteralWalkRename
  VLean.FamilySoundness.NestedPublicRowsRename VLean.FamilySoundness.NestedAliasCompare
  VLean.FamilySoundness.NestedLiteralMatching VLean.FamilySoundness.NestedDatumIndependence
  VLean.FamilySoundness.NestedPublicGenerator VLean.Families.NestedGeneratedRule
  VLean.FamilySoundness.NestedWalkedGenerator
open VLean.FamilySoundness.NestedPublicRows (RowMatchLiteral)

/-! ## The specification's relations are the proof's -/

theorem fieldRelB_eq (n : Nat) : ∀ (k : Nat) (a b : ConLeche.Expr),
    VLean.Core.Families.Nested.PublicCheck.fieldRelB n k a b =
      VLean.FamilySoundness.NestedPublicRows.fieldRelB n k a b
  | 0, a, b => rfl
  | k + 1, a, b => by
    cases a <;> cases b <;>
      first
      | rfl
      | (simp only [VLean.Core.Families.Nested.PublicCheck.fieldRelB,
          VLean.FamilySoundness.NestedPublicRows.fieldRelB, fieldRelB_eq n k])

theorem teleRelB_eq : ∀ (ss : List (Option (Nat × Nat))) (a b : ConLeche.Expr),
    VLean.Core.Families.Nested.PublicCheck.teleRelB ss a b =
      VLean.FamilySoundness.NestedPublicRows.teleRelB ss a b
  | [], a, b => rfl
  | s :: ss, a, b => by
    cases a <;> cases b <;>
      first
      | rfl
      | (simp only [VLean.Core.Families.Nested.PublicCheck.teleRelB,
          VLean.FamilySoundness.NestedPublicRows.teleRelB, teleRelB_eq ss]
         cases s <;> simp [fieldRelB_eq])

theorem specsOf_eq (g : ClassGen) (x : ClassCtor) :
    VLean.Core.Families.Nested.PublicCheck.specsOf g x = VLean.FamilySoundness.NestedPublicRows.specsOf g x :=
  rfl

theorem canonLeaf_eq (d nF : Nat) (T : ConLeche.Expr) (i tele : Nat) :
    VLean.Core.Families.Nested.PublicCheck.canonLeaf d nF T i tele =
      VLean.FamilySoundness.NestedPublicRows.canonLeaf d nF T i tele := rfl

/-- **A specified row against the datum `T` is the proof's `RowRef`.** -/
theorem rowRefAt_toRowRef {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat} {x : ClassCtor}
    {T : ConLeche.Expr} {e : NestCtorNf}
    (h : VLean.Core.Families.Nested.PublicCheck.RowRefAt p g rd c x T e) : RowRef p g rd c x T e where
  ctor := h.ctor
  tele := by
    have := h.tele
    rw [teleRelB_eq, specsOf_eq] at this
    exact this
  kinds := h.kinds
  leaf := fun i t tele hk => by
    obtain ⟨bs, l, us, hcl, hhead, hocc⟩ := h.leaf i t tele hk
    exact ⟨bs, l, us, hcl, hhead, hocc⟩

/-! ## The literal match -/

theorem aliasPair_toProof {env : Env} {N C : Name}
    (h : VLean.Core.Families.Nested.PublicCheck.AliasPair env N C) : AliasPair env N C :=
  ⟨h.ne, h.notZero, h.alias, h.family, h.sameSort⟩

theorem paramPairLit_toProof {env : Env} {absM : ConLeche.Expr → ConLeche.Expr} {pfvs : List ConLeche.Expr}
    {a b : ConLeche.Expr}
    (h : VLean.Core.Families.Nested.PublicCheck.ParamPairLit env absM pfvs a b) :
    ParamPairLit env absM pfvs a b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  rcases h5 with h5 | ⟨N, C, hp, ho⟩
  · exact Or.inl h5
  · exact Or.inr ⟨N, C, aliasPair_toProof hp, ho⟩

theorem pairsLit_toProof {env : Env} {absM : ConLeche.Expr → ConLeche.Expr} {pfvs : List ConLeche.Expr} :
    ∀ {as bs : List ConLeche.Expr},
      VLean.Core.Families.Nested.PublicCheck.PairsLit env absM pfvs as bs → PairsLit env absM pfvs as bs
  | [], [], _ => .nil
  | a :: as, b :: bs, ⟨hl, hp⟩ =>
    .cons (paramPairLit_toProof (hp 0 a b rfl rfl))
      (pairsLit_toProof ⟨by simpa using hl, fun i a' b' ha hb => hp (i + 1) a' b' (by simpa using ha)
        (by simpa using hb)⟩)
  | [], _ :: _, ⟨hl, _⟩ => by simp at hl
  | _ :: _, [], ⟨hl, _⟩ => by simp at hl

/-- **A specified key match is the proof's `KeyMatchLiteral`.** -/
theorem keyMatch_toLiteral {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {M : TargetMajor} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h : VLean.Core.Families.Nested.PublicCheck.KeyMatch env p formerTys M us ds) :
    KeyMatchLiteral env p formerTys M us ds :=
  ⟨h.1, pairsLit_toProof h.2⟩

/-- **A specified row match is the proof's `RowMatchLiteral`.** -/
theorem rowMatch_toLiteral {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {g : ClassGen}
    {x : ClassCtor} {e : NestCtorNf}
    (h : VLean.Core.Families.Nested.PublicCheck.RowMatch env p formerTys g x e) :
    RowMatchLiteral env p formerTys g x e := fun i t tele hk => by
  obtain ⟨bs, l, us, hcl, hhead, hkm⟩ := h i t tele hk
  exact ⟨bs, l, us, hcl, hhead, keyMatch_toLiteral hkm⟩

/-! ## Renaming -/

section Rename
variable (c : Name → Name) (inj : Function.Injective c) (hanon : c .anonymous = .anonymous)
include inj hanon

/-- **A row against the datum `T` renames** to a row against the renamed datum, for the renamed
shape, class generator, reading and constructor. -/
theorem rowRef_rename {p p' : BlockShape} (hp : ShapeNames c p p') {g : ClassGen} {rd : ClassRead}
    {cls : Nat} {x : ClassCtor} {T : ConLeche.Expr} {e : NestCtorNf} (h : RowRef p g rd cls x T e) :
    RowRef p' (renameClassGen c id g) (renameClassRead c rd) cls (renameClassCtor c id x)
      (renameExpr c id T) (renameNf c e) where
  ctor := by rw [renameNf_ctor, rcc_cvname, h.ctor]
  tele := by
    rw [renameNf_ty, specsOf_rename c hanon]
    have e1 : ER (renameExpr c id T) = renameExpr c id (ER T) := er_rename c _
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

/-- **A specified row against the walked datum renames** to a proof row against the renamed
datum, with `tyN` preserved as the renamed reference and no equation with `tyD`. -/
theorem rowRefAt_rename {p p' : BlockShape} (hp : ShapeNames c p p') {g : ClassGen} {rd : ClassRead}
    {cls : Nat} {x : ClassCtor} {e : NestCtorNf}
    (h : VLean.Core.Families.Nested.PublicCheck.RowRefAt p g rd cls x x.tyN e) :
    RowRef p' (renameClassGen c id g) (renameClassRead c rd) cls (renameClassCtor c id x)
      (renameClassCtor c id x).tyN (renameNf c e) :=
  rowRef_rename c inj hanon hp (rowRefAt_toRowRef h)

/-- **A specified row match renames** to the proof's literal match for the renamed data. -/
theorem rowMatch_rename {env env' : Env} (hnat : NatAvoid c env) (hA : AliasLookups c env env')
    {p p' : BlockShape} (hp : ShapeNames c p p') {formerTys : List ConLeche.Expr} {g : ClassGen}
    {x : ClassCtor} {e : NestCtorNf}
    (h : VLean.Core.Families.Nested.PublicCheck.RowMatch env p formerTys g x e) :
    RowMatchLiteral env' p' (formerTys.map (renameExpr c id)) (renameClassGen c id g)
      (renameClassCtor c id x) (renameNf c e) :=
  rowMatchLiteral_rename c inj hanon hnat hA hp (rowMatch_toLiteral h)

end Rename

end VLean.FamilySoundness.NestedPublicRowRefBridge
