import Spec.Rules.Families.NestedPublicSelection
import Proof.Families.NestedPublicKeySelectionBridge
import Proof.Families.NestedPublicRowRefBridge
import Proof.Families.NestedWalkedTypedBlock

/-!
# The public row selection transports to the target's selection predicate

`NestedPublicSelection.RowSelectAt` says that every class holding a row's constructor either matches
the row's key literally or is positively apart from it, and that a row matching the class of a public
constructor agrees with that constructor's walked datum (`RowRefAt`) and has literal leaf matches
(`RowMatch`). This module carries it along a global renaming `r` to the generic target predicate
`RowSelectTarget` at the renamed block shape, class generator, class reading, classes and row, and
thereby to `NestedWalkedTypedBlock.RowSelectOKWalked` whenever the target environment and shape are the
constructor environment and the sorted shape.

* The key apartness is `keyApartAt_keyApart` (`NestedPublicKeySelectionBridge`); the literal key match
  and the row match are carried by `keyMatchLiteral_rename` and `rowMatch_rename`, the walked datum
  by `rowRefAt_rename`.
* The target match cannot be inverted to the source. The second conjunct instead classifies the
  source class by the first: a public constructor of the generator belongs to its class (the callback
  `hpub`, which the walked generator and the class agreement give: `class_ctor_mem_walked`), so the
  source class is a member of the classes with the row's constructor among its own; the first
  conjunct then gives a literal match or an apartness. A match gives the source row's `RowRefAt` and
  `RowMatch`, renamed. An apartness renames to a `KeyApart` which cannot hold together with the
  target's literal match (`not_match_of_apart`).

No leaf assumes a verdict, a conversion failure or a checker run: the apartness cases are positive.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicSelectionBridge
open VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
open VLean.FamilySoundness.NestedPublicApartnessBridge VLean.FamilySoundness.NestedPublicKeySelectionBridge
open VLean.FamilySoundness.NestedPublicRowsRename (renameBlockShape shapeNames_rename ctors_getD_rename
  keyMatchLiteral_rename NatAvoid AliasLookups renameClassRead)
open VLean.FamilySoundness.NestedGeneratorRename (renameTargetMajor renameClassCtor renameClassGen renameTargetMajor_default
  getD_map_default rcc_cvname)
open VLean.FamilySoundness.NestedLiteralWalkRename (renameNf)
open VLean.FamilySoundness.NestedPublicRowRefBridge (rowRefAt_rename rowMatch_rename keyMatch_toLiteral)
open VLean.FamilySoundness.NestedLiteralMatching (KeyMatchLiteral)
open VLean.FamilySoundness.NestedPublicRows (RowMatchLiteral)
open VLean.FamilySoundness.NestedWalkedGenerator (RowRef)
open VLean.FamilySoundness.NestedUnarySelection (KeyApart not_match_of_apart)
open VLean.FamilySoundness.NestedWalkedTypedBlock (RowSelectOKWalked)

/-- **The generic target selection predicate** at a target environment and shape: the row of
`RowSelectOKWalked`, with the environment and the shape explicit. -/
def RowSelectTarget (env : ConLeche.Env) (p : ConLeche.BlockShape) (g : ConLeche.ClassGen)
    (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor) (e : ConLeche.NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatchLiteral env p (p.formers.map (·.type)) M e.lvls e.ds ∨
    KeyApart env p (p.formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    KeyMatchLiteral env p (p.formers.map (·.type)) (Ms.getD c default) e.lvls e.ds →
    RowRef p g rd c x x.tyN e ∧ RowMatchLiteral env p (p.formers.map (·.type)) g x e

/-- **`RowSelectOKWalked` is the target predicate at the constructor environment and the sorted
shape.** -/
theorem rowSelectOKWalked_of_target {env : ConLeche.Env} {p : ConLeche.BlockShape} {s : ConLeche.Level}
    {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead} {Ms : List ConLeche.TargetMajor}
    {e : ConLeche.NestCtorNf}
    (h : RowSelectTarget (VLean.FamilySoundness.NestedLiteralBlock.ctorEnv env p s) (p.withSort s) g rd Ms e) :
    RowSelectOKWalked env p s g rd Ms e := h

/-- The former types of the renamed shape are the renamed former types. -/
theorem formerTys_rename (r : ConLeche.Name → ConLeche.Name) (p : ConLeche.BlockShape) :
    (renameBlockShape r p).formers.map (·.type) = (p.formers.map (·.type)).map (renameExpr r id) := by
  simp [ConLeche.BlockShape.formers, renameBlockShape, VLean.FamilySoundness.NestedPublicRowsRename.renameMemberShape,
    renameConstantVal, List.map_map, Function.comp_def]

variable {source : VLean.Core.Environment} {stage : VLean.Core.Families.Context}
  {ps : List ConLeche.Name} {view : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name}
  {n : VLean.CoreSoundness.Names} {env' : ConLeche.Env}
  {cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp}

/-- **A public row selection renames to the target predicate.** The callback `hpub`: a public
constructor of the generator is a constructor of its class. -/
theorem rowSelectAt_target (R : ApartRenaming source stage ps view r n env' cmp)
    (sound : VLean.FamilySoundness.NestedRelaxedInference.CmpSound .verified cmp)
    (hnat : NatAvoid r view) (hA : AliasLookups r view env') (hanon : r .anonymous = .anonymous)
    {p : ConLeche.BlockShape} {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead}
    {Ms : List ConLeche.TargetMajor} {e : ConLeche.NestCtorNf}
    (hpub : ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ g.ctors.getD c [] →
      c < Ms.length ∧ (x.cv, x.nF) ∈ (Ms.getD c default).ctors)
    (h : PublicCheck.RowSelectAt source stage ps view p g rd Ms e) :
    RowSelectTarget env' (renameBlockShape r p) (renameClassGen r id g) (renameClassRead r rd)
      (Ms.map (renameTargetMajor r id)) (renameNf r e) := by
  have hs := shapeNames_rename r p
  have hf := formerTys_rename r p
  refine ⟨?_, ?_⟩
  · intro M' hM' hany
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hM'
    have hany' : M.ctors.any (·.1.name == e.ctor) = true := by
      simp only [renameTargetMajor, renameNf, List.any_map, Function.comp_def, renameConstantVal,
        List.any_eq_true, beq_iff_eq] at hany ⊢
      obtain ⟨x, hx, hxe⟩ := hany
      exact ⟨x, hx, R.inj hxe⟩
    rcases h.1 M hM hany' with hm | ha
    · left
      rw [hf]
      exact keyMatchLiteral_rename r R.inj hnat hA hs (keyMatch_toLiteral hm)
    · right
      rw [hf]
      exact keyApartAt_keyApart R sound hnat hA ha
  · intro c x' hx' hctor hmatch
    rw [ctors_getD_rename] at hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    have hctor' : e.ctor = x.cv.name := R.inj hctor
    obtain ⟨hc, hmem⟩ := hpub c x hx
    have hM : Ms.getD c default ∈ Ms := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
      exact List.getElem_mem hc
    have hany : (Ms.getD c default).ctors.any (·.1.name == e.ctor) = true := by
      rw [List.any_eq_true]
      exact ⟨_, hmem, by simp [hctor']⟩
    rw [getD_map_default _ (renameTargetMajor_default r id hanon)] at hmatch
    rcases h.1 _ hM hany with hm | ha
    · obtain ⟨hrow, hmatch'⟩ := h.2 c x hx hctor' hm
      refine ⟨rowRefAt_rename r R.inj hanon hs hrow, ?_⟩
      rw [hf]
      exact rowMatch_rename r R.inj hanon hnat hA hs hmatch'
    · exfalso
      have hk := keyApartAt_keyApart R sound hnat hA ha
      rw [← hf] at hk
      exact not_match_of_apart hk hmatch

/-- **The same, concluded as `RowSelectOKWalked`** when the target environment is the constructor
environment of a target shape `pT` at the sort `s` and the renamed shape is the sorted shape. -/
theorem rowSelectAt_okWalked (R : ApartRenaming source stage ps view r n env' cmp)
    (sound : VLean.FamilySoundness.NestedRelaxedInference.CmpSound .verified cmp)
    (hnat : NatAvoid r view) (hA : AliasLookups r view env') (hanon : r .anonymous = .anonymous)
    {p pT : ConLeche.BlockShape} {s : ConLeche.Level} {base : ConLeche.Env}
    (henv : env' = VLean.FamilySoundness.NestedLiteralBlock.ctorEnv base pT s)
    (hshape : renameBlockShape r p = pT.withSort s)
    {g : ConLeche.ClassGen} {rd : ConLeche.ClassRead} {Ms : List ConLeche.TargetMajor}
    {e : ConLeche.NestCtorNf}
    (hpub : ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ g.ctors.getD c [] →
      c < Ms.length ∧ (x.cv, x.nF) ∈ (Ms.getD c default).ctors)
    (h : PublicCheck.RowSelectAt source stage ps view p g rd Ms e) :
    RowSelectOKWalked base pT s (renameClassGen r id g) (renameClassRead r rd)
      (Ms.map (renameTargetMajor r id)) (renameNf r e) := by
  have := rowSelectAt_target R sound hnat hA hanon hpub h
  rw [hshape, henv] at this
  exact rowSelectOKWalked_of_target this

end VLean.FamilySoundness.NestedPublicSelectionBridge
