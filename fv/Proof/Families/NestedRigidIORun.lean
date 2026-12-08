import Proof.Families.NestedRigidIOCore
import Proof.Families.NestedTermInference

/-!
# The rigid apartness needs only the io grade of the typing

`NestedRigidHeads.Apart.run` asks the typing judgment for `TyOK`: a full-grade run (`core`), an io run
(`io`) and the literal embedding (`lit`). The proof of the checker's `false` uses only the io grade
(`stuckIrrel` reads `inferTypeIO`). This module restates the run theorems at `IOGrade Ty` alone, by a
copy of the narrow proofs:

* `stuckIrrel_inert_io`, `stuckIrrel_heads_io`, `HeadsApart.run_io`, and the mutual `Apart.run_io` /
  `ArgsApart.run_io`: the apartness derivation (the old `Apart`, `ArgsApart`, `HeadsApart` data) gives
  `isDefEqCore mode eager env d x y = .ok false` from an io-grade run of the judgment;
* `termInfer_ioGrade`: the finite `TermInfer cmp` judgment has the io run at every mode and eagerness
  for any comparison `cmp`: inference at the io grade never compares an argument's type with its
  domain, and the normalizations are run by `HeadNormal.run` at all modes. No soundness of `cmp` is
  needed.

No path of the apartness runs the full-grade inference.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRigidIORun
open ConLeche VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLevelCompare VLean.FamilySoundness.NestedRigidHeads
  VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedHeadReduction (HeadNormal)

variable {env : Env}

/-! ## The finite inference judgment at the io grade -/

/-- **`TermInfer cmp` is run at the io grade for any comparison**: no soundness of `cmp` is needed. -/
theorem termInfer_ioGrade (cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp) :
    IOGrade (TermInfer cmp) := by
  intro env d e ty h mode eager
  induction h with
  | sort d u => rw [inferTypeIO_unfold]; rfl
  | fvar d i ty scope =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, scope, pure, Except.pure]
  | const d n us ci stored arity =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, stored, arity, pure, Except.pure]
  | natLit d n stored =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, stored, pure, Except.pure]
  | strLit d s stored =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, stored, pure, Except.pure]
  | app d f a tf dom body ta fn norm arg agree ihf iha =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h1 : (pureFns mode eager env).inferIO d f = .ok tf := ihf
    have h2 : (pureFns mode eager env).whnf d tf = .ok (.forallE dom body) := by
      rw [whnf_def]; exact norm.run mode eager d
    simp [h1, h2, bind, Except.bind, pure, Except.pure]
  | pi d dom body td tr u v domain dn range rn ihd ihr =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h1 : (pureFns mode eager env).inferIO d dom = .ok td := ihd
    have h2 : (pureFns mode eager env).inferIO (d + 1) (body.instantiate1 (.fvar d dom)) = .ok tr := ihr
    have h3 : (pureFns mode eager env).whnf d td = .ok (.sort u) := by
      rw [whnf_def]; exact dn.run mode eager d
    have h4 : (pureFns mode eager env).whnf (d + 1) tr = .ok (.sort v) := by
      rw [whnf_def]; exact rn.run mode eager (d + 1)
    simp [h1, h2, h3, h4, ensureSort, bind, Except.bind, pure, Except.pure]
  | lam d dom body td ty u domain dn range ihd ihr =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h2 : (pureFns mode eager env).inferIO (d + 1) (body.instantiate1 (.fvar d dom)) = .ok ty := ihr
    simp [h2, bind, Except.bind, pure, Except.pure]
  | letE d ty v b tty tv bty u annot tn value agree body iha ihv ihb =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    exact ihb

/-- **The apartness runs from the io grade of the finite judgment alone.** -/
theorem Apart.run_termInfer (cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp) {d : Nat}
    {x y : ConLeche.Expr} (h : Apart (TermInfer cmp) env d x y) (mode : CheckMode) (eager : Bool) :
    isDefEqCore mode eager env d x y = .ok false :=
  Apart.run_io (termInfer_ioGrade cmp) h mode eager

end VLean.FamilySoundness.NestedRigidIORun
