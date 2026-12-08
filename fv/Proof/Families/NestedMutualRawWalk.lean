import Proof.Families.NestedMutualBlock
import Proof.Families.NestedRoseRawSources
import Proof.Families.NestedPublicWalkSteps
import Proof.Families.NestedPublicFEnvCongr
import Proof.Families.NestedPublicRootProducer
import Proof.Families.NestedStagedInert
import Proof.Families.NestedInertBridge
import Proof.Families.NestedDecodeView
import Proof.Families.NestedRelaxedGate

/-!
# The root frame and the seed of the two-key nested-mutual witness, produced finitely

The relaxed certificate's positivity walk of the public `B` block at the former bundle: the root frame
over the single member's constructor (`node`) and the one outside class's seed (`UserList Rose`, whose walk
meets the container's `nil` and `cons`). The certificates are *produced*: `rootCertB` and `seedB` are
computed on the block, step by step, and their soundness theorems give `RootCertAt` and `SeedCertAt`;
the recorded rows are the producers' own. There is no literal in the block, so the literal slots are
`none`; no accepted checker run is a field.

The walk reads `Expr.bvarB`/`fvarB`/`hasLP`, whose packed word holds an `mixHash` the kernel cannot
reduce. Each leaf is therefore evaluated by `cbv` after rewriting those reads to their pure walks
(`bvarB_eq`, `fvarB_eq`, `hasLP_*`), on literal inputs, and the producers are composed by the step lemmas
of `NestedPublicWalkSteps` instead of being evaluated as one term.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedMutual
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.FamilySoundness.NestedRose (roseSources userBefore actualRoles)
open VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicRootProducer VLean.FamilySoundness.NestedPublicWalkProducer
  VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedPublicNormalCertificate
  VLean.FamilySoundness.NestedPublicStageCertificate VLean.FamilySoundness.NestedPublicWalkDecide
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedRelaxedGate

attribute [cbv_eval] ConLeche.Expr.bvarB_eq ConLeche.Expr.fvarB_eq ConLeche.Expr.hasLP_bvar
  ConLeche.Expr.hasLP_fvar ConLeche.Expr.hasLP_sort ConLeche.Expr.hasLP_const ConLeche.Expr.hasLP_lit
  ConLeche.Expr.hasLP_app ConLeche.Expr.hasLP_lam ConLeche.Expr.hasLP_forallE ConLeche.Expr.hasLP_letE
  ConLeche.Expr.hasLP_proj

theorem eq_getD {α : Type} [Inhabited α] {o : Option α} (h : o.isSome = true) :
    o = some (o.getD default) := by
  cases o with
  | none => simp at h
  | some a => rfl

theorem list1 {α : Type} [Inhabited α] (L : List α) (h : L.length = 1) : L = [L.getD 0 default] := by
  match L, h with
  | [a], _ => rfl

theorem list2 {α : Type} [Inhabited α] (L : List α) (h : L.length = 2) :
    L = [L.getD 0 default, L.getD 1 default] := by
  match L, h with
  | [a, b], _ => rfl

/-- The result sort of the members. -/
def rsort : ConLeche.Level := .succ .zero
def rshape : ConLeche.BlockShape := PublicCheck.shape block rsort
def renv : ConLeche.Env := roseSources.environment
def rctx : ConLeche.NestCtx := rshape.nestCtx [] renv.find?

def rcfg : Cfg :=
  ⟨none, none, PublicCheck.formerStage userBefore block actualRoles, PublicCheck.formerView roseSources block,
    [], 32, 32, 8, rctx⟩

/-! ## The literals the walk meets -/

def rtyA : ConLeche.Expr := ConLeche.Expr.fvar 0 (ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))
def rtyB : ConLeche.Expr := ConLeche.Expr.fvar 1 (ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))
def rholes : List ConLeche.Expr := [rtyA, rtyB]
def rcn : ConLeche.Name := ConLeche.Name.num ConLeche.Name.anonymous 0
def rus : List ConLeche.Level := [ConLeche.Level.zero]
def rgrp : List (ConLeche.Name × ConLeche.Expr) :=
  [(rcn, ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))]
def rk : ConLeche.NestFieldKind := ConLeche.NestFieldKind.nested ((0 : Nat) != 0)

set_option maxRecDepth 100000 in
theorem holes_eq : ConLeche.nestHoles rctx = some rholes := by cbv

def rfe : ConLeche.FEnv := VLean.FamilySoundness.NestedPublicFEnvCongr.listView renv
/-! ## The key 1 frame -/

def rds1 : List ConLeche.Expr := [rtyB]
def rdom1 : ConLeche.Expr := ConLeche.Expr.app (ConLeche.Expr.const rcn rus) rtyB
def rcrest1 : ConLeche.Expr := ConLeche.Expr.forallE rdom1 rtyA
def fAct1 : List ConLeche.NestKey := ConLeche.grpKeys rus rds1 rgrp ++ []
def fProg1 : List ConLeche.NestHole :=
  (ConLeche.grpNews rus rds1 (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp).reverse ++ []
def fHi1 : Nat := rctx.hiAt ([] : List ConLeche.NestHole).length + rgrp.length
def fHoles1 : List ConLeche.Expr :=
  ConLeche.grpHoles (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp

def rctors1 : List (ConLeche.ConstantVal × Nat) := (frameCtorsOf rctx (rctx.hiAt 0) rus rds1 rgrp).getD []
set_option maxRecDepth 100000 in
theorem rctors_some1 : (frameCtorsOf rctx (rctx.hiAt 0) rus rds1 rgrp).isSome = true := by cbv
theorem rctors_eq1 : frameCtorsOf rctx (rctx.hiAt 0) rus rds1 rgrp = some rctors1 := eq_getD rctors_some1
set_option maxRecDepth 100000 in
theorem rctors_len1 : rctors1.length = 2 := by cbv
def rc0_1 : ConLeche.ConstantVal × Nat := rctors1.getD 0 default
def rc1_1 : ConLeche.ConstantVal × Nat := rctors1.getD 1 default
theorem rctors_l1 : rctors1 = [rc0_1, rc1_1] := list2 _ rctors_len1

set_option maxRecDepth 100000 in
theorem keys_ok1 : (rgrp.all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ([] : List ConLeche.NestHole).length) p.1 rus rds1) = true := by
  cbv

/-! ## The key 2 frame -/

def rds2 : List ConLeche.Expr := [rtyA]
def rdom2 : ConLeche.Expr := ConLeche.Expr.app (ConLeche.Expr.const rcn rus) rtyA
def rcrest2 : ConLeche.Expr := ConLeche.Expr.forallE rdom2 rtyB
def fAct2 : List ConLeche.NestKey := ConLeche.grpKeys rus rds2 rgrp ++ []
def fProg2 : List ConLeche.NestHole :=
  (ConLeche.grpNews rus rds2 (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp).reverse ++ []
def fHi2 : Nat := rctx.hiAt ([] : List ConLeche.NestHole).length + rgrp.length
def fHoles2 : List ConLeche.Expr :=
  ConLeche.grpHoles (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp

def rctors2 : List (ConLeche.ConstantVal × Nat) := (frameCtorsOf rctx (rctx.hiAt 0) rus rds2 rgrp).getD []
set_option maxRecDepth 100000 in
theorem rctors_some2 : (frameCtorsOf rctx (rctx.hiAt 0) rus rds2 rgrp).isSome = true := by cbv
theorem rctors_eq2 : frameCtorsOf rctx (rctx.hiAt 0) rus rds2 rgrp = some rctors2 := eq_getD rctors_some2
set_option maxRecDepth 100000 in
theorem rctors_len2 : rctors2.length = 2 := by cbv
def rc0_2 : ConLeche.ConstantVal × Nat := rctors2.getD 0 default
def rc1_2 : ConLeche.ConstantVal × Nat := rctors2.getD 1 default
theorem rctors_l2 : rctors2 = [rc0_2, rc1_2] := list2 _ rctors_len2

set_option maxRecDepth 100000 in
theorem keys_ok2 : (rgrp.all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ([] : List ConLeche.NestHole).length) p.1 rus rds2) = true := by
  cbv

def fNames : List ConLeche.Name := rgrp.map (·.1)

-- The key 1 frame at gas 7 and fuel 1023.
set_option maxRecDepth 100000 in
theorem nil_some_a1 : (ctorsP rcfg 6 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_a1 : (ctorsP rcfg 5 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1]).isSome = true := by cbv
@[irreducible] def rN_a1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 6 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1]).getD []
@[irreducible] def rK_a1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 5 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1]).getD []
theorem nil_eq_a1 : ctorsP rcfg 6 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1] = some rN_a1 := by
  unfold rN_a1; exact eq_getD nil_some_a1
theorem cons_eq_a1 : ctorsP rcfg 5 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1] = some rK_a1 := by
  unfold rK_a1; exact eq_getD cons_some_a1
theorem frame_eq_a1 : frameP rcfg 7 1023 [] [] rus rds1 rgrp = some (rN_a1 ++ rK_a1) := by
  have h := frameP_step_g rcfg 7 6 1023 (by decide) [] [] rus rds1 rgrp rctors1 rctors_eq1 keys_ok1
  have e1 := ctorsP_split_g rcfg 6 4 5 1023 (by decide) (by decide) fAct1 fProg1 fHi1 rus rds1
    fNames fHoles1 rc0_1 [rc1_1]
  rw [nil_eq_a1, cons_eq_a1] at e1
  rw [h, rctors_l1]
  exact e1

-- The key 1 frame at gas 8 and fuel 1023.
set_option maxRecDepth 100000 in
theorem nil_some_b1 : (ctorsP rcfg 7 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_b1 : (ctorsP rcfg 6 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1]).isSome = true := by cbv
@[irreducible] def rN_b1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 7 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1]).getD []
@[irreducible] def rK_b1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 6 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1]).getD []
theorem nil_eq_b1 : ctorsP rcfg 7 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1] = some rN_b1 := by
  unfold rN_b1; exact eq_getD nil_some_b1
theorem cons_eq_b1 : ctorsP rcfg 6 1023 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1] = some rK_b1 := by
  unfold rK_b1; exact eq_getD cons_some_b1
theorem frame_eq_b1 : frameP rcfg 8 1023 [] [] rus rds1 rgrp = some (rN_b1 ++ rK_b1) := by
  have h := frameP_step_g rcfg 8 7 1023 (by decide) [] [] rus rds1 rgrp rctors1 rctors_eq1 keys_ok1
  have e1 := ctorsP_split_g rcfg 7 5 6 1023 (by decide) (by decide) fAct1 fProg1 fHi1 rus rds1
    fNames fHoles1 rc0_1 [rc1_1]
  rw [nil_eq_b1, cons_eq_b1] at e1
  rw [h, rctors_l1]
  exact e1

-- The key 1 frame at gas 10 and fuel 1025.
set_option maxRecDepth 100000 in
theorem nil_some_c1 : (ctorsP rcfg 9 1025 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_c1 : (ctorsP rcfg 8 1025 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1]).isSome = true := by cbv
@[irreducible] def rN_c1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 9 1025 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1]).getD []
@[irreducible] def rK_c1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 8 1025 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1]).getD []
theorem nil_eq_c1 : ctorsP rcfg 9 1025 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc0_1] = some rN_c1 := by
  unfold rN_c1; exact eq_getD nil_some_c1
theorem cons_eq_c1 : ctorsP rcfg 8 1025 fAct1 fProg1 fHi1 rus rds1 fNames fHoles1 [rc1_1] = some rK_c1 := by
  unfold rK_c1; exact eq_getD cons_some_c1
theorem frame_eq_c1 : frameP rcfg 10 1025 [] [] rus rds1 rgrp = some (rN_c1 ++ rK_c1) := by
  have h := frameP_step_g rcfg 10 9 1025 (by decide) [] [] rus rds1 rgrp rctors1 rctors_eq1 keys_ok1
  have e1 := ctorsP_split_g rcfg 9 7 8 1025 (by decide) (by decide) fAct1 fProg1 fHi1 rus rds1
    fNames fHoles1 rc0_1 [rc1_1]
  rw [nil_eq_c1, cons_eq_c1] at e1
  rw [h, rctors_l1]
  exact e1

-- The key 2 frame at gas 7 and fuel 1023.
set_option maxRecDepth 100000 in
theorem nil_some_a2 : (ctorsP rcfg 6 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_a2 : (ctorsP rcfg 5 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2]).isSome = true := by cbv
@[irreducible] def rN_a2 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 6 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2]).getD []
@[irreducible] def rK_a2 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 5 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2]).getD []
theorem nil_eq_a2 : ctorsP rcfg 6 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2] = some rN_a2 := by
  unfold rN_a2; exact eq_getD nil_some_a2
theorem cons_eq_a2 : ctorsP rcfg 5 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2] = some rK_a2 := by
  unfold rK_a2; exact eq_getD cons_some_a2
theorem frame_eq_a2 : frameP rcfg 7 1023 [] [] rus rds2 rgrp = some (rN_a2 ++ rK_a2) := by
  have h := frameP_step_g rcfg 7 6 1023 (by decide) [] [] rus rds2 rgrp rctors2 rctors_eq2 keys_ok2
  have e1 := ctorsP_split_g rcfg 6 4 5 1023 (by decide) (by decide) fAct2 fProg2 fHi2 rus rds2
    fNames fHoles2 rc0_2 [rc1_2]
  rw [nil_eq_a2, cons_eq_a2] at e1
  rw [h, rctors_l2]
  exact e1

-- The key 2 frame at gas 8 and fuel 1023.
set_option maxRecDepth 100000 in
theorem nil_some_b2 : (ctorsP rcfg 7 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_b2 : (ctorsP rcfg 6 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2]).isSome = true := by cbv
@[irreducible] def rN_b2 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 7 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2]).getD []
@[irreducible] def rK_b2 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 6 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2]).getD []
theorem nil_eq_b2 : ctorsP rcfg 7 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2] = some rN_b2 := by
  unfold rN_b2; exact eq_getD nil_some_b2
theorem cons_eq_b2 : ctorsP rcfg 6 1023 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2] = some rK_b2 := by
  unfold rK_b2; exact eq_getD cons_some_b2
theorem frame_eq_b2 : frameP rcfg 8 1023 [] [] rus rds2 rgrp = some (rN_b2 ++ rK_b2) := by
  have h := frameP_step_g rcfg 8 7 1023 (by decide) [] [] rus rds2 rgrp rctors2 rctors_eq2 keys_ok2
  have e1 := ctorsP_split_g rcfg 7 5 6 1023 (by decide) (by decide) fAct2 fProg2 fHi2 rus rds2
    fNames fHoles2 rc0_2 [rc1_2]
  rw [nil_eq_b2, cons_eq_b2] at e1
  rw [h, rctors_l2]
  exact e1

-- The key 2 frame at gas 10 and fuel 1025.
set_option maxRecDepth 100000 in
theorem nil_some_c2 : (ctorsP rcfg 9 1025 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_c2 : (ctorsP rcfg 8 1025 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2]).isSome = true := by cbv
@[irreducible] def rN_c2 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 9 1025 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2]).getD []
@[irreducible] def rK_c2 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 8 1025 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2]).getD []
theorem nil_eq_c2 : ctorsP rcfg 9 1025 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc0_2] = some rN_c2 := by
  unfold rN_c2; exact eq_getD nil_some_c2
theorem cons_eq_c2 : ctorsP rcfg 8 1025 fAct2 fProg2 fHi2 rus rds2 fNames fHoles2 [rc1_2] = some rK_c2 := by
  unfold rK_c2; exact eq_getD cons_some_c2
theorem frame_eq_c2 : frameP rcfg 10 1025 [] [] rus rds2 rgrp = some (rN_c2 ++ rK_c2) := by
  have h := frameP_step_g rcfg 10 9 1025 (by decide) [] [] rus rds2 rgrp rctors2 rctors_eq2 keys_ok2
  have e1 := ctorsP_split_g rcfg 9 7 8 1025 (by decide) (by decide) fAct2 fProg2 fHi2 rus rds2
    fNames fHoles2 rc0_2 [rc1_2]
  rw [nil_eq_c2, cons_eq_c2] at e1
  rw [h, rctors_l2]
  exact e1

/-! ## The roots' constructors `A.mk` and `B.mk` -/

def rn1 : ConLeche.ConstantVal × Nat := (rshape.memberCtors.getD 0 default).getD 0 default
def rn2 : ConLeche.ConstantVal × Nat := (rshape.memberCtors.getD 1 default).getD 0 default
set_option maxRecDepth 100000 in
theorem mc_len : rshape.memberCtors.length = 2 := by cbv
set_option maxRecDepth 100000 in
theorem mc_len1 : (rshape.memberCtors.getD 0 default).length = 1 := by cbv
set_option maxRecDepth 100000 in
theorem mc_len2 : (rshape.memberCtors.getD 1 default).length = 1 := by cbv
theorem mc : rshape.memberCtors = [[rn1], [rn2]] := by
  have e0 := list2 rshape.memberCtors mc_len
  have e1 := list1 (rshape.memberCtors.getD 0 default) mc_len1
  have e2 := list1 (rshape.memberCtors.getD 1 default) mc_len2
  rw [e1, e2] at e0
  exact e0

set_option maxRecDepth 100000 in
theorem node_n1 : nselOf rshape [] rholes [rn1] = 1024 := by cbv
theorem node_arity1 : rn1.2 = 0 + 1 := by cbv
set_option maxRecDepth 100000 in
theorem node_nodup1 : ConLeche.Name.nodup rn1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem node_crest1 : ConLeche.nestCrest rshape.memberNames (rshape.lps.map .param) [] rholes
    (rn1.1.type.instantiateLevelParams rn1.1.levelParams (rshape.lps.map .param)) = some rcrest1 := by
  cbv
set_option maxRecDepth 100000 in
theorem node_infer1 : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel
    rcfg.ifuel (rcfg.ctx.hiAt 0) rcrest1 =
    some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero)
      (ConLeche.Level.succ ConLeche.Level.zero))) := by
  cbv
set_option maxRecDepth 100000 in
theorem cont1 : contPre rcfg [] [] rdom1 = some (rdom1, rus, rds1, rgrp) := by cbv
set_option maxRecDepth 100000 in
theorem fc1 : fieldConst rcfg [] rdom1 = none := by cbv
set_option maxRecDepth 100000 in
theorem pp1 : piPre rcfg [] rdom1 = none := by cbv
set_option maxRecDepth 100000 in
theorem hp1 : holePre rcfg 0 [] rdom1 = none := by cbv
set_option maxRecDepth 100000 in
theorem fhp1 : frameHolePre rcfg [] rdom1 = none := by cbv
set_option maxRecDepth 100000 in
theorem stack1 : ConLeche.nestWalkStack rcfg.ctx [] rds1 = [] := by cbv

theorem field_a1 : fieldP rcfg 8 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom1 = some (rk, rdom1, rN_a1 ++ rK_a1) := by
  rw [fieldP_cont_g rcfg 8 7 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom1 rdom1 rus rds1 rgrp
    fc1 pp1 hp1 fhp1 cont1, stack1, frame_eq_a1]
  rfl
theorem field_b1 : fieldP rcfg 9 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom1 = some (rk, rdom1, rN_b1 ++ rK_b1) := by
  rw [fieldP_cont_g rcfg 9 8 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom1 rdom1 rus rds1 rgrp
    fc1 pp1 hp1 fhp1 cont1, stack1, frame_eq_b1]
  rfl
theorem tele_a1 : teleP rcfg 9 1024 [] [] (rcfg.ctx.hiAt 0) rn1.2 0 rcrest1 =
    some ([rk], [rdom1], rtyA, (rN_a1 ++ rK_a1) ++ []) := by
  have h2 := teleP_zero_g rcfg 8 7 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rtyA
  exact teleP_succ_g rcfg 9 8 rn1.2 1024 (by decide) 0 (by decide) [] [] (rcfg.ctx.hiAt 0) 0 rdom1 rtyA rtyA
    (by cbv) rk rdom1 _ [] [] rtyA [] field_a1 h2
theorem tele_b1 : teleP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) rn1.2 0 rcrest1 =
    some ([rk], [rdom1], rtyA, (rN_b1 ++ rK_b1) ++ []) := by
  have h2 := teleP_zero_g rcfg 9 8 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rtyA
  exact teleP_succ_g rcfg 10 9 rn1.2 1024 (by decide) 0 (by decide) [] [] (rcfg.ctx.hiAt 0) 0 rdom1 rtyA rtyA
    (by cbv) rk rdom1 _ [] [] rtyA [] field_b1 h2

def rootRow1 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rn1.1 [rdom1] rtyA

set_option maxRecDepth 100000 in
theorem node_cond1 : (((List.range rn1.2).any fun i => [rk].getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [rdom1] (rcfg.ctx.hiAt 0) rtyA) 0 i) = false ∧
    ConLeche.nestResHead rtyA = true ∧
    (rtyA.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP (rcfg.ctx.hiAt 0)) = true) := by
  cbv

theorem node_a1 : ctorsP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rshape.memberNames rholes
    [rn1] = some (((rN_a1 ++ rK_a1) ++ []) ++ rootRow1 :: []) := by
  have h := ctorsP_one_g rcfg 10 8 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) []
    rshape.memberNames rholes rn1.1 rn1.2 _ _ [rk] [rdom1] rtyA ((rN_a1 ++ rK_a1) ++ [])
    node_nodup1 node_crest1 node_infer1 tele_a1 node_cond1
  exact h

set_option maxRecDepth 100000 in
theorem node_abs1 : absCtorB rcfg rn1 (ConLeche.closeTelescope [rdom1] (rcfg.ctx.hiAt 0) rtyA) = true := by
  cbv
set_option maxRecDepth 100000 in
theorem node_crest2_1 : ConLeche.nestCrest rcfg.ctx.names (rcfg.ctx.lps.map .param) rcfg.ctx.params rholes
    (rn1.1.type.instantiateLevelParams rn1.1.levelParams (rcfg.ctx.lps.map .param)) = some rcrest1 := by
  cbv
theorem node_b1 : rootTeleB rcfg 10 1024 rholes rn1 = some ((rN_b1 ++ rK_b1) ++ []) :=
  rootTeleB_of rcfg 10 1024 rholes rn1 rcrest1 [rk] [rdom1] rtyA _ node_crest2_1 tele_b1 node_abs1

set_option maxRecDepth 100000 in
theorem node_n2 : nselOf rshape [] rholes [rn2] = 1024 := by cbv
theorem node_arity2 : rn2.2 = 0 + 1 := by cbv
set_option maxRecDepth 100000 in
theorem node_nodup2 : ConLeche.Name.nodup rn2.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem node_crest2 : ConLeche.nestCrest rshape.memberNames (rshape.lps.map .param) [] rholes
    (rn2.1.type.instantiateLevelParams rn2.1.levelParams (rshape.lps.map .param)) = some rcrest2 := by
  cbv
set_option maxRecDepth 100000 in
theorem node_infer2 : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel
    rcfg.ifuel (rcfg.ctx.hiAt 0) rcrest2 =
    some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero)
      (ConLeche.Level.succ ConLeche.Level.zero))) := by
  cbv
set_option maxRecDepth 100000 in
theorem cont2 : contPre rcfg [] [] rdom2 = some (rdom2, rus, rds2, rgrp) := by cbv
set_option maxRecDepth 100000 in
theorem fc2 : fieldConst rcfg [] rdom2 = none := by cbv
set_option maxRecDepth 100000 in
theorem pp2 : piPre rcfg [] rdom2 = none := by cbv
set_option maxRecDepth 100000 in
theorem hp2 : holePre rcfg 0 [] rdom2 = none := by cbv
set_option maxRecDepth 100000 in
theorem fhp2 : frameHolePre rcfg [] rdom2 = none := by cbv
set_option maxRecDepth 100000 in
theorem stack2 : ConLeche.nestWalkStack rcfg.ctx [] rds2 = [] := by cbv

theorem field_a2 : fieldP rcfg 8 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom2 = some (rk, rdom2, rN_a2 ++ rK_a2) := by
  rw [fieldP_cont_g rcfg 8 7 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom2 rdom2 rus rds2 rgrp
    fc2 pp2 hp2 fhp2 cont2, stack2, frame_eq_a2]
  rfl
theorem field_b2 : fieldP rcfg 9 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom2 = some (rk, rdom2, rN_b2 ++ rK_b2) := by
  rw [fieldP_cont_g rcfg 9 8 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom2 rdom2 rus rds2 rgrp
    fc2 pp2 hp2 fhp2 cont2, stack2, frame_eq_b2]
  rfl
theorem tele_a2 : teleP rcfg 9 1024 [] [] (rcfg.ctx.hiAt 0) rn2.2 0 rcrest2 =
    some ([rk], [rdom2], rtyB, (rN_a2 ++ rK_a2) ++ []) := by
  have h2 := teleP_zero_g rcfg 8 7 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rtyB
  exact teleP_succ_g rcfg 9 8 rn2.2 1024 (by decide) 0 (by decide) [] [] (rcfg.ctx.hiAt 0) 0 rdom2 rtyB rtyB
    (by cbv) rk rdom2 _ [] [] rtyB [] field_a2 h2
theorem tele_b2 : teleP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) rn2.2 0 rcrest2 =
    some ([rk], [rdom2], rtyB, (rN_b2 ++ rK_b2) ++ []) := by
  have h2 := teleP_zero_g rcfg 9 8 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rtyB
  exact teleP_succ_g rcfg 10 9 rn2.2 1024 (by decide) 0 (by decide) [] [] (rcfg.ctx.hiAt 0) 0 rdom2 rtyB rtyB
    (by cbv) rk rdom2 _ [] [] rtyB [] field_b2 h2

def rootRow2 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rn2.1 [rdom2] rtyB

set_option maxRecDepth 100000 in
theorem node_cond2 : (((List.range rn2.2).any fun i => [rk].getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [rdom2] (rcfg.ctx.hiAt 0) rtyB) 0 i) = false ∧
    ConLeche.nestResHead rtyB = true ∧
    (rtyB.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP (rcfg.ctx.hiAt 0)) = true) := by
  cbv

theorem node_a2 : ctorsP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rshape.memberNames rholes
    [rn2] = some (((rN_a2 ++ rK_a2) ++ []) ++ rootRow2 :: []) := by
  have h := ctorsP_one_g rcfg 10 8 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) []
    rshape.memberNames rholes rn2.1 rn2.2 _ _ [rk] [rdom2] rtyB ((rN_a2 ++ rK_a2) ++ [])
    node_nodup2 node_crest2 node_infer2 tele_a2 node_cond2
  exact h

set_option maxRecDepth 100000 in
theorem node_abs2 : absCtorB rcfg rn2 (ConLeche.closeTelescope [rdom2] (rcfg.ctx.hiAt 0) rtyB) = true := by
  cbv
set_option maxRecDepth 100000 in
theorem node_crest2_2 : ConLeche.nestCrest rcfg.ctx.names (rcfg.ctx.lps.map .param) rcfg.ctx.params rholes
    (rn2.1.type.instantiateLevelParams rn2.1.levelParams (rcfg.ctx.lps.map .param)) = some rcrest2 := by
  cbv
theorem node_b2 : rootTeleB rcfg 10 1024 rholes rn2 = some ((rN_b2 ++ rK_b2) ++ []) :=
  rootTeleB_of rcfg 10 1024 rholes rn2 rcrest2 [rk] [rdom2] rtyB _ node_crest2_2 tele_b2 node_abs2

/-! ## The root frame -/

def rcv : ConLeche.ConstantVal := (rshape.formers.head?).getD default
set_option maxRecDepth 100000 in
theorem rcv_isSome : (rshape.formers.head?).isSome = true := by cbv
theorem rcv_eq : rshape.formers.head? = some rcv := eq_getD rcv_isSome
def rop : List ConLeche.Expr × ConLeche.Expr := (ConLeche.openPisAtFvars rshape.nP rcv.type 0).getD default
set_option maxRecDepth 100000 in
theorem rop_isSome : (ConLeche.openPisAtFvars rshape.nP rcv.type 0).isSome = true := by cbv
theorem rop_eq : ConLeche.openPisAtFvars rshape.nP rcv.type 0 = some (rop.1, rop.2) := eq_getD rop_isSome
set_option maxRecDepth 100000 in
theorem root_cond : rop.1 = [] ∧ ConLeche.nestHoles rcfg.ctx = some rholes ∧
    (rshape.memberCtors.all fun cs => cs.all fun x => ConLeche.nestUniformOk rcfg.ctx x.1) = true ∧
    (rshape.memberCtors.all fun cs => walkBoundB rshape [] rholes (nselOf rshape [] rholes cs) cs) = true := by
  refine ⟨by cbv, holes_eq, by cbv, by cbv⟩

@[irreducible] def rrootRows : List ConLeche.NestCtorNf :=
  ((((rN_a1 ++ rK_a1) ++ []) ++ rootRow1 :: []) ++ ((((rN_a2 ++ rK_a2) ++ []) ++ rootRow2 :: []) ++ [])) ++
    ((((rN_b1 ++ rK_b1) ++ []) ++ []) ++ ((((rN_b2 ++ rK_b2) ++ []) ++ []) ++ []))

theorem root_h4 : collect (fun cs => ctorsP rcfg 10 (nselOf rshape [] rholes cs) [] [] (rcfg.ctx.hiAt 0)
    (rshape.lps.map .param) [] rshape.memberNames rholes cs) rshape.memberCtors =
    some ((((rN_a1 ++ rK_a1) ++ []) ++ rootRow1 :: []) ++ ((((rN_a2 ++ rK_a2) ++ []) ++ rootRow2 :: []) ++ [])) := by
  rw [mc]
  refine collect_cons _ _ _ _ _ (by simp only [node_n1, node_a1]) ?_
  rw [collect_single]
  simp only [node_n2, node_a2, Option.map_some]

theorem inner_b1 : collect (rootTeleB rcfg 10 1024 rholes) [rn1] = some (((rN_b1 ++ rK_b1) ++ []) ++ []) := by
  rw [collect_single, node_b1]; simp only [Option.map_some]
theorem inner_b2 : collect (rootTeleB rcfg 10 1024 rholes) [rn2] = some (((rN_b2 ++ rK_b2) ++ []) ++ []) := by
  rw [collect_single, node_b2]; simp only [Option.map_some]

theorem root_h5 : collect (fun cs => collect (rootTeleB rcfg 10 1024 rholes) cs) rshape.memberCtors =
    some ((((rN_b1 ++ rK_b1) ++ []) ++ []) ++ ((((rN_b2 ++ rK_b2) ++ []) ++ []) ++ [])) := by
  rw [mc]
  refine collect_cons _ _ _ _ _ inner_b1 ?_
  rw [collect_single, inner_b2]
  simp only [Option.map_some]

theorem root_eq : rootCertB rcfg 10 1024 (nselOf rshape [] rholes) rshape [] rholes = some rrootRows := by
  have h := rootCertB_of rcfg 10 1024 (nselOf rshape [] rholes) rshape [] rholes rcv rop.1 rop.2 _ _ rcv_eq rop_eq
    root_cond root_h4 root_h5
  unfold rrootRows
  exact h

/-! ## The classes and the seeds -/

def rread : ConLeche.ClassRead :=
  (ConLeche.classRead rshape.nP (ConLeche.classNPcOf rshape (rfe)) rshape.recs).getD default
set_option maxRecDepth 100000 in
theorem read_isSome : (ConLeche.classRead rshape.nP (ConLeche.classNPcOf rshape (rfe))
    rshape.recs).isSome = true := by cbv
theorem read_eq : ConLeche.classRead rshape.nP (ConLeche.classNPcOf rshape (rfe))
    rshape.recs = some rread := eq_getD read_isSome

def rMs : List ConLeche.TargetMajor := (pubMajors (rfe) rshape [] rread).getD []
set_option maxRecDepth 100000 in
theorem majors_isSome : (pubMajors (rfe) rshape [] rread).isSome = true := by cbv
theorem majors_eq : pubMajors (rfe) rshape [] rread = some rMs := eq_getD majors_isSome

def rseed1 : ConLeche.NestKey × Nat := (⟨rcn, rus, rds1⟩, 1)
def rseed2 : ConLeche.NestKey × Nat := (⟨rcn, rus, rds2⟩, 1)
set_option maxRecDepth 100000 in
theorem seeds_eq : ConLeche.classSeeds rctx rholes rMs = [rseed1, rseed2] := by cbv

def rq1 : Nat × ConLeche.Expr := (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed1.1).getD default
set_option maxRecDepth 100000 in
theorem q_isSome1 : (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed1.1).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem seed_cond1 : rseed1.1.ds.length = rseed1.2 ∧
    1025 ≤ rseed1.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack := by cbv
set_option maxRecDepth 100000 in
theorem seed_grp1 : grpTypes rcfg.ctx (rcfg.ctx.hiAt 0) rseed1.1.lvls rseed1.1.ds
    (rseed1.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseed1.1.cname) = some rgrp := by cbv

theorem seed_eq1 : seedB rcfg 10 1025 rseed1 = some (rN_c1 ++ rK_c1) :=
  seedB_of rcfg 10 1025 rseed1 rq1 rgrp _ (eq_getD q_isSome1) seed_cond1 seed_grp1 frame_eq_c1

def rq2 : Nat × ConLeche.Expr := (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed2.1).getD default
set_option maxRecDepth 100000 in
theorem q_isSome2 : (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed2.1).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem seed_cond2 : rseed2.1.ds.length = rseed2.2 ∧
    1025 ≤ rseed2.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack := by cbv
set_option maxRecDepth 100000 in
theorem seed_grp2 : grpTypes rcfg.ctx (rcfg.ctx.hiAt 0) rseed2.1.lvls rseed2.1.ds
    (rseed2.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseed2.1.cname) = some rgrp := by cbv

theorem seed_eq2 : seedB rcfg 10 1025 rseed2 = some (rN_c2 ++ rK_c2) :=
  seedB_of rcfg 10 1025 rseed2 rq2 rgrp _ (eq_getD q_isSome2) seed_cond2 seed_grp2 frame_eq_c2

/-! ## The certificates -/

theorem find_agree : (ConLeche.mkFEnv renv).find? = rfe.find? :=
  VLean.FamilySoundness.NestedPublicFEnvCongr.mkFEnv_listView renv

theorem read_eq' : ConLeche.classRead rshape.nP (ConLeche.classNPcOf rshape (ConLeche.mkFEnv renv))
    rshape.recs = some rread := by
  rw [VLean.FamilySoundness.NestedPublicFEnvCongr.classNPcOf_congr rshape find_agree]
  exact read_eq

theorem majors_eq' : pubMajors (ConLeche.mkFEnv renv) rshape [] rread = some rMs := by
  rw [VLean.FamilySoundness.NestedPublicFEnvCongr.pubMajors_congr find_agree]
  exact majors_eq

/-- Head support at the former bundle: the inductive slots are `UserList` (slot `0`) and the members. -/
theorem formerHeads : HeadSupport rcfg.stage rcfg.view := by
  intro i ci hind _
  by_cases k : rcfg.stage.1.kind i = .axiomSlot ∨ rcfg.stage.1.kind i = .opaqueSlot
  · exact (VLean.FamilySoundness.NestedRose.userBefore_no_axiom
      (VLean.FamilySoundness.NestedInertBridge.kind_withTypes k)).elim
  replace hind := hind.resolve_right k
  rcases VLean.FamilySoundness.NestedStagedInert.isInd_formerStage hind with old | ⟨m, hm, hi⟩
  · rcases VLean.FamilySoundness.NestedInertBridge.isInd_published old with e | ⟨m, hm, hi⟩
    · have h : empty.2.isInd i = false := rfl
      rw [h] at e; exact absurd e (by decide)
    · have hm0 := List.mem_singleton.mp hm
      subst hm0
      have : i = 0 := hi.symm
      subst this
      exact ⟨1, _, 0, Or.inl TermAdmission.UserListElimination.typedFormer⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    refine ⟨0, m.former.type, 0, Or.inr ⟨⟨m.former, .former j, 0⟩, ?_, hi, rfl, rfl⟩⟩
    exact List.mem_map.mpr ⟨(m, j), List.mk_mem_zipIdx_iff_getElem?.mpr hj, rfl⟩

/-- **The root frame of the two-key witness**, over any row predicate its produced rows satisfy. -/
theorem rootCert_mut (P : ConLeche.NestCtorNf → Prop) (hr : ∀ r ∈ rrootRows, P r) :
    RootCertAt userBefore.1 rcfg.stage rcfg.ps rcfg.view P rshape rctx [] rholes :=
  rootCertB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
    formerHeads P root_eq hr

/-- **Both outside classes' seeds**, over any row predicate their produced rows satisfy. -/
theorem seedCert_mut (P : ConLeche.NestCtorNf → Prop) (hr1 : ∀ r ∈ rN_c1 ++ rK_c1, P r)
    (hr2 : ∀ r ∈ rN_c2 ++ rK_c2, P r) :
    ∀ s ∈ ConLeche.classSeeds rctx rholes rMs,
      SeedCertAt userBefore.1 rcfg.stage rcfg.ps rcfg.view P rctx s := by
  intro s hs
  rw [seeds_eq] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
      formerHeads P seed_eq1 hr1
  · have := List.mem_singleton.mp hs
    subst this
    exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
      formerHeads P seed_eq2 hr2

end VLean.FamilySoundness.NestedMutual
