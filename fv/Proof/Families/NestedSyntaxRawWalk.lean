import Proof.Families.NestedSyntaxBlock
import Proof.Families.NestedRoseRawSources
import Proof.Families.NestedPublicWalkSteps
import Proof.Families.NestedPublicFEnvCongr
import Proof.Families.NestedPublicRootProducer
import Proof.Families.NestedStagedInert
import Proof.Families.NestedInertBridge
import Proof.Families.NestedDecodeView
import Proof.Families.NestedRelaxedGate

/-!
# The root frame and the seed of the toy `Lean.Syntax` witness, produced finitely

The relaxed certificate's positivity walk of the public `Syntax` block at the former bundle: the root frame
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
namespace VLean.FamilySoundness.NestedSyntax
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

/-- The result sort of `Syntax`. -/
def rsort : ConLeche.Level := .succ .zero
def rshape : ConLeche.BlockShape := PublicCheck.shape block rsort
def renv : ConLeche.Env := roseSources.environment
def rctx : ConLeche.NestCtx := rshape.nestCtx [] renv.find?

/-- The former bundle's walk configuration: no literal slots, the former stage and view. -/
def rcfg : Cfg :=
  ⟨none, none, PublicCheck.formerStage userBefore block actualRoles, PublicCheck.formerView roseSources block,
    [], 24, 24, 8, rctx⟩

/-! ## The literals the walk meets -/

def rrose : ConLeche.Expr := ConLeche.Expr.fvar 0 (ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))
def rholes : List ConLeche.Expr := [rrose]
def rcn : ConLeche.Name := ConLeche.Name.num ConLeche.Name.anonymous 0
def rus : List ConLeche.Level := [ConLeche.Level.zero]
def rds : List ConLeche.Expr := [rrose]
def rgrp : List (ConLeche.Name × ConLeche.Expr) :=
  [(rcn, ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))]
def rdom : ConLeche.Expr := ConLeche.Expr.app (ConLeche.Expr.const rcn rus) rrose
def rcrestL : ConLeche.Expr := ConLeche.Expr.forallE rdom rrose
def rk : ConLeche.NestFieldKind := ConLeche.NestFieldKind.nested ((0 : Nat) != 0)

set_option maxRecDepth 100000 in
theorem holes_eq : ConLeche.nestHoles rctx = some rholes := by cbv

/-! ## The `UserList` frame -/

def fAct : List ConLeche.NestKey := ConLeche.grpKeys rus rds rgrp ++ []
def fProg : List ConLeche.NestHole :=
  (ConLeche.grpNews rus rds (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp).reverse ++ []
def fHi : Nat := rctx.hiAt ([] : List ConLeche.NestHole).length + rgrp.length
def fNames : List ConLeche.Name := rgrp.map (·.1)
def fHoles : List ConLeche.Expr :=
  ConLeche.grpHoles (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp

def rctors : List (ConLeche.ConstantVal × Nat) := (frameCtorsOf rctx (rctx.hiAt 0) rus rds rgrp).getD []
set_option maxRecDepth 100000 in
theorem rctors_some : (frameCtorsOf rctx (rctx.hiAt 0) rus rds rgrp).isSome = true := by cbv
theorem rctors_eq : frameCtorsOf rctx (rctx.hiAt 0) rus rds rgrp = some rctors := eq_getD rctors_some
set_option maxRecDepth 100000 in
theorem rctors_len : rctors.length = 2 := by cbv
def rc0 : ConLeche.ConstantVal × Nat := rctors.getD 0 default
def rc1 : ConLeche.ConstantVal × Nat := rctors.getD 1 default
theorem rctors_l : rctors = [rc0, rc1] := list2 _ rctors_len

set_option maxRecDepth 100000 in
theorem keys_ok : (rgrp.all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ([] : List ConLeche.NestHole).length) p.1 rus rds) = true := by
  cbv

-- The frame at gas 6 and fuel 1023.
set_option maxRecDepth 100000 in
theorem nil_some_a : (ctorsP rcfg 5 1023 fAct fProg fHi rus rds fNames fHoles [rc0]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_a : (ctorsP rcfg 4 1023 fAct fProg fHi rus rds fNames fHoles [rc1]).isSome = true := by cbv
@[irreducible] def rN_a : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 5 1023 fAct fProg fHi rus rds fNames fHoles [rc0]).getD []
@[irreducible] def rK_a : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 4 1023 fAct fProg fHi rus rds fNames fHoles [rc1]).getD []
theorem nil_eq_a : ctorsP rcfg 5 1023 fAct fProg fHi rus rds fNames fHoles [rc0] = some rN_a := by
  unfold rN_a; exact eq_getD nil_some_a
theorem cons_eq_a : ctorsP rcfg 4 1023 fAct fProg fHi rus rds fNames fHoles [rc1] = some rK_a := by
  unfold rK_a; exact eq_getD cons_some_a
theorem frame_eq_a : frameP rcfg 6 1023 [] [] rus rds rgrp = some (rN_a ++ rK_a) := by
  have h := frameP_step_g rcfg 6 5 1023 (by decide) [] [] rus rds rgrp rctors rctors_eq keys_ok
  have e1 := ctorsP_split_g rcfg 5 3 4 1023 (by decide) (by decide) fAct fProg fHi rus rds
    fNames fHoles rc0 [rc1]
  rw [nil_eq_a, cons_eq_a] at e1
  rw [h, rctors_l]
  exact e1

-- The frame at gas 8 and fuel 1023.
set_option maxRecDepth 100000 in
theorem nil_some_b : (ctorsP rcfg 7 1023 fAct fProg fHi rus rds fNames fHoles [rc0]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_b : (ctorsP rcfg 6 1023 fAct fProg fHi rus rds fNames fHoles [rc1]).isSome = true := by cbv
@[irreducible] def rN_b : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 7 1023 fAct fProg fHi rus rds fNames fHoles [rc0]).getD []
@[irreducible] def rK_b : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 6 1023 fAct fProg fHi rus rds fNames fHoles [rc1]).getD []
theorem nil_eq_b : ctorsP rcfg 7 1023 fAct fProg fHi rus rds fNames fHoles [rc0] = some rN_b := by
  unfold rN_b; exact eq_getD nil_some_b
theorem cons_eq_b : ctorsP rcfg 6 1023 fAct fProg fHi rus rds fNames fHoles [rc1] = some rK_b := by
  unfold rK_b; exact eq_getD cons_some_b
theorem frame_eq_b : frameP rcfg 8 1023 [] [] rus rds rgrp = some (rN_b ++ rK_b) := by
  have h := frameP_step_g rcfg 8 7 1023 (by decide) [] [] rus rds rgrp rctors rctors_eq keys_ok
  have e1 := ctorsP_split_g rcfg 7 5 6 1023 (by decide) (by decide) fAct fProg fHi rus rds
    fNames fHoles rc0 [rc1]
  rw [nil_eq_b, cons_eq_b] at e1
  rw [h, rctors_l]
  exact e1

-- The frame at gas 10 and fuel 1025.
set_option maxRecDepth 100000 in
theorem nil_some_c : (ctorsP rcfg 9 1025 fAct fProg fHi rus rds fNames fHoles [rc0]).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem cons_some_c : (ctorsP rcfg 8 1025 fAct fProg fHi rus rds fNames fHoles [rc1]).isSome = true := by cbv
@[irreducible] def rN_c : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 9 1025 fAct fProg fHi rus rds fNames fHoles [rc0]).getD []
@[irreducible] def rK_c : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 8 1025 fAct fProg fHi rus rds fNames fHoles [rc1]).getD []
theorem nil_eq_c : ctorsP rcfg 9 1025 fAct fProg fHi rus rds fNames fHoles [rc0] = some rN_c := by
  unfold rN_c; exact eq_getD nil_some_c
theorem cons_eq_c : ctorsP rcfg 8 1025 fAct fProg fHi rus rds fNames fHoles [rc1] = some rK_c := by
  unfold rK_c; exact eq_getD cons_some_c
theorem frame_eq_c : frameP rcfg 10 1025 [] [] rus rds rgrp = some (rN_c ++ rK_c) := by
  have h := frameP_step_g rcfg 10 9 1025 (by decide) [] [] rus rds rgrp rctors rctors_eq keys_ok
  have e1 := ctorsP_split_g rcfg 9 7 8 1025 (by decide) (by decide) fAct fProg fHi rus rds
    fNames fHoles rc0 [rc1]
  rw [nil_eq_c, cons_eq_c] at e1
  rw [h, rctors_l]
  exact e1

/-! ## The root's constructors `missing` and `node` -/

def rmiss : ConLeche.ConstantVal × Nat := (rshape.memberCtors.getD 0 default).getD 0 default
def rnode : ConLeche.ConstantVal × Nat := (rshape.memberCtors.getD 0 default).getD 1 default
set_option maxRecDepth 100000 in
theorem mc_len : rshape.memberCtors.length = 1 := by cbv
set_option maxRecDepth 100000 in
theorem mc_len1 : (rshape.memberCtors.getD 0 default).length = 2 := by cbv
theorem mc : rshape.memberCtors = [[rmiss, rnode]] :=
  (list1 _ mc_len).trans (congrArg (fun x => [x]) (list2 _ mc_len1))

set_option maxRecDepth 100000 in
theorem node_n : nselOf rshape [] rholes [rmiss, rnode] = 1024 := by cbv
set_option maxRecDepth 100000 in
theorem miss_arity : rmiss.2 = 0 := by cbv
theorem node_arity : rnode.2 = 0 + 1 := by cbv
set_option maxRecDepth 100000 in
theorem miss_nodup : ConLeche.Name.nodup rmiss.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem node_nodup : ConLeche.Name.nodup rnode.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem miss_crest : ConLeche.nestCrest rshape.memberNames (rshape.lps.map .param) [] rholes
    (rmiss.1.type.instantiateLevelParams rmiss.1.levelParams (rshape.lps.map .param)) = some rrose := by
  cbv
set_option maxRecDepth 100000 in
theorem node_crest : ConLeche.nestCrest rshape.memberNames (rshape.lps.map .param) [] rholes
    (rnode.1.type.instantiateLevelParams rnode.1.levelParams (rshape.lps.map .param)) = some rcrestL := by
  cbv
set_option maxRecDepth 100000 in
theorem miss_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel
    rcfg.ifuel (rcfg.ctx.hiAt 0) rrose = some (ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero)) := by
  cbv
set_option maxRecDepth 100000 in
theorem node_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel
    rcfg.ifuel (rcfg.ctx.hiAt 0) rcrestL =
    some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero)
      (ConLeche.Level.succ ConLeche.Level.zero))) := by
  cbv

set_option maxRecDepth 100000 in
theorem cont : contPre rcfg [] [] rdom = some (rdom, rus, rds, rgrp) := by cbv
set_option maxRecDepth 100000 in
theorem fc : fieldConst rcfg [] rdom = none := by cbv
set_option maxRecDepth 100000 in
theorem pp : piPre rcfg [] rdom = none := by cbv
set_option maxRecDepth 100000 in
theorem hp : holePre rcfg 0 [] rdom = none := by cbv
set_option maxRecDepth 100000 in
theorem fhp : frameHolePre rcfg [] rdom = none := by cbv
set_option maxRecDepth 100000 in
theorem stack : ConLeche.nestWalkStack rcfg.ctx [] rds = [] := by cbv

theorem field_a : fieldP rcfg 7 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom = some (rk, rdom, rN_a ++ rK_a) := by
  rw [fieldP_cont_g rcfg 7 6 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom rdom rus rds rgrp
    fc pp hp fhp cont, stack, frame_eq_a]
  rfl
theorem field_b : fieldP rcfg 9 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom = some (rk, rdom, rN_b ++ rK_b) := by
  rw [fieldP_cont_g rcfg 9 8 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdom rdom rus rds rgrp
    fc pp hp fhp cont, stack, frame_eq_b]
  rfl
theorem tele_a : teleP rcfg 8 1024 [] [] (rcfg.ctx.hiAt 0) rnode.2 0 rcrestL =
    some ([rk], [rdom], rrose, (rN_a ++ rK_a) ++ []) := by
  have h2 := teleP_zero_g rcfg 7 6 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rrose
  exact teleP_succ_g rcfg 8 7 rnode.2 1024 (by decide) 0 (by decide) [] [] (rcfg.ctx.hiAt 0) 0 rdom rrose rrose
    (by cbv) rk rdom _ [] [] rrose [] field_a h2
theorem tele_b : teleP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) rnode.2 0 rcrestL =
    some ([rk], [rdom], rrose, (rN_b ++ rK_b) ++ []) := by
  have h2 := teleP_zero_g rcfg 9 8 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rrose
  exact teleP_succ_g rcfg 10 9 rnode.2 1024 (by decide) 0 (by decide) [] [] (rcfg.ctx.hiAt 0) 0 rdom rrose rrose
    (by cbv) rk rdom _ [] [] rrose [] field_b h2
theorem tele_miss (G : Nat) (hG : G = (G - 1) + 1) :
    teleP rcfg G 1024 [] [] (rcfg.ctx.hiAt 0) rmiss.2 0 rrose = some ([], [], rrose, []) := by
  rw [miss_arity]
  exact teleP_zero_g rcfg G (G - 1) 1024 hG [] [] (rcfg.ctx.hiAt 0) 0 rrose

def missRow : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rmiss.1 [] rrose
def rootRow : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rnode.1 [rdom] rrose

set_option maxRecDepth 100000 in
theorem miss_cond : (((List.range rmiss.2).any fun i => ([] : List ConLeche.NestFieldKind).getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [] (rcfg.ctx.hiAt 0) rrose) 0 i) = false ∧
    ConLeche.nestResHead rrose = true ∧
    (rrose.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP (rcfg.ctx.hiAt 0)) = true) := by
  cbv
set_option maxRecDepth 100000 in
theorem node_cond : (((List.range rnode.2).any fun i => [rk].getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [rdom] (rcfg.ctx.hiAt 0) rrose) 0 i) = false ∧
    ConLeche.nestResHead rrose = true ∧
    (rrose.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP (rcfg.ctx.hiAt 0)) = true) := by
  cbv

theorem miss_a : ctorsP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rshape.memberNames rholes
    [rmiss] = some ([] ++ missRow :: []) := by
  have h := ctorsP_one_g rcfg 10 8 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) []
    rshape.memberNames rholes rmiss.1 rmiss.2 _ _ [] [] rrose [] miss_nodup miss_crest miss_infer
    (tele_miss 9 rfl) miss_cond
  exact h
theorem node_a : ctorsP rcfg 9 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rshape.memberNames rholes
    [rnode] = some (((rN_a ++ rK_a) ++ []) ++ rootRow :: []) := by
  have h := ctorsP_one_g rcfg 9 7 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) []
    rshape.memberNames rholes rnode.1 rnode.2 _ _ [rk] [rdom] rrose ((rN_a ++ rK_a) ++ [])
    node_nodup node_crest node_infer tele_a node_cond
  exact h
theorem ctors_a : ctorsP rcfg 10 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rshape.memberNames rholes
    [rmiss, rnode] = some (([] ++ missRow :: []) ++ (((rN_a ++ rK_a) ++ []) ++ rootRow :: [])) := by
  have e := ctorsP_split_g rcfg 10 8 9 1024 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0)
    (rshape.lps.map .param) [] rshape.memberNames rholes rmiss [rnode]
  rw [miss_a, node_a] at e
  exact e

set_option maxRecDepth 100000 in
theorem miss_abs : absCtorB rcfg rmiss (ConLeche.closeTelescope [] (rcfg.ctx.hiAt 0) rrose) = true := by cbv
set_option maxRecDepth 100000 in
theorem node_abs : absCtorB rcfg rnode (ConLeche.closeTelescope [rdom] (rcfg.ctx.hiAt 0) rrose) = true := by
  cbv
set_option maxRecDepth 100000 in
theorem miss_crest2 : ConLeche.nestCrest rcfg.ctx.names (rcfg.ctx.lps.map .param) rcfg.ctx.params rholes
    (rmiss.1.type.instantiateLevelParams rmiss.1.levelParams (rcfg.ctx.lps.map .param)) = some rrose := by
  cbv
set_option maxRecDepth 100000 in
theorem node_crest2 : ConLeche.nestCrest rcfg.ctx.names (rcfg.ctx.lps.map .param) rcfg.ctx.params rholes
    (rnode.1.type.instantiateLevelParams rnode.1.levelParams (rcfg.ctx.lps.map .param)) = some rcrestL := by
  cbv

theorem miss_b : rootTeleB rcfg 10 1024 rholes rmiss = some [] :=
  rootTeleB_of rcfg 10 1024 rholes rmiss rrose [] [] rrose _ miss_crest2 (tele_miss 10 rfl) miss_abs
theorem node_b : rootTeleB rcfg 10 1024 rholes rnode = some ((rN_b ++ rK_b) ++ []) :=
  rootTeleB_of rcfg 10 1024 rholes rnode rcrestL [rk] [rdom] rrose _ node_crest2 tele_b node_abs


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
  ((([] ++ missRow :: []) ++ (((rN_a ++ rK_a) ++ []) ++ rootRow :: [])) ++ []) ++
    (([] ++ (((rN_b ++ rK_b) ++ []) ++ [])) ++ [])

theorem root_h4 : collect (fun cs => ctorsP rcfg 10 (nselOf rshape [] rholes cs) [] [] (rcfg.ctx.hiAt 0)
    (rshape.lps.map .param) [] rshape.memberNames rholes cs) rshape.memberCtors =
    some ((([] ++ missRow :: []) ++ (((rN_a ++ rK_a) ++ []) ++ rootRow :: [])) ++ []) := by
  rw [mc, collect_single, node_n]
  simp only [ctors_a, Option.map_some]

theorem inner_b : collect (rootTeleB rcfg 10 1024 rholes) [rmiss, rnode] =
    some ([] ++ (((rN_b ++ rK_b) ++ []) ++ [])) :=
  collect_cons _ _ _ _ _ miss_b (by rw [collect_single, node_b]; simp only [Option.map_some])

theorem root_h5 : collect (fun cs => collect (rootTeleB rcfg 10 1024 rholes) cs) rshape.memberCtors =
    some (([] ++ (((rN_b ++ rK_b) ++ []) ++ [])) ++ []) := by
  rw [mc, collect_single, inner_b]
  simp only [Option.map_some]

theorem root_eq : rootCertB rcfg 10 1024 (nselOf rshape [] rholes) rshape [] rholes = some rrootRows := by
  have h := rootCertB_of rcfg 10 1024 (nselOf rshape [] rholes) rshape [] rholes rcv rop.1 rop.2 _ _ rcv_eq rop_eq
    root_cond root_h4 root_h5
  unfold rrootRows
  exact h

/-! ## The classes and the seed -/

def rfe : ConLeche.FEnv := VLean.FamilySoundness.NestedPublicFEnvCongr.listView renv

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

def rseed : ConLeche.NestKey × Nat := (⟨rcn, rus, rds⟩, 1)
set_option maxRecDepth 100000 in
theorem seeds_eq : ConLeche.classSeeds rctx rholes rMs = [rseed] := by cbv

def rq : Nat × ConLeche.Expr := (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed.1).getD default
set_option maxRecDepth 100000 in
theorem q_isSome : (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed.1).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem seed_cond : rseed.1.ds.length = rseed.2 ∧
    1025 ≤ rseed.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack := by cbv
set_option maxRecDepth 100000 in
theorem seed_grp : grpTypes rcfg.ctx (rcfg.ctx.hiAt 0) rseed.1.lvls rseed.1.ds
    (rseed.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseed.1.cname) = some rgrp := by cbv

theorem seed_eq : seedB rcfg 10 1025 rseed = some (rN_c ++ rK_c) :=
  seedB_of rcfg 10 1025 rseed rq rgrp _ (eq_getD q_isSome) seed_cond seed_grp frame_eq_c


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

/-- Head support at the former bundle: the inductive slots are `UserList` (slot `0`) and `Rose` (slot `4`). -/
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
  · have hm0 := List.mem_singleton.mp hm
    refine ⟨0, m.former.type, 0, Or.inr ⟨⟨m.former, .former 0, 0⟩, ?_, hi, rfl, rfl⟩⟩
    rw [hm0]; simp [Block.formers, block]

/-- **The root frame of the `Rose` witness**, over any row predicate its produced rows satisfy. -/
theorem rootCert_syn (P : ConLeche.NestCtorNf → Prop) (hr : ∀ r ∈ rrootRows, P r) :
    RootCertAt userBefore.1 rcfg.stage rcfg.ps rcfg.view P rshape rctx [] rholes :=
  rootCertB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
    formerHeads P root_eq hr

/-- **Every outside class's seed**, over any row predicate the seeds' produced rows satisfy. -/
theorem seedCert_syn (P : ConLeche.NestCtorNf → Prop) (hr : ∀ r ∈ rN_c ++ rK_c, P r) :
    ∀ s ∈ ConLeche.classSeeds rctx rholes rMs,
      SeedCertAt userBefore.1 rcfg.stage rcfg.ps rcfg.view P rctx s := by
  intro s hs
  rw [seeds_eq] at hs
  have := List.mem_singleton.mp hs
  subst this
  exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
    formerHeads P seed_eq hr

end VLean.FamilySoundness.NestedSyntax
