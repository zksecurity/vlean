import Proof.Families.NestedThroughBoxBlock
import Proof.Families.NestedBoxSources
import Proof.Families.NestedPublicWalkSteps
import Proof.Families.NestedPublicFEnvCongr
import Proof.Families.NestedPublicRootProducer
import Proof.Families.NestedStagedInert
import Proof.Families.NestedInertBridge
import Proof.Families.NestedDecodeView
import Proof.Families.NestedRelaxedGate

/-!
# The root frame and the seed of the block nested through the prior nested `Box`, produced finitely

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
namespace VLean.FamilySoundness.NestedThroughBox
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.FamilySoundness.NestedBox (before2 hist2 sources2)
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

/-- The roles of the history `[nested Box, family UserList]`. -/
def roles2 : Roles := Reserved.roles (canonical hist2)

def rsort : ConLeche.Level := .succ .zero
def rshape : ConLeche.BlockShape := PublicCheck.shape block rsort
def renv : ConLeche.Env := sources2.environment
def rparams : List ConLeche.Expr := []
def rctx : ConLeche.NestCtx := rshape.nestCtx rparams renv.find?

def rcfg : Cfg :=
  ⟨none, none, PublicCheck.formerStage before2 block roles2, PublicCheck.formerView sources2 block,
    [], 32, 32, 8, rctx⟩

/-! ## The literals the walk meets -/

def sort1 : ConLeche.Expr := ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero)
def fv (i : Nat) : ConLeche.Expr := ConLeche.Expr.fvar i sort1
def rX : ConLeche.Expr := fv 0
def rH1 : ConLeche.Expr := fv 1
def rH2 : ConLeche.Expr := fv 2
def nmBox : ConLeche.Name := ConLeche.Name.num ConLeche.Name.anonymous 4
def nmUL : ConLeche.Name := ConLeche.Name.num ConLeche.Name.anonymous 0
def ULC : ConLeche.Expr := ConLeche.Expr.const nmUL [ConLeche.Level.zero]
def BoxC : ConLeche.Expr := ConLeche.Expr.const nmBox []
def UL (x : ConLeche.Expr) : ConLeche.Expr := ConLeche.Expr.app ULC x
def BoxX : ConLeche.Expr := ConLeche.Expr.app BoxC rX
def usB : List ConLeche.Level := []
def usU : List ConLeche.Level := [ConLeche.Level.zero]
def dsX : List ConLeche.Expr := [rX]
def dsH1 : List ConLeche.Expr := [rH1]
def dsBX : List ConLeche.Expr := [BoxX]
def grpB : List (ConLeche.Name × ConLeche.Expr) := [(nmBox, sort1)]
def grpU : List (ConLeche.Name × ConLeche.Expr) := [(nmUL, sort1)]
def rk : ConLeche.NestFieldKind := ConLeche.NestFieldKind.nested ((0 : Nat) != 0)
def rholes : List ConLeche.Expr := [rX]

set_option maxRecDepth 100000 in
theorem holes_eq : ConLeche.nestHoles rctx = some rholes := by cbv

def rfe : ConLeche.FEnv := VLean.FamilySoundness.NestedPublicFEnvCongr.listView renv

def root_act : List ConLeche.NestKey := []
def root_prog : List ConLeche.NestHole := []
def root_hi : Nat := 1
def root_names : List ConLeche.Name := rshape.memberNames
def root_holes : List ConLeche.Expr := rholes
def root_us : List ConLeche.Level := rshape.lps.map .param
def rn1 : ConLeche.ConstantVal × Nat := (rshape.memberCtors.getD 0 default).getD 0 default
def root_c0 : ConLeche.ConstantVal × Nat := rn1
def FA_act : List ConLeche.NestKey := ConLeche.grpKeys usB dsX grpB ++ root_act
def FA_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usB dsX (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) grpB).reverse ++ (ConLeche.nestWalkStack rcfg.ctx root_prog dsX)
def FA_hi : Nat := 2
set_option maxRecDepth 100000 in
theorem FA_hi_eq : FA_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length + (grpB).length := by
  unfold FA_hi; cbv
def FA_names : List ConLeche.Name := (grpB).map (·.1)
def FA_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) grpB
def FA_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) usB dsX grpB).getD []
set_option maxRecDepth 100000 in
theorem FA_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) usB dsX grpB).isSome = true := by cbv
theorem FA_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) usB dsX grpB = some FA_ctors :=
  eq_getD FA_ctors_some
set_option maxRecDepth 100000 in
theorem FA_ctors_len : FA_ctors.length = 2 := by cbv
def FA_c0 : ConLeche.ConstantVal × Nat := FA_ctors.getD 0 default
def FA_c1 : ConLeche.ConstantVal × Nat := FA_ctors.getD 1 default
theorem FA_ctors_l : FA_ctors = [FA_c0, FA_c1] := list2 _ FA_ctors_len
set_option maxRecDepth 100000 in
theorem FA_keys : ((grpB).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) p.1 usB dsX) = true := by cbv

def FAi_act : List ConLeche.NestKey := ConLeche.grpKeys usU dsH1 grpU ++ FA_act
def FAi_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usU dsH1 (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length) grpU).reverse ++ (ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)
def FAi_hi : Nat := 3
set_option maxRecDepth 100000 in
theorem FAi_hi_eq : FAi_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length + (grpU).length := by
  unfold FAi_hi; cbv
def FAi_names : List ConLeche.Name := (grpU).map (·.1)
def FAi_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length) grpU
def FAi_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length) usU dsH1 grpU).getD []
set_option maxRecDepth 100000 in
theorem FAi_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length) usU dsH1 grpU).isSome = true := by cbv
theorem FAi_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length) usU dsH1 grpU = some FAi_ctors :=
  eq_getD FAi_ctors_some
set_option maxRecDepth 100000 in
theorem FAi_ctors_len : FAi_ctors.length = 2 := by cbv
def FAi_c0 : ConLeche.ConstantVal × Nat := FAi_ctors.getD 0 default
def FAi_c1 : ConLeche.ConstantVal × Nat := FAi_ctors.getD 1 default
theorem FAi_ctors_l : FAi_ctors = [FAi_c0, FAi_c1] := list2 _ FAi_ctors_len
set_option maxRecDepth 100000 in
theorem FAi_keys : ((grpU).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1)).length) p.1 usU dsH1) = true := by cbv

set_option maxRecDepth 100000 in
theorem FAi_s0_some : (ctorsP rcfg 7 1022 FAi_act FAi_prog FAi_hi usU dsH1 FAi_names FAi_holes [FAi_c0]).isSome = true := by cbv
@[irreducible] def FAi_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 7 1022 FAi_act FAi_prog FAi_hi usU dsH1 FAi_names FAi_holes [FAi_c0]).getD []
theorem FAi_e0 : ctorsP rcfg 7 1022 FAi_act FAi_prog FAi_hi usU dsH1 FAi_names FAi_holes [FAi_c0] = some FAi_R0 := by
  unfold FAi_R0; exact eq_getD FAi_s0_some

set_option maxRecDepth 100000 in
theorem FAi_s1_some : (ctorsP rcfg 6 1022 FAi_act FAi_prog FAi_hi usU dsH1 FAi_names FAi_holes [FAi_c1]).isSome = true := by cbv
@[irreducible] def FAi_R1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 6 1022 FAi_act FAi_prog FAi_hi usU dsH1 FAi_names FAi_holes [FAi_c1]).getD []
theorem FAi_e1 : ctorsP rcfg 6 1022 FAi_act FAi_prog FAi_hi usU dsH1 FAi_names FAi_holes [FAi_c1] = some FAi_R1 := by
  unfold FAi_R1; exact eq_getD FAi_s1_some

theorem FAi_frame : frameP rcfg 8 1022 FA_act (ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1) usU dsH1 grpU = some (FAi_R0 ++ FAi_R1) :=
  frameP_two rcfg 8 7 5 6 1022 (by decide) (by decide) (by decide) FA_act (ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1) usU dsH1 grpU
    FAi_ctors FAi_c0 FAi_c1 _ _ FAi_hi FAi_hi_eq FAi_ctors_eq FAi_ctors_l FAi_keys FAi_e0 FAi_e1

set_option maxRecDepth 100000 in
theorem FA_s0_some : (ctorsP rcfg 12 1023 FA_act FA_prog FA_hi usB dsX FA_names FA_holes [FA_c0]).isSome = true := by cbv
@[irreducible] def FA_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 12 1023 FA_act FA_prog FA_hi usB dsX FA_names FA_holes [FA_c0]).getD []
theorem FA_e0 : ctorsP rcfg 12 1023 FA_act FA_prog FA_hi usB dsX FA_names FA_holes [FA_c0] = some FA_R0 := by
  unfold FA_R0; exact eq_getD FA_s0_some

set_option maxRecDepth 100000 in
theorem FA_n1_cont : contPre rcfg FA_act FA_prog (UL rH1) = some ((UL rH1), usU, dsH1, grpU) := by cbv
set_option maxRecDepth 100000 in
theorem FA_n1_fc : fieldConst rcfg FA_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FA_n1_pp : piPre rcfg FA_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FA_n1_hp : holePre rcfg 0 FA_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FA_n1_fhp : frameHolePre rcfg FA_prog (UL rH1) = none := by cbv
theorem FA_n1_field : fieldP rcfg 9 1023 FA_act FA_prog (FA_hi + 0) 0 (UL rH1) =
    some (rk, (UL rH1), (FAi_R0 ++ FAi_R1)) := by
  have hf := fieldP_cont_g rcfg 9 8 1023 1022 (by decide) (by decide) FA_act FA_prog (FA_hi + 0) 0 (UL rH1) (UL rH1)
    usU dsH1 grpU FA_n1_fc FA_n1_pp FA_n1_hp FA_n1_fhp FA_n1_cont
  have hc : frameP rcfg 8 1022 FA_act (ConLeche.nestWalkStack rcfg.ctx FA_prog dsH1) usU dsH1 grpU =
      some (FAi_R0 ++ FAi_R1) := FAi_frame
  rw [hf, hc]
  rfl
theorem FA_n1_tele : teleP rcfg 10 1023 FA_act FA_prog FA_hi FA_c1.2 0 (ConLeche.Expr.forallE (UL rH1) rH1) =
    some ([rk], [(UL rH1)], rH1, (FAi_R0 ++ FAi_R1) ++ []) := by
  have h2 := teleP_zero_g rcfg 9 8 1023 (by decide) FA_act FA_prog FA_hi (0 + 1) rH1
  exact teleP_succ_g rcfg 10 9 FA_c1.2 1023 (by decide) 0 (by cbv) FA_act FA_prog FA_hi 0 (UL rH1) rH1 rH1
    (by cbv) rk (UL rH1) _ [] [] rH1 [] FA_n1_field h2
set_option maxRecDepth 100000 in
theorem FA_n1_nodup : ConLeche.Name.nodup FA_c1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem FA_n1_crest : ConLeche.nestCrest FA_names usB dsX FA_holes
    (FA_c1.1.type.instantiateLevelParams FA_c1.1.levelParams usB) = some (ConLeche.Expr.forallE (UL rH1) rH1) := by cbv
set_option maxRecDepth 100000 in
theorem FA_n1_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel rcfg.ifuel
    FA_hi (ConLeche.Expr.forallE (UL rH1) rH1) = some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.succ ConLeche.Level.zero))) := by cbv
def FA_row1 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx FA_prog FA_hi usB dsX FA_c1.1 [(UL rH1)] rH1
set_option maxRecDepth 100000 in
theorem FA_n1_cond : (((List.range FA_c1.2).any fun j => [rk].getD j .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [(UL rH1)] FA_hi rH1) 0 j) = false ∧
    ConLeche.nestResHead rH1 = true ∧
    (rH1.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP FA_hi) = true) := by cbv
@[irreducible] def FA_R1 : List ConLeche.NestCtorNf := ((FAi_R0 ++ FAi_R1) ++ []) ++ FA_row1 :: []
theorem FA_e1 : ctorsP rcfg 11 1023 FA_act FA_prog FA_hi usB dsX FA_names FA_holes [FA_c1] =
    some FA_R1 := by
  unfold FA_R1
  exact ctorsP_one_g rcfg 11 9 1023 (by decide) FA_act FA_prog FA_hi usB dsX FA_names FA_holes
    FA_c1.1 FA_c1.2 _ _ [rk] [(UL rH1)] rH1 ((FAi_R0 ++ FAi_R1) ++ [])
    FA_n1_nodup FA_n1_crest FA_n1_infer FA_n1_tele FA_n1_cond

theorem FA_frame : frameP rcfg 13 1023 root_act (ConLeche.nestWalkStack rcfg.ctx root_prog dsX) usB dsX grpB = some (FA_R0 ++ FA_R1) :=
  frameP_two rcfg 13 12 10 11 1023 (by decide) (by decide) (by decide) root_act (ConLeche.nestWalkStack rcfg.ctx root_prog dsX) usB dsX grpB
    FA_ctors FA_c0 FA_c1 _ _ FA_hi FA_hi_eq FA_ctors_eq FA_ctors_l FA_keys FA_e0 FA_e1

def FB_act : List ConLeche.NestKey := ConLeche.grpKeys usB dsX grpB ++ root_act
def FB_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usB dsX (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) grpB).reverse ++ (ConLeche.nestWalkStack rcfg.ctx root_prog dsX)
def FB_hi : Nat := 2
set_option maxRecDepth 100000 in
theorem FB_hi_eq : FB_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length + (grpB).length := by
  unfold FB_hi; cbv
def FB_names : List ConLeche.Name := (grpB).map (·.1)
def FB_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) grpB
def FB_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) usB dsX grpB).getD []
set_option maxRecDepth 100000 in
theorem FB_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) usB dsX grpB).isSome = true := by cbv
theorem FB_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) usB dsX grpB = some FB_ctors :=
  eq_getD FB_ctors_some
set_option maxRecDepth 100000 in
theorem FB_ctors_len : FB_ctors.length = 2 := by cbv
def FB_c0 : ConLeche.ConstantVal × Nat := FB_ctors.getD 0 default
def FB_c1 : ConLeche.ConstantVal × Nat := FB_ctors.getD 1 default
theorem FB_ctors_l : FB_ctors = [FB_c0, FB_c1] := list2 _ FB_ctors_len
set_option maxRecDepth 100000 in
theorem FB_keys : ((grpB).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx root_prog dsX)).length) p.1 usB dsX) = true := by cbv

def FBi_act : List ConLeche.NestKey := ConLeche.grpKeys usU dsH1 grpU ++ FB_act
def FBi_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usU dsH1 (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length) grpU).reverse ++ (ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)
def FBi_hi : Nat := 3
set_option maxRecDepth 100000 in
theorem FBi_hi_eq : FBi_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length + (grpU).length := by
  unfold FBi_hi; cbv
def FBi_names : List ConLeche.Name := (grpU).map (·.1)
def FBi_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length) grpU
def FBi_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length) usU dsH1 grpU).getD []
set_option maxRecDepth 100000 in
theorem FBi_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length) usU dsH1 grpU).isSome = true := by cbv
theorem FBi_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length) usU dsH1 grpU = some FBi_ctors :=
  eq_getD FBi_ctors_some
set_option maxRecDepth 100000 in
theorem FBi_ctors_len : FBi_ctors.length = 2 := by cbv
def FBi_c0 : ConLeche.ConstantVal × Nat := FBi_ctors.getD 0 default
def FBi_c1 : ConLeche.ConstantVal × Nat := FBi_ctors.getD 1 default
theorem FBi_ctors_l : FBi_ctors = [FBi_c0, FBi_c1] := list2 _ FBi_ctors_len
set_option maxRecDepth 100000 in
theorem FBi_keys : ((grpU).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1)).length) p.1 usU dsH1) = true := by cbv

set_option maxRecDepth 100000 in
theorem FBi_s0_some : (ctorsP rcfg 8 1022 FBi_act FBi_prog FBi_hi usU dsH1 FBi_names FBi_holes [FBi_c0]).isSome = true := by cbv
@[irreducible] def FBi_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 8 1022 FBi_act FBi_prog FBi_hi usU dsH1 FBi_names FBi_holes [FBi_c0]).getD []
theorem FBi_e0 : ctorsP rcfg 8 1022 FBi_act FBi_prog FBi_hi usU dsH1 FBi_names FBi_holes [FBi_c0] = some FBi_R0 := by
  unfold FBi_R0; exact eq_getD FBi_s0_some

set_option maxRecDepth 100000 in
theorem FBi_s1_some : (ctorsP rcfg 7 1022 FBi_act FBi_prog FBi_hi usU dsH1 FBi_names FBi_holes [FBi_c1]).isSome = true := by cbv
@[irreducible] def FBi_R1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 7 1022 FBi_act FBi_prog FBi_hi usU dsH1 FBi_names FBi_holes [FBi_c1]).getD []
theorem FBi_e1 : ctorsP rcfg 7 1022 FBi_act FBi_prog FBi_hi usU dsH1 FBi_names FBi_holes [FBi_c1] = some FBi_R1 := by
  unfold FBi_R1; exact eq_getD FBi_s1_some

theorem FBi_frame : frameP rcfg 9 1022 FB_act (ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1) usU dsH1 grpU = some (FBi_R0 ++ FBi_R1) :=
  frameP_two rcfg 9 8 6 7 1022 (by decide) (by decide) (by decide) FB_act (ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1) usU dsH1 grpU
    FBi_ctors FBi_c0 FBi_c1 _ _ FBi_hi FBi_hi_eq FBi_ctors_eq FBi_ctors_l FBi_keys FBi_e0 FBi_e1

set_option maxRecDepth 100000 in
theorem FB_s0_some : (ctorsP rcfg 13 1023 FB_act FB_prog FB_hi usB dsX FB_names FB_holes [FB_c0]).isSome = true := by cbv
@[irreducible] def FB_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 13 1023 FB_act FB_prog FB_hi usB dsX FB_names FB_holes [FB_c0]).getD []
theorem FB_e0 : ctorsP rcfg 13 1023 FB_act FB_prog FB_hi usB dsX FB_names FB_holes [FB_c0] = some FB_R0 := by
  unfold FB_R0; exact eq_getD FB_s0_some

set_option maxRecDepth 100000 in
theorem FB_n1_cont : contPre rcfg FB_act FB_prog (UL rH1) = some ((UL rH1), usU, dsH1, grpU) := by cbv
set_option maxRecDepth 100000 in
theorem FB_n1_fc : fieldConst rcfg FB_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FB_n1_pp : piPre rcfg FB_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FB_n1_hp : holePre rcfg 0 FB_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FB_n1_fhp : frameHolePre rcfg FB_prog (UL rH1) = none := by cbv
theorem FB_n1_field : fieldP rcfg 10 1023 FB_act FB_prog (FB_hi + 0) 0 (UL rH1) =
    some (rk, (UL rH1), (FBi_R0 ++ FBi_R1)) := by
  have hf := fieldP_cont_g rcfg 10 9 1023 1022 (by decide) (by decide) FB_act FB_prog (FB_hi + 0) 0 (UL rH1) (UL rH1)
    usU dsH1 grpU FB_n1_fc FB_n1_pp FB_n1_hp FB_n1_fhp FB_n1_cont
  have hc : frameP rcfg 9 1022 FB_act (ConLeche.nestWalkStack rcfg.ctx FB_prog dsH1) usU dsH1 grpU =
      some (FBi_R0 ++ FBi_R1) := FBi_frame
  rw [hf, hc]
  rfl
theorem FB_n1_tele : teleP rcfg 11 1023 FB_act FB_prog FB_hi FB_c1.2 0 (ConLeche.Expr.forallE (UL rH1) rH1) =
    some ([rk], [(UL rH1)], rH1, (FBi_R0 ++ FBi_R1) ++ []) := by
  have h2 := teleP_zero_g rcfg 10 9 1023 (by decide) FB_act FB_prog FB_hi (0 + 1) rH1
  exact teleP_succ_g rcfg 11 10 FB_c1.2 1023 (by decide) 0 (by cbv) FB_act FB_prog FB_hi 0 (UL rH1) rH1 rH1
    (by cbv) rk (UL rH1) _ [] [] rH1 [] FB_n1_field h2
set_option maxRecDepth 100000 in
theorem FB_n1_nodup : ConLeche.Name.nodup FB_c1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem FB_n1_crest : ConLeche.nestCrest FB_names usB dsX FB_holes
    (FB_c1.1.type.instantiateLevelParams FB_c1.1.levelParams usB) = some (ConLeche.Expr.forallE (UL rH1) rH1) := by cbv
set_option maxRecDepth 100000 in
theorem FB_n1_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel rcfg.ifuel
    FB_hi (ConLeche.Expr.forallE (UL rH1) rH1) = some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.succ ConLeche.Level.zero))) := by cbv
def FB_row1 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx FB_prog FB_hi usB dsX FB_c1.1 [(UL rH1)] rH1
set_option maxRecDepth 100000 in
theorem FB_n1_cond : (((List.range FB_c1.2).any fun j => [rk].getD j .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [(UL rH1)] FB_hi rH1) 0 j) = false ∧
    ConLeche.nestResHead rH1 = true ∧
    (rH1.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP FB_hi) = true) := by cbv
@[irreducible] def FB_R1 : List ConLeche.NestCtorNf := ((FBi_R0 ++ FBi_R1) ++ []) ++ FB_row1 :: []
theorem FB_e1 : ctorsP rcfg 12 1023 FB_act FB_prog FB_hi usB dsX FB_names FB_holes [FB_c1] =
    some FB_R1 := by
  unfold FB_R1
  exact ctorsP_one_g rcfg 12 10 1023 (by decide) FB_act FB_prog FB_hi usB dsX FB_names FB_holes
    FB_c1.1 FB_c1.2 _ _ [rk] [(UL rH1)] rH1 ((FBi_R0 ++ FBi_R1) ++ [])
    FB_n1_nodup FB_n1_crest FB_n1_infer FB_n1_tele FB_n1_cond

theorem FB_frame : frameP rcfg 14 1023 root_act (ConLeche.nestWalkStack rcfg.ctx root_prog dsX) usB dsX grpB = some (FB_R0 ++ FB_R1) :=
  frameP_two rcfg 14 13 11 12 1023 (by decide) (by decide) (by decide) root_act (ConLeche.nestWalkStack rcfg.ctx root_prog dsX) usB dsX grpB
    FB_ctors FB_c0 FB_c1 _ _ FB_hi FB_hi_eq FB_ctors_eq FB_ctors_l FB_keys FB_e0 FB_e1

def FS1_act : List ConLeche.NestKey := ConLeche.grpKeys usB dsX grpB ++ ([] : List ConLeche.NestKey)
def FS1_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usB dsX (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) grpB).reverse ++ ([] : List ConLeche.NestHole)
def FS1_hi : Nat := 2
set_option maxRecDepth 100000 in
theorem FS1_hi_eq : FS1_hi = rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length + (grpB).length := by
  unfold FS1_hi; cbv
def FS1_names : List ConLeche.Name := (grpB).map (·.1)
def FS1_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) grpB
def FS1_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) usB dsX grpB).getD []
set_option maxRecDepth 100000 in
theorem FS1_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) usB dsX grpB).isSome = true := by cbv
theorem FS1_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) usB dsX grpB = some FS1_ctors :=
  eq_getD FS1_ctors_some
set_option maxRecDepth 100000 in
theorem FS1_ctors_len : FS1_ctors.length = 2 := by cbv
def FS1_c0 : ConLeche.ConstantVal × Nat := FS1_ctors.getD 0 default
def FS1_c1 : ConLeche.ConstantVal × Nat := FS1_ctors.getD 1 default
theorem FS1_ctors_l : FS1_ctors = [FS1_c0, FS1_c1] := list2 _ FS1_ctors_len
set_option maxRecDepth 100000 in
theorem FS1_keys : ((grpB).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) p.1 usB dsX) = true := by cbv

def FS1i_act : List ConLeche.NestKey := ConLeche.grpKeys usU dsH1 grpU ++ FS1_act
def FS1i_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usU dsH1 (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length) grpU).reverse ++ (ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)
def FS1i_hi : Nat := 3
set_option maxRecDepth 100000 in
theorem FS1i_hi_eq : FS1i_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length + (grpU).length := by
  unfold FS1i_hi; cbv
def FS1i_names : List ConLeche.Name := (grpU).map (·.1)
def FS1i_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length) grpU
def FS1i_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length) usU dsH1 grpU).getD []
set_option maxRecDepth 100000 in
theorem FS1i_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length) usU dsH1 grpU).isSome = true := by cbv
theorem FS1i_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length) usU dsH1 grpU = some FS1i_ctors :=
  eq_getD FS1i_ctors_some
set_option maxRecDepth 100000 in
theorem FS1i_ctors_len : FS1i_ctors.length = 2 := by cbv
def FS1i_c0 : ConLeche.ConstantVal × Nat := FS1i_ctors.getD 0 default
def FS1i_c1 : ConLeche.ConstantVal × Nat := FS1i_ctors.getD 1 default
theorem FS1i_ctors_l : FS1i_ctors = [FS1i_c0, FS1i_c1] := list2 _ FS1i_ctors_len
set_option maxRecDepth 100000 in
theorem FS1i_keys : ((grpU).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1)).length) p.1 usU dsH1) = true := by cbv

set_option maxRecDepth 100000 in
theorem FS1i_s0_some : (ctorsP rcfg 10 1024 FS1i_act FS1i_prog FS1i_hi usU dsH1 FS1i_names FS1i_holes [FS1i_c0]).isSome = true := by cbv
@[irreducible] def FS1i_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 10 1024 FS1i_act FS1i_prog FS1i_hi usU dsH1 FS1i_names FS1i_holes [FS1i_c0]).getD []
theorem FS1i_e0 : ctorsP rcfg 10 1024 FS1i_act FS1i_prog FS1i_hi usU dsH1 FS1i_names FS1i_holes [FS1i_c0] = some FS1i_R0 := by
  unfold FS1i_R0; exact eq_getD FS1i_s0_some

set_option maxRecDepth 100000 in
theorem FS1i_s1_some : (ctorsP rcfg 9 1024 FS1i_act FS1i_prog FS1i_hi usU dsH1 FS1i_names FS1i_holes [FS1i_c1]).isSome = true := by cbv
@[irreducible] def FS1i_R1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 9 1024 FS1i_act FS1i_prog FS1i_hi usU dsH1 FS1i_names FS1i_holes [FS1i_c1]).getD []
theorem FS1i_e1 : ctorsP rcfg 9 1024 FS1i_act FS1i_prog FS1i_hi usU dsH1 FS1i_names FS1i_holes [FS1i_c1] = some FS1i_R1 := by
  unfold FS1i_R1; exact eq_getD FS1i_s1_some

theorem FS1i_frame : frameP rcfg 11 1024 FS1_act (ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1) usU dsH1 grpU = some (FS1i_R0 ++ FS1i_R1) :=
  frameP_two rcfg 11 10 8 9 1024 (by decide) (by decide) (by decide) FS1_act (ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1) usU dsH1 grpU
    FS1i_ctors FS1i_c0 FS1i_c1 _ _ FS1i_hi FS1i_hi_eq FS1i_ctors_eq FS1i_ctors_l FS1i_keys FS1i_e0 FS1i_e1

set_option maxRecDepth 100000 in
theorem FS1_s0_some : (ctorsP rcfg 15 1025 FS1_act FS1_prog FS1_hi usB dsX FS1_names FS1_holes [FS1_c0]).isSome = true := by cbv
@[irreducible] def FS1_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 15 1025 FS1_act FS1_prog FS1_hi usB dsX FS1_names FS1_holes [FS1_c0]).getD []
theorem FS1_e0 : ctorsP rcfg 15 1025 FS1_act FS1_prog FS1_hi usB dsX FS1_names FS1_holes [FS1_c0] = some FS1_R0 := by
  unfold FS1_R0; exact eq_getD FS1_s0_some

set_option maxRecDepth 100000 in
theorem FS1_n1_cont : contPre rcfg FS1_act FS1_prog (UL rH1) = some ((UL rH1), usU, dsH1, grpU) := by cbv
set_option maxRecDepth 100000 in
theorem FS1_n1_fc : fieldConst rcfg FS1_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FS1_n1_pp : piPre rcfg FS1_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FS1_n1_hp : holePre rcfg 0 FS1_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FS1_n1_fhp : frameHolePre rcfg FS1_prog (UL rH1) = none := by cbv
theorem FS1_n1_field : fieldP rcfg 12 1025 FS1_act FS1_prog (FS1_hi + 0) 0 (UL rH1) =
    some (rk, (UL rH1), (FS1i_R0 ++ FS1i_R1)) := by
  have hf := fieldP_cont_g rcfg 12 11 1025 1024 (by decide) (by decide) FS1_act FS1_prog (FS1_hi + 0) 0 (UL rH1) (UL rH1)
    usU dsH1 grpU FS1_n1_fc FS1_n1_pp FS1_n1_hp FS1_n1_fhp FS1_n1_cont
  have hc : frameP rcfg 11 1024 FS1_act (ConLeche.nestWalkStack rcfg.ctx FS1_prog dsH1) usU dsH1 grpU =
      some (FS1i_R0 ++ FS1i_R1) := FS1i_frame
  rw [hf, hc]
  rfl
theorem FS1_n1_tele : teleP rcfg 13 1025 FS1_act FS1_prog FS1_hi FS1_c1.2 0 (ConLeche.Expr.forallE (UL rH1) rH1) =
    some ([rk], [(UL rH1)], rH1, (FS1i_R0 ++ FS1i_R1) ++ []) := by
  have h2 := teleP_zero_g rcfg 12 11 1025 (by decide) FS1_act FS1_prog FS1_hi (0 + 1) rH1
  exact teleP_succ_g rcfg 13 12 FS1_c1.2 1025 (by decide) 0 (by cbv) FS1_act FS1_prog FS1_hi 0 (UL rH1) rH1 rH1
    (by cbv) rk (UL rH1) _ [] [] rH1 [] FS1_n1_field h2
set_option maxRecDepth 100000 in
theorem FS1_n1_nodup : ConLeche.Name.nodup FS1_c1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem FS1_n1_crest : ConLeche.nestCrest FS1_names usB dsX FS1_holes
    (FS1_c1.1.type.instantiateLevelParams FS1_c1.1.levelParams usB) = some (ConLeche.Expr.forallE (UL rH1) rH1) := by cbv
set_option maxRecDepth 100000 in
theorem FS1_n1_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel rcfg.ifuel
    FS1_hi (ConLeche.Expr.forallE (UL rH1) rH1) = some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.succ ConLeche.Level.zero))) := by cbv
def FS1_row1 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx FS1_prog FS1_hi usB dsX FS1_c1.1 [(UL rH1)] rH1
set_option maxRecDepth 100000 in
theorem FS1_n1_cond : (((List.range FS1_c1.2).any fun j => [rk].getD j .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [(UL rH1)] FS1_hi rH1) 0 j) = false ∧
    ConLeche.nestResHead rH1 = true ∧
    (rH1.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP FS1_hi) = true) := by cbv
@[irreducible] def FS1_R1 : List ConLeche.NestCtorNf := ((FS1i_R0 ++ FS1i_R1) ++ []) ++ FS1_row1 :: []
theorem FS1_e1 : ctorsP rcfg 14 1025 FS1_act FS1_prog FS1_hi usB dsX FS1_names FS1_holes [FS1_c1] =
    some FS1_R1 := by
  unfold FS1_R1
  exact ctorsP_one_g rcfg 14 12 1025 (by decide) FS1_act FS1_prog FS1_hi usB dsX FS1_names FS1_holes
    FS1_c1.1 FS1_c1.2 _ _ [rk] [(UL rH1)] rH1 ((FS1i_R0 ++ FS1i_R1) ++ [])
    FS1_n1_nodup FS1_n1_crest FS1_n1_infer FS1_n1_tele FS1_n1_cond

theorem FS1_frame : frameP rcfg 16 1025 ([] : List ConLeche.NestKey) ([] : List ConLeche.NestHole) usB dsX grpB = some (FS1_R0 ++ FS1_R1) :=
  frameP_two rcfg 16 15 13 14 1025 (by decide) (by decide) (by decide) ([] : List ConLeche.NestKey) ([] : List ConLeche.NestHole) usB dsX grpB
    FS1_ctors FS1_c0 FS1_c1 _ _ FS1_hi FS1_hi_eq FS1_ctors_eq FS1_ctors_l FS1_keys FS1_e0 FS1_e1

def FS2_act : List ConLeche.NestKey := ConLeche.grpKeys usU dsBX grpU ++ ([] : List ConLeche.NestKey)
def FS2_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usU dsBX (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) grpU).reverse ++ ([] : List ConLeche.NestHole)
def FS2_hi : Nat := 2
set_option maxRecDepth 100000 in
theorem FS2_hi_eq : FS2_hi = rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length + (grpU).length := by
  unfold FS2_hi; cbv
def FS2_names : List ConLeche.Name := (grpU).map (·.1)
def FS2_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) grpU
def FS2_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) usU dsBX grpU).getD []
set_option maxRecDepth 100000 in
theorem FS2_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) usU dsBX grpU).isSome = true := by cbv
theorem FS2_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) usU dsBX grpU = some FS2_ctors :=
  eq_getD FS2_ctors_some
set_option maxRecDepth 100000 in
theorem FS2_ctors_len : FS2_ctors.length = 2 := by cbv
def FS2_c0 : ConLeche.ConstantVal × Nat := FS2_ctors.getD 0 default
def FS2_c1 : ConLeche.ConstantVal × Nat := FS2_ctors.getD 1 default
theorem FS2_ctors_l : FS2_ctors = [FS2_c0, FS2_c1] := list2 _ FS2_ctors_len
set_option maxRecDepth 100000 in
theorem FS2_keys : ((grpU).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt (([] : List ConLeche.NestHole)).length) p.1 usU dsBX) = true := by cbv

def FS2c_act : List ConLeche.NestKey := ConLeche.grpKeys usB dsX grpB ++ FS2_act
def FS2c_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usB dsX (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length) grpB).reverse ++ (ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)
def FS2c_hi : Nat := 2
set_option maxRecDepth 100000 in
theorem FS2c_hi_eq : FS2c_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length + (grpB).length := by
  unfold FS2c_hi; cbv
def FS2c_names : List ConLeche.Name := (grpB).map (·.1)
def FS2c_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length) grpB
def FS2c_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length) usB dsX grpB).getD []
set_option maxRecDepth 100000 in
theorem FS2c_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length) usB dsX grpB).isSome = true := by cbv
theorem FS2c_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length) usB dsX grpB = some FS2c_ctors :=
  eq_getD FS2c_ctors_some
set_option maxRecDepth 100000 in
theorem FS2c_ctors_len : FS2c_ctors.length = 2 := by cbv
def FS2c_c0 : ConLeche.ConstantVal × Nat := FS2c_ctors.getD 0 default
def FS2c_c1 : ConLeche.ConstantVal × Nat := FS2c_ctors.getD 1 default
theorem FS2c_ctors_l : FS2c_ctors = [FS2c_c0, FS2c_c1] := list2 _ FS2c_ctors_len
set_option maxRecDepth 100000 in
theorem FS2c_keys : ((grpB).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX)).length) p.1 usB dsX) = true := by cbv

def FS2ci_act : List ConLeche.NestKey := ConLeche.grpKeys usU dsH1 grpU ++ FS2c_act
def FS2ci_prog : List ConLeche.NestHole :=
  (ConLeche.grpNews usU dsH1 (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length) grpU).reverse ++ (ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)
def FS2ci_hi : Nat := 3
set_option maxRecDepth 100000 in
theorem FS2ci_hi_eq : FS2ci_hi = rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length + (grpU).length := by
  unfold FS2ci_hi; cbv
def FS2ci_names : List ConLeche.Name := (grpU).map (·.1)
def FS2ci_holes : List ConLeche.Expr := ConLeche.grpHoles (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length) grpU
def FS2ci_ctors : List (ConLeche.ConstantVal × Nat) :=
  (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length) usU dsH1 grpU).getD []
set_option maxRecDepth 100000 in
theorem FS2ci_ctors_some : (frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length) usU dsH1 grpU).isSome = true := by cbv
theorem FS2ci_ctors_eq : frameCtorsOf rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length) usU dsH1 grpU = some FS2ci_ctors :=
  eq_getD FS2ci_ctors_some
set_option maxRecDepth 100000 in
theorem FS2ci_ctors_len : FS2ci_ctors.length = 2 := by cbv
def FS2ci_c0 : ConLeche.ConstantVal × Nat := FS2ci_ctors.getD 0 default
def FS2ci_c1 : ConLeche.ConstantVal × Nat := FS2ci_ctors.getD 1 default
theorem FS2ci_ctors_l : FS2ci_ctors = [FS2ci_c0, FS2ci_c1] := list2 _ FS2ci_ctors_len
set_option maxRecDepth 100000 in
theorem FS2ci_keys : ((grpU).all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ((ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1)).length) p.1 usU dsH1) = true := by cbv

set_option maxRecDepth 100000 in
theorem FS2ci_s0_some : (ctorsP rcfg 5 1024 FS2ci_act FS2ci_prog FS2ci_hi usU dsH1 FS2ci_names FS2ci_holes [FS2ci_c0]).isSome = true := by cbv
@[irreducible] def FS2ci_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 5 1024 FS2ci_act FS2ci_prog FS2ci_hi usU dsH1 FS2ci_names FS2ci_holes [FS2ci_c0]).getD []
theorem FS2ci_e0 : ctorsP rcfg 5 1024 FS2ci_act FS2ci_prog FS2ci_hi usU dsH1 FS2ci_names FS2ci_holes [FS2ci_c0] = some FS2ci_R0 := by
  unfold FS2ci_R0; exact eq_getD FS2ci_s0_some

set_option maxRecDepth 100000 in
theorem FS2ci_s1_some : (ctorsP rcfg 4 1024 FS2ci_act FS2ci_prog FS2ci_hi usU dsH1 FS2ci_names FS2ci_holes [FS2ci_c1]).isSome = true := by cbv
@[irreducible] def FS2ci_R1 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 4 1024 FS2ci_act FS2ci_prog FS2ci_hi usU dsH1 FS2ci_names FS2ci_holes [FS2ci_c1]).getD []
theorem FS2ci_e1 : ctorsP rcfg 4 1024 FS2ci_act FS2ci_prog FS2ci_hi usU dsH1 FS2ci_names FS2ci_holes [FS2ci_c1] = some FS2ci_R1 := by
  unfold FS2ci_R1; exact eq_getD FS2ci_s1_some

theorem FS2ci_frame : frameP rcfg 6 1024 FS2c_act (ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1) usU dsH1 grpU = some (FS2ci_R0 ++ FS2ci_R1) :=
  frameP_two rcfg 6 5 3 4 1024 (by decide) (by decide) (by decide) FS2c_act (ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1) usU dsH1 grpU
    FS2ci_ctors FS2ci_c0 FS2ci_c1 _ _ FS2ci_hi FS2ci_hi_eq FS2ci_ctors_eq FS2ci_ctors_l FS2ci_keys FS2ci_e0 FS2ci_e1

set_option maxRecDepth 100000 in
theorem FS2c_s0_some : (ctorsP rcfg 10 1025 FS2c_act FS2c_prog FS2c_hi usB dsX FS2c_names FS2c_holes [FS2c_c0]).isSome = true := by cbv
@[irreducible] def FS2c_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 10 1025 FS2c_act FS2c_prog FS2c_hi usB dsX FS2c_names FS2c_holes [FS2c_c0]).getD []
theorem FS2c_e0 : ctorsP rcfg 10 1025 FS2c_act FS2c_prog FS2c_hi usB dsX FS2c_names FS2c_holes [FS2c_c0] = some FS2c_R0 := by
  unfold FS2c_R0; exact eq_getD FS2c_s0_some

set_option maxRecDepth 100000 in
theorem FS2c_n1_cont : contPre rcfg FS2c_act FS2c_prog (UL rH1) = some ((UL rH1), usU, dsH1, grpU) := by cbv
set_option maxRecDepth 100000 in
theorem FS2c_n1_fc : fieldConst rcfg FS2c_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2c_n1_pp : piPre rcfg FS2c_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2c_n1_hp : holePre rcfg 0 FS2c_prog (UL rH1) = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2c_n1_fhp : frameHolePre rcfg FS2c_prog (UL rH1) = none := by cbv
theorem FS2c_n1_field : fieldP rcfg 7 1025 FS2c_act FS2c_prog (FS2c_hi + 0) 0 (UL rH1) =
    some (rk, (UL rH1), (FS2ci_R0 ++ FS2ci_R1)) := by
  have hf := fieldP_cont_g rcfg 7 6 1025 1024 (by decide) (by decide) FS2c_act FS2c_prog (FS2c_hi + 0) 0 (UL rH1) (UL rH1)
    usU dsH1 grpU FS2c_n1_fc FS2c_n1_pp FS2c_n1_hp FS2c_n1_fhp FS2c_n1_cont
  have hc : frameP rcfg 6 1024 FS2c_act (ConLeche.nestWalkStack rcfg.ctx FS2c_prog dsH1) usU dsH1 grpU =
      some (FS2ci_R0 ++ FS2ci_R1) := FS2ci_frame
  rw [hf, hc]
  rfl
theorem FS2c_n1_tele : teleP rcfg 8 1025 FS2c_act FS2c_prog FS2c_hi FS2c_c1.2 0 (ConLeche.Expr.forallE (UL rH1) rH1) =
    some ([rk], [(UL rH1)], rH1, (FS2ci_R0 ++ FS2ci_R1) ++ []) := by
  have h2 := teleP_zero_g rcfg 7 6 1025 (by decide) FS2c_act FS2c_prog FS2c_hi (0 + 1) rH1
  exact teleP_succ_g rcfg 8 7 FS2c_c1.2 1025 (by decide) 0 (by cbv) FS2c_act FS2c_prog FS2c_hi 0 (UL rH1) rH1 rH1
    (by cbv) rk (UL rH1) _ [] [] rH1 [] FS2c_n1_field h2
set_option maxRecDepth 100000 in
theorem FS2c_n1_nodup : ConLeche.Name.nodup FS2c_c1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem FS2c_n1_crest : ConLeche.nestCrest FS2c_names usB dsX FS2c_holes
    (FS2c_c1.1.type.instantiateLevelParams FS2c_c1.1.levelParams usB) = some (ConLeche.Expr.forallE (UL rH1) rH1) := by cbv
set_option maxRecDepth 100000 in
theorem FS2c_n1_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel rcfg.ifuel
    FS2c_hi (ConLeche.Expr.forallE (UL rH1) rH1) = some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.succ ConLeche.Level.zero))) := by cbv
def FS2c_row1 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx FS2c_prog FS2c_hi usB dsX FS2c_c1.1 [(UL rH1)] rH1
set_option maxRecDepth 100000 in
theorem FS2c_n1_cond : (((List.range FS2c_c1.2).any fun j => [rk].getD j .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [(UL rH1)] FS2c_hi rH1) 0 j) = false ∧
    ConLeche.nestResHead rH1 = true ∧
    (rH1.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP FS2c_hi) = true) := by cbv
@[irreducible] def FS2c_R1 : List ConLeche.NestCtorNf := ((FS2ci_R0 ++ FS2ci_R1) ++ []) ++ FS2c_row1 :: []
theorem FS2c_e1 : ctorsP rcfg 9 1025 FS2c_act FS2c_prog FS2c_hi usB dsX FS2c_names FS2c_holes [FS2c_c1] =
    some FS2c_R1 := by
  unfold FS2c_R1
  exact ctorsP_one_g rcfg 9 7 1025 (by decide) FS2c_act FS2c_prog FS2c_hi usB dsX FS2c_names FS2c_holes
    FS2c_c1.1 FS2c_c1.2 _ _ [rk] [(UL rH1)] rH1 ((FS2ci_R0 ++ FS2ci_R1) ++ [])
    FS2c_n1_nodup FS2c_n1_crest FS2c_n1_infer FS2c_n1_tele FS2c_n1_cond

theorem FS2c_frame : frameP rcfg 11 1025 FS2_act (ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX) usB dsX grpB = some (FS2c_R0 ++ FS2c_R1) :=
  frameP_two rcfg 11 10 8 9 1025 (by decide) (by decide) (by decide) FS2_act (ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX) usB dsX grpB
    FS2c_ctors FS2c_c0 FS2c_c1 _ _ FS2c_hi FS2c_hi_eq FS2c_ctors_eq FS2c_ctors_l FS2c_keys FS2c_e0 FS2c_e1

set_option maxRecDepth 100000 in
theorem FS2_s0_some : (ctorsP rcfg 15 1026 FS2_act FS2_prog FS2_hi usU dsBX FS2_names FS2_holes [FS2_c0]).isSome = true := by cbv
@[irreducible] def FS2_R0 : List ConLeche.NestCtorNf :=
  (ctorsP rcfg 15 1026 FS2_act FS2_prog FS2_hi usU dsBX FS2_names FS2_holes [FS2_c0]).getD []
theorem FS2_e0 : ctorsP rcfg 15 1026 FS2_act FS2_prog FS2_hi usU dsBX FS2_names FS2_holes [FS2_c0] = some FS2_R0 := by
  unfold FS2_R0; exact eq_getD FS2_s0_some

set_option maxRecDepth 100000 in
theorem FS2_n1_cont : contPre rcfg FS2_act FS2_prog BoxX = some (BoxX, usB, dsX, grpB) := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_fc : fieldConst rcfg FS2_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_pp : piPre rcfg FS2_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_hp : holePre rcfg 0 FS2_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_fhp : frameHolePre rcfg FS2_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_tfc : fieldConst rcfg FS2_prog rH1 = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_tpp : piPre rcfg FS2_prog rH1 = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_thp : holePre rcfg 0 FS2_prog rH1 = none := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_tfhp : frameHolePre rcfg FS2_prog rH1 = some (ConLeche.NestFieldKind.inProgress, rH1) := by cbv
theorem FS2_n1_field : fieldP rcfg 12 1026 FS2_act FS2_prog (FS2_hi + 0) 0 BoxX =
    some (rk, BoxX, (FS2c_R0 ++ FS2c_R1)) := by
  have hf := fieldP_cont_g rcfg 12 11 1026 1025 (by decide) (by decide) FS2_act FS2_prog (FS2_hi + 0) 0 BoxX BoxX
    usB dsX grpB FS2_n1_fc FS2_n1_pp FS2_n1_hp FS2_n1_fhp FS2_n1_cont
  have hc : frameP rcfg 11 1025 FS2_act (ConLeche.nestWalkStack rcfg.ctx FS2_prog dsX) usB dsX grpB =
      some (FS2c_R0 ++ FS2c_R1) := FS2c_frame
  rw [hf, hc]
  rfl
theorem FS2_n1_tfield : fieldP rcfg 11 1026 FS2_act FS2_prog (FS2_hi + (0 + 1)) 0 rH1 =
    some (ConLeche.NestFieldKind.inProgress, rH1, []) :=
  fieldP_frameHole_g rcfg 11 10 1026 1025 (by decide) (by decide) FS2_act FS2_prog _ 0 rH1 rH1 _
    FS2_n1_tfc FS2_n1_tpp FS2_n1_thp FS2_n1_tfhp
theorem FS2_n1_tele : teleP rcfg 13 1026 FS2_act FS2_prog FS2_hi FS2_c1.2 0 (ConLeche.Expr.forallE BoxX (ConLeche.Expr.forallE rH1 rH1)) =
    some ([rk, ConLeche.NestFieldKind.inProgress], [BoxX, rH1], rH1, (FS2c_R0 ++ FS2c_R1) ++ ([] ++ [])) := by
  have h3 := teleP_zero_g rcfg 11 10 1026 (by decide) FS2_act FS2_prog FS2_hi (0 + 1 + 1) rH1
  have h2 : teleP rcfg 12 1026 FS2_act FS2_prog FS2_hi 1 (0 + 1) (ConLeche.Expr.forallE rH1 rH1) =
      some ([ConLeche.NestFieldKind.inProgress], [rH1], rH1, [] ++ []) :=
    teleP_succ_g rcfg 12 11 1 1026 (by decide) 0 (by decide) FS2_act FS2_prog FS2_hi (0 + 1) rH1 rH1 rH1
      (by cbv) ConLeche.NestFieldKind.inProgress rH1 [] [] [] rH1 [] FS2_n1_tfield h3
  exact teleP_succ_g rcfg 13 12 FS2_c1.2 1026 (by decide) 1 (by cbv) FS2_act FS2_prog FS2_hi 0 BoxX (ConLeche.Expr.forallE rH1 rH1) (ConLeche.Expr.forallE rH1 rH1)
    (by cbv) rk BoxX _ [ConLeche.NestFieldKind.inProgress] [rH1] rH1 ([] ++ []) FS2_n1_field h2
set_option maxRecDepth 100000 in
theorem FS2_n1_nodup : ConLeche.Name.nodup FS2_c1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_crest : ConLeche.nestCrest FS2_names usU dsBX FS2_holes
    (FS2_c1.1.type.instantiateLevelParams FS2_c1.1.levelParams usU) = some (ConLeche.Expr.forallE BoxX (ConLeche.Expr.forallE rH1 rH1)) := by cbv
set_option maxRecDepth 100000 in
theorem FS2_n1_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel rcfg.ifuel
    FS2_hi (ConLeche.Expr.forallE BoxX (ConLeche.Expr.forallE rH1 rH1)) = some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.succ ConLeche.Level.zero)))) := by cbv
def FS2_row1 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx FS2_prog FS2_hi usU dsBX FS2_c1.1 [BoxX, rH1] rH1
set_option maxRecDepth 100000 in
theorem FS2_n1_cond : (((List.range FS2_c1.2).any fun j => [rk, ConLeche.NestFieldKind.inProgress].getD j .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [BoxX, rH1] FS2_hi rH1) 0 j) = false ∧
    ConLeche.nestResHead rH1 = true ∧
    (rH1.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP FS2_hi) = true) := by cbv
@[irreducible] def FS2_R1 : List ConLeche.NestCtorNf := ((FS2c_R0 ++ FS2c_R1) ++ ([] ++ [])) ++ FS2_row1 :: []
theorem FS2_e1 : ctorsP rcfg 14 1026 FS2_act FS2_prog FS2_hi usU dsBX FS2_names FS2_holes [FS2_c1] =
    some FS2_R1 := by
  unfold FS2_R1
  exact ctorsP_one_g rcfg 14 12 1026 (by decide) FS2_act FS2_prog FS2_hi usU dsBX FS2_names FS2_holes
    FS2_c1.1 FS2_c1.2 _ _ [rk, ConLeche.NestFieldKind.inProgress] [BoxX, rH1] rH1 ((FS2c_R0 ++ FS2c_R1) ++ ([] ++ []))
    FS2_n1_nodup FS2_n1_crest FS2_n1_infer FS2_n1_tele FS2_n1_cond

theorem FS2_frame : frameP rcfg 16 1026 ([] : List ConLeche.NestKey) ([] : List ConLeche.NestHole) usU dsBX grpU = some (FS2_R0 ++ FS2_R1) :=
  frameP_two rcfg 16 15 13 14 1026 (by decide) (by decide) (by decide) ([] : List ConLeche.NestKey) ([] : List ConLeche.NestHole) usU dsBX grpU
    FS2_ctors FS2_c0 FS2_c1 _ _ FS2_hi FS2_hi_eq FS2_ctors_eq FS2_ctors_l FS2_keys FS2_e0 FS2_e1

/-! ## The root's constructor `X.mk` -/

set_option maxRecDepth 100000 in
theorem mc_len : rshape.memberCtors.length = 1 := by cbv
set_option maxRecDepth 100000 in
theorem mc_len1 : (rshape.memberCtors.getD 0 default).length = 1 := by cbv
theorem mc : rshape.memberCtors = [[rn1]] :=
  (list1 _ mc_len).trans (congrArg (fun x => [x]) (list1 _ mc_len1))
set_option maxRecDepth 100000 in
theorem node_n : nselOf rshape rparams rholes [rn1] = 1024 := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_cont : contPre rcfg root_act root_prog BoxX = some (BoxX, usB, dsX, grpB) := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_fc : fieldConst rcfg root_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_pp : piPre rcfg root_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_hp : holePre rcfg 0 root_prog BoxX = none := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_fhp : frameHolePre rcfg root_prog BoxX = none := by cbv
theorem root_n0_field : fieldP rcfg 14 1024 root_act root_prog (root_hi + 0) 0 BoxX =
    some (rk, BoxX, (FA_R0 ++ FA_R1)) := by
  have hf := fieldP_cont_g rcfg 14 13 1024 1023 (by decide) (by decide) root_act root_prog (root_hi + 0) 0 BoxX BoxX
    usB dsX grpB root_n0_fc root_n0_pp root_n0_hp root_n0_fhp root_n0_cont
  have hc : frameP rcfg 13 1023 root_act (ConLeche.nestWalkStack rcfg.ctx root_prog dsX) usB dsX grpB =
      some (FA_R0 ++ FA_R1) := FA_frame
  rw [hf, hc]
  rfl
theorem root_n0_tele : teleP rcfg 15 1024 root_act root_prog root_hi root_c0.2 0 (ConLeche.Expr.forallE BoxX rX) =
    some ([rk], [BoxX], rX, (FA_R0 ++ FA_R1) ++ []) := by
  have h2 := teleP_zero_g rcfg 14 13 1024 (by decide) root_act root_prog root_hi (0 + 1) rX
  exact teleP_succ_g rcfg 15 14 root_c0.2 1024 (by decide) 0 (by cbv) root_act root_prog root_hi 0 BoxX rX rX
    (by cbv) rk BoxX _ [] [] rX [] root_n0_field h2
set_option maxRecDepth 100000 in
theorem root_n0_nodup : ConLeche.Name.nodup root_c0.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_crest : ConLeche.nestCrest root_names root_us rparams root_holes
    (root_c0.1.type.instantiateLevelParams root_c0.1.levelParams root_us) = some (ConLeche.Expr.forallE BoxX rX) := by cbv
set_option maxRecDepth 100000 in
theorem root_n0_infer : inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel rcfg.ifuel
    root_hi (ConLeche.Expr.forallE BoxX rX) = some (ConLeche.Expr.sort (ConLeche.Level.imax (ConLeche.Level.succ ConLeche.Level.zero) (ConLeche.Level.succ ConLeche.Level.zero))) := by cbv
def root_row0 : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx root_prog root_hi root_us rparams root_c0.1 [BoxX] rX
set_option maxRecDepth 100000 in
theorem root_n0_cond : (((List.range root_c0.2).any fun j => [rk].getD j .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [BoxX] root_hi rX) 0 j) = false ∧
    ConLeche.nestResHead rX = true ∧
    (rX.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP root_hi) = true) := by cbv
@[irreducible] def root_R0 : List ConLeche.NestCtorNf := ((FA_R0 ++ FA_R1) ++ []) ++ root_row0 :: []
theorem root_e0 : ctorsP rcfg 16 1024 root_act root_prog root_hi root_us rparams root_names root_holes [root_c0] =
    some root_R0 := by
  unfold root_R0
  exact ctorsP_one_g rcfg 16 14 1024 (by decide) root_act root_prog root_hi root_us rparams root_names root_holes
    root_c0.1 root_c0.2 _ _ [rk] [BoxX] rX ((FA_R0 ++ FA_R1) ++ [])
    root_n0_nodup root_n0_crest root_n0_infer root_n0_tele root_n0_cond

set_option maxRecDepth 100000 in
theorem root_hi_eq : root_hi = rcfg.ctx.hiAt 0 := by unfold root_hi; cbv

theorem root_e0' : ctorsP rcfg 16 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) rparams rshape.memberNames rholes
    [rn1] = some root_R0 := by
  rw [← root_hi_eq]; exact root_e0

theorem rootB_field : fieldP rcfg 15 1024 root_act root_prog (root_hi + 0) 0 BoxX = some (rk, BoxX, FB_R0 ++ FB_R1) := by
  have hf := fieldP_cont_g rcfg 15 14 1024 1023 (by decide) (by decide) root_act root_prog (root_hi + 0) 0 BoxX BoxX
    usB dsX grpB root_n0_fc root_n0_pp root_n0_hp root_n0_fhp root_n0_cont
  have hc : frameP rcfg 14 1023 root_act (ConLeche.nestWalkStack rcfg.ctx root_prog dsX) usB dsX grpB =
      some (FB_R0 ++ FB_R1) := FB_frame
  rw [hf, hc]
  rfl
theorem rootB_tele : teleP rcfg 16 1024 [] [] root_hi rn1.2 0 (ConLeche.Expr.forallE BoxX rX) =
    some ([rk], [BoxX], rX, (FB_R0 ++ FB_R1) ++ []) := by
  have h2 := teleP_zero_g rcfg 15 14 1024 (by decide) [] [] root_hi (0 + 1) rX
  exact teleP_succ_g rcfg 16 15 rn1.2 1024 (by decide) 0 (by cbv) [] [] root_hi 0 BoxX rX rX
    (by cbv) rk BoxX _ [] [] rX [] rootB_field h2
set_option maxRecDepth 100000 in
theorem root_abs : absCtorB rcfg rn1 (ConLeche.closeTelescope [BoxX] (rcfg.ctx.hiAt 0) rX) = true := by cbv
set_option maxRecDepth 100000 in
theorem root_crest2 : ConLeche.nestCrest rcfg.ctx.names (rcfg.ctx.lps.map .param) rcfg.ctx.params rholes
    (rn1.1.type.instantiateLevelParams rn1.1.levelParams (rcfg.ctx.lps.map .param)) =
    some (ConLeche.Expr.forallE BoxX rX) := by cbv
theorem root_b : rootTeleB rcfg 16 1024 rholes rn1 = some ((FB_R0 ++ FB_R1) ++ []) :=
  rootTeleB_of rcfg 16 1024 rholes rn1 (ConLeche.Expr.forallE BoxX rX) [rk] [BoxX] rX _ root_crest2
    (by rw [← root_hi_eq]; exact rootB_tele) root_abs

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
theorem root_cond : rop.1 = rparams ∧ ConLeche.nestHoles rcfg.ctx = some rholes ∧
    (rshape.memberCtors.all fun cs => cs.all fun x => ConLeche.nestUniformOk rcfg.ctx x.1) = true ∧
    (rshape.memberCtors.all fun cs => walkBoundB rshape rparams rholes (nselOf rshape rparams rholes cs) cs) = true := by
  refine ⟨by cbv, holes_eq, by cbv, by cbv⟩

@[irreducible] def rrootRows : List ConLeche.NestCtorNf :=
  (root_R0 ++ []) ++ ((((FB_R0 ++ FB_R1) ++ []) ++ []) ++ [])

theorem root_h4 : collect (fun cs => ctorsP rcfg 16 (nselOf rshape rparams rholes cs) [] [] (rcfg.ctx.hiAt 0)
    (rshape.lps.map .param) rparams rshape.memberNames rholes cs) rshape.memberCtors = some (root_R0 ++ []) := by
  rw [mc, collect_single, node_n]
  simp only [root_e0', Option.map_some]

theorem root_h5 : collect (fun cs => collect (rootTeleB rcfg 16 1024 rholes) cs) rshape.memberCtors =
    some ((((FB_R0 ++ FB_R1) ++ []) ++ []) ++ []) := by
  rw [mc, collect_single, collect_single, root_b]
  simp only [Option.map_some]

theorem root_eq : rootCertB rcfg 16 1024 (nselOf rshape rparams rholes) rshape rparams rholes = some rrootRows := by
  have h := rootCertB_of rcfg 16 1024 (nselOf rshape rparams rholes) rshape rparams rholes rcv rop.1 rop.2 _ _ rcv_eq rop_eq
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

def rMs : List ConLeche.TargetMajor := (pubMajors (rfe) rshape rparams rread).getD []
set_option maxRecDepth 100000 in
theorem majors_isSome : (pubMajors (rfe) rshape rparams rread).isSome = true := by cbv
theorem majors_eq : pubMajors (rfe) rshape rparams rread = some rMs := eq_getD majors_isSome

def rseed1 : ConLeche.NestKey × Nat := (⟨nmBox, usB, dsX⟩, 1)
def rseed2 : ConLeche.NestKey × Nat := (⟨nmUL, usU, dsBX⟩, 1)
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
    (rseed1.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseed1.1.cname) = some grpB := by cbv
theorem seed_eq1 : seedB rcfg 16 1025 rseed1 = some (FS1_R0 ++ FS1_R1) :=
  seedB_of rcfg 16 1025 rseed1 rq1 grpB _ (eq_getD q_isSome1) seed_cond1 seed_grp1 FS1_frame

def rq2 : Nat × ConLeche.Expr := (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed2.1).getD default
set_option maxRecDepth 100000 in
theorem q_isSome2 : (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseed2.1).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem seed_cond2 : rseed2.1.ds.length = rseed2.2 ∧
    1026 ≤ rseed2.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack := by cbv
set_option maxRecDepth 100000 in
theorem seed_grp2 : grpTypes rcfg.ctx (rcfg.ctx.hiAt 0) rseed2.1.lvls rseed2.1.ds
    (rseed2.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseed2.1.cname) = some grpU := by cbv
theorem seed_eq2 : seedB rcfg 16 1026 rseed2 = some (FS2_R0 ++ FS2_R1) :=
  seedB_of rcfg 16 1026 rseed2 rq2 grpU _ (eq_getD q_isSome2) seed_cond2 seed_grp2 FS2_frame

/-! ## The certificates -/

theorem find_agree : (ConLeche.mkFEnv renv).find? = rfe.find? :=
  VLean.FamilySoundness.NestedPublicFEnvCongr.mkFEnv_listView renv

theorem read_eq' : ConLeche.classRead rshape.nP (ConLeche.classNPcOf rshape (ConLeche.mkFEnv renv))
    rshape.recs = some rread := by
  rw [VLean.FamilySoundness.NestedPublicFEnvCongr.classNPcOf_congr rshape find_agree]
  exact read_eq

theorem majors_eq' : pubMajors (ConLeche.mkFEnv renv) rshape rparams rread = some rMs := by
  rw [VLean.FamilySoundness.NestedPublicFEnvCongr.pubMajors_congr find_agree]
  exact majors_eq

/-- Head support at the former bundle. -/
theorem formerHeads : HeadSupport rcfg.stage rcfg.view := by
  intro i ci hind _
  by_cases k : rcfg.stage.1.kind i = .axiomSlot ∨ rcfg.stage.1.kind i = .opaqueSlot
  · exact (VLean.FamilySoundness.NestedRose.userBefore_no_axiom
      (VLean.FamilySoundness.NestedInertBridge.kind_nested
        (VLean.FamilySoundness.NestedInertBridge.kind_withTypes k))).elim
  replace hind := hind.resolve_right k
  rcases VLean.FamilySoundness.NestedStagedInert.isInd_formerStage hind with old | ⟨m, hm, hi⟩
  · -- an inductive slot of the preceding context: `UserList` or `Box`
    rcases VLean.FamilySoundness.NestedInertBridge.isInd_nested old with e | ⟨m, hm, hi⟩
    · rcases VLean.FamilySoundness.NestedInertBridge.isInd_published e with e0 | ⟨m, hm, hi⟩
      · have h : Core.Admission.empty.2.isInd i = false := rfl
        rw [h] at e0; exact absurd e0 (by decide)
      · have hm0 := List.mem_singleton.mp hm
        subst hm0
        have : i = 0 := hi.symm
        subst this
        exact ⟨1, _, 0, Or.inl (NestedBox.mono_type VLean.TermAdmission.UserListElimination.typedFormer)⟩
    · have hm0 := List.mem_singleton.mp hm
      subst hm0
      have : i = 4 := hi.symm
      subst this
      exact ⟨0, _, 0, Or.inl (Or.inl (Or.inr ⟨_, NestedBox.boxFormer_entry, rfl, rfl, rfl⟩))⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
    refine ⟨0, m.former.type, 0, Or.inr ⟨⟨m.former, .former j, 0⟩, ?_, hi, rfl, rfl⟩⟩
    exact List.mem_map.mpr ⟨(m, j), List.mk_mem_zipIdx_iff_getElem?.mpr hj, rfl⟩

theorem rootCert_thr (P : ConLeche.NestCtorNf → Prop) (hr : ∀ r ∈ rrootRows, P r) :
    RootCertAt before2.1 rcfg.stage rcfg.ps rcfg.view P rshape rctx rparams rholes :=
  rootCertB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
    formerHeads P root_eq hr

theorem seedCert_thr (P : ConLeche.NestCtorNf → Prop) (hr1 : ∀ r ∈ FS1_R0 ++ FS1_R1, P r)
    (hr2 : ∀ r ∈ FS2_R0 ++ FS2_R1, P r) :
    ∀ s ∈ ConLeche.classSeeds rctx rholes rMs,
      SeedCertAt before2.1 rcfg.stage rcfg.ps rcfg.view P rctx s := by
  intro s hs
  rw [seeds_eq] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
      formerHeads P seed_eq1 hr1
  · have := List.mem_singleton.mp hs
    subst this
    exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
      formerHeads P seed_eq2 hr2

end VLean.FamilySoundness.NestedThroughBox
