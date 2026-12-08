import Proof.Families.NestedLayersBlock
import Proof.Families.NestedRoseRawSources
import Proof.Families.NestedPublicWalkSteps
import Proof.Families.NestedPublicFEnvCongr
import Proof.Families.NestedPublicRootProducer
import Proof.Families.NestedStagedInert
import Proof.Families.NestedInertBridge
import Proof.Families.NestedDecodeView
import Proof.Families.NestedRelaxedGate

/-!
# The root frame and the seeds of the `Layers` witness, produced finitely

The relaxed certificate's positivity walk of the public `Layers` block at the former bundle: the root frame over
the single constructor `node : UserList (UserList Layers) → Layers`, whose field opens the frame of
`UserList (UserList Layers)`, and inside its `cons` the nested frame of `UserList Layers`; and the seeds of the two
outside classes. The certificates are *produced* (`rootCertB`, `seedB`) and composed by the step lemmas of
`NestedPublicWalkSteps`; the nested frame is a hypothesis of the outer `cons` step, so no term holds two frames.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLayers
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicRootProducer VLean.FamilySoundness.NestedPublicWalkProducer
  VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedPublicNormalCertificate
  VLean.FamilySoundness.NestedPublicStageCertificate VLean.FamilySoundness.NestedPublicWalkDecide
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedRelaxedGate
open VLean.FamilySoundness.NestedRose (roseSources userBefore actualRoles)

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

theorem list3 {α : Type} [Inhabited α] (L : List α) (h : L.length = 3) :
    L = [L.getD 0 default, L.getD 1 default, L.getD 2 default] := by
  match L, h with
  | [a, b, c], _ => rfl

theorem infer_sort {o : Option ConLeche.Expr} (h : (match o with | some (.sort _) => true | _ => false) = true) :
    ∃ u, o = some (.sort u) := by
  cases o with
  | none => simp at h
  | some e => cases e <;> simp at h ⊢

/-- The result sort of `Layers`. -/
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
def uL (e : ConLeche.Expr) : ConLeche.Expr := ConLeche.Expr.app (ConLeche.Expr.const rcn rus) e
/-- `UserList Layers` and `UserList (UserList Layers)` with the hole for `Layers`. -/
def rdomB : ConLeche.Expr := uL rrose
def rdomA : ConLeche.Expr := uL rdomB
def rdsA : List ConLeche.Expr := [rdomB]
def rdsB : List ConLeche.Expr := [rrose]
def rgrp : List (ConLeche.Name × ConLeche.Expr) :=
  [(rcn, ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))]
def rk : ConLeche.NestFieldKind := ConLeche.NestFieldKind.nested ((0 : Nat) != 0)

set_option maxRecDepth 100000 in
theorem holes_eq : ConLeche.nestHoles rctx = some rholes := by cbv

/-! ## The frame of `UserList (UserList Layers)` and of `UserList Layers` inside it -/

def fAct : List ConLeche.NestKey := ConLeche.grpKeys rus rdsA rgrp ++ []
def fProg : List ConLeche.NestHole :=
  (ConLeche.grpNews rus rdsA (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp).reverse ++ []
def fHi : Nat := rctx.hiAt ([] : List ConLeche.NestHole).length + rgrp.length
def fNames : List ConLeche.Name := rgrp.map (·.1)
def fHoles : List ConLeche.Expr :=
  ConLeche.grpHoles (rctx.hiAt ([] : List ConLeche.NestHole).length) rgrp

def rctorsA : List (ConLeche.ConstantVal × Nat) := (frameCtorsOf rctx (rctx.hiAt 0) rus rdsA rgrp).getD []
set_option maxRecDepth 100000 in
theorem rctorsA_some : (frameCtorsOf rctx (rctx.hiAt 0) rus rdsA rgrp).isSome = true := by cbv
theorem rctorsA_eq : frameCtorsOf rctx (rctx.hiAt 0) rus rdsA rgrp = some rctorsA := eq_getD rctorsA_some
set_option maxRecDepth 100000 in
theorem rctorsA_len : rctorsA.length = 2 := by cbv
def ac0 : ConLeche.ConstantVal × Nat := rctorsA.getD 0 default
def ac1 : ConLeche.ConstantVal × Nat := rctorsA.getD 1 default
theorem rctorsA_l : rctorsA = [ac0, ac1] := list2 _ rctorsA_len

def rctorsB : List (ConLeche.ConstantVal × Nat) := (frameCtorsOf rctx (rctx.hiAt 0) rus rdsB rgrp).getD []
set_option maxRecDepth 100000 in
theorem rctorsB_some : (frameCtorsOf rctx (rctx.hiAt 0) rus rdsB rgrp).isSome = true := by cbv
theorem rctorsB_eq : frameCtorsOf rctx (rctx.hiAt 0) rus rdsB rgrp = some rctorsB := eq_getD rctorsB_some
set_option maxRecDepth 100000 in
theorem rctorsB_len : rctorsB.length = 2 := by cbv
def bc0 : ConLeche.ConstantVal × Nat := rctorsB.getD 0 default
def bc1 : ConLeche.ConstantVal × Nat := rctorsB.getD 1 default
theorem rctorsB_l : rctorsB = [bc0, bc1] := list2 _ rctorsB_len

set_option maxRecDepth 100000 in
theorem keysA_ok : (rgrp.all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ([] : List ConLeche.NestHole).length) p.1 rus rdsA) = true := by
  cbv
set_option maxRecDepth 100000 in
theorem keysB_ok : (rgrp.all fun p => keyAtB rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps
    rcfg.nfuel rcfg.ifuel rcfg.ctx (rcfg.ctx.hiAt ([] : List ConLeche.NestHole).length) p.1 rus rdsB) = true := by
  cbv

/-! ### The nested frame as a field of the outer `cons` -/

/-- The hole of `UserList (UserList Layers)` the outer frame opens. -/
def hA : ConLeche.Expr := ConLeche.Expr.fvar 1 (ConLeche.Expr.sort (ConLeche.Level.succ ConLeche.Level.zero))
def kT : ConLeche.NestFieldKind := ConLeche.NestFieldKind.inProgress
set_option maxRecDepth 100000 in
theorem kT_eq : frameHolePre rcfg fProg hA = some (kT, hA) := by cbv

set_option maxRecDepth 100000 in
theorem contB : contPre rcfg fAct fProg rdomB = some (rdomB, rus, rdsB, rgrp) := by cbv
set_option maxRecDepth 100000 in
theorem fcB : fieldConst rcfg fProg rdomB = none := by cbv
set_option maxRecDepth 100000 in
theorem ppB : piPre rcfg fProg rdomB = none := by cbv
set_option maxRecDepth 100000 in
theorem hpB : holePre rcfg 0 fProg rdomB = none := by cbv
set_option maxRecDepth 100000 in
theorem fhpB : frameHolePre rcfg fProg rdomB = none := by cbv
set_option maxRecDepth 100000 in
theorem stackB : ConLeche.nestWalkStack rcfg.ctx fProg rdsB = [] := by cbv
set_option maxRecDepth 100000 in
theorem fcT : fieldConst rcfg fProg hA = none := by cbv
set_option maxRecDepth 100000 in
theorem ppT : piPre rcfg fProg hA = none := by cbv
set_option maxRecDepth 100000 in
theorem hpT : holePre rcfg 0 fProg hA = none := by cbv

def acrest : ConLeche.Expr := ConLeche.Expr.forallE rdomB (ConLeche.Expr.forallE hA hA)
set_option maxRecDepth 100000 in
theorem ac1_nodup : ConLeche.Name.nodup ac1.1.levelParams = true := by cbv
set_option maxRecDepth 100000 in
theorem ac1_arity : ac1.2 = 1 + 1 := by cbv
set_option maxRecDepth 100000 in
theorem ac1_crest : ConLeche.nestCrest fNames rus rdsA fHoles
    (ac1.1.type.instantiateLevelParams ac1.1.levelParams rus) = some acrest := by cbv
set_option maxRecDepth 100000 in
theorem ac1_infer : (match inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel
    rcfg.ifuel fHi acrest with | some (.sort _) => true | _ => false) = true := by cbv
set_option maxRecDepth 100000 in
theorem ac1_cond : (((List.range (1 + 1)).any fun i => [rk, kT].getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [rdomB, hA] fHi hA) 0 i) = false ∧
    ConLeche.nestResHead hA = true ∧
    (hA.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP fHi) = true) := by
  cbv

set_option maxRecDepth 100000 in
theorem inst1 : (ConLeche.Expr.forallE hA hA).instantiate1 (.fvar (fHi + 0) rdomB) = ConLeche.Expr.forallE hA hA := by
  cbv
set_option maxRecDepth 100000 in
theorem inst2 : hA.instantiate1 (.fvar (fHi + (0 + 1)) hA) = hA := by cbv

/-- **The outer `cons`, over the result of the nested frame it opens.** -/
theorem consA_gen (g n : Nat) (RB : List ConLeche.NestCtorNf)
    (hB : frameP rcfg (g + 2) n fAct [] rus rdsB rgrp = some RB) :
    ctorsP rcfg (g + 5) (n + 1) fAct fProg fHi rus rdsA fNames fHoles [ac1] =
      some ((RB ++ ([] ++ [])) ++ ConLeche.nestCtorNf rcfg.ctx fProg fHi rus rdsA ac1.1 [rdomB, hA] hA :: []) := by
  obtain ⟨u, hu⟩ := infer_sort ac1_infer
  have hf0 : fieldP rcfg (g + 3) (n + 1) fAct fProg (fHi + 0) 0 rdomB = some (rk, rdomB, RB) := by
    rw [fieldP_cont_g rcfg (g + 3) (g + 2) (n + 1) n rfl rfl fAct fProg (fHi + 0) 0 rdomB rdomB rus rdsB rgrp
      fcB ppB hpB fhpB contB, stackB, hB]
    rfl
  have hf1 : fieldP rcfg (g + 2) (n + 1) fAct fProg (fHi + (0 + 1)) 0 hA = some (kT, hA, []) :=
    fieldP_frameHole_g rcfg (g + 2) (g + 1) (n + 1) n rfl rfl fAct fProg (fHi + (0 + 1)) 0 hA hA kT fcT ppT hpT kT_eq
  have hz := teleP_zero_g rcfg (g + 2) (g + 1) (n + 1) rfl fAct fProg fHi (0 + 1 + 1) hA
  have h2 : teleP rcfg (g + 3) (n + 1) fAct fProg fHi (0 + 1) (0 + 1) (ConLeche.Expr.forallE hA hA) =
      some ([kT], [hA], hA, ([] ++ [])) :=
    teleP_succ_g rcfg (g + 3) (g + 2) (0 + 1) (n + 1) rfl 0 rfl fAct fProg fHi (0 + 1) hA hA hA inst2 kT hA []
      [] [] hA [] hf1 hz
  have h3 : teleP rcfg (g + 4) (n + 1) fAct fProg fHi (1 + 1) 0 acrest =
      some ([rk, kT], [rdomB, hA], hA, (RB ++ ([] ++ []))) :=
    teleP_succ_g rcfg (g + 4) (g + 3) (1 + 1) (n + 1) rfl (0 + 1) rfl fAct fProg fHi 0 rdomB
      (ConLeche.Expr.forallE hA hA) (ConLeche.Expr.forallE hA hA) inst1 rk rdomB RB [kT] [hA] hA ([] ++ []) hf0 h2
  have e : ac1 = (ac1.1, 1 + 1) := Prod.ext rfl ac1_arity
  rw [e]
  exact ctorsP_one_g rcfg (g + 5) (g + 3) (n + 1) rfl fAct fProg fHi rus rdsA fNames fHoles ac1.1 (1 + 1)
    acrest u [rk, kT] [rdomB, hA] hA (RB ++ ([] ++ [])) ac1_nodup ac1_crest hu h3 ac1_cond

/-- **The outer frame, over the nested frame and the outer `nil`.** -/
theorem frameA_gen (g n : Nat) (RB NA : List ConLeche.NestCtorNf)
    (hB : frameP rcfg (g + 2) n fAct [] rus rdsB rgrp = some RB)
    (hnil : ctorsP rcfg (g + 6) (n + 1) fAct fProg fHi rus rdsA fNames fHoles [ac0] = some NA) :
    frameP rcfg (g + 7) (n + 1) [] [] rus rdsA rgrp =
      some (NA ++ ((RB ++ ([] ++ [])) ++ ConLeche.nestCtorNf rcfg.ctx fProg fHi rus rdsA ac1.1 [rdomB, hA] hA :: [])) :=
  frameP_two rcfg (g + 7) (g + 6) (g + 4) (g + 5) (n + 1) rfl rfl rfl [] [] rus rdsA rgrp rctorsA ac0 ac1 NA _
    fHi rfl rctorsA_eq rctorsA_l keysA_ok hnil (consA_gen g n RB hB)

/-! ## The rows -/

def rLy : ConLeche.Expr := ConLeche.Expr.const (ConLeche.Name.num ConLeche.Name.anonymous 4) []
def rLs (e : ConLeche.Expr) : ConLeche.Expr := ConLeche.Expr.app (ConLeche.Expr.const rcn rus) e
def rowBnil : ConLeche.NestCtorNf :=
  ⟨ConLeche.Name.num ConLeche.Name.anonymous 1, [ConLeche.Level.zero], [rLy], rLs rLy⟩
def rowBcons : ConLeche.NestCtorNf :=
  ⟨ConLeche.Name.num ConLeche.Name.anonymous 2, [ConLeche.Level.zero], [rLy],
    ConLeche.Expr.forallE rLy (ConLeche.Expr.forallE (rLs rLy) (rLs rLy))⟩
def rowAnil : ConLeche.NestCtorNf :=
  ⟨ConLeche.Name.num ConLeche.Name.anonymous 1, [ConLeche.Level.zero], [rLs rLy], rLs (rLs rLy)⟩
def rowAcons : ConLeche.NestCtorNf :=
  ⟨ConLeche.Name.num ConLeche.Name.anonymous 2, [ConLeche.Level.zero], [rLs rLy],
    ConLeche.Expr.forallE (rLs rLy) (ConLeche.Expr.forallE (rLs (rLs rLy)) (rLs (rLs rLy)))⟩
def rowNode : ConLeche.NestCtorNf :=
  ⟨ConLeche.Name.num ConLeche.Name.anonymous 5, [], [], ConLeche.Expr.forallE (rLs (rLs rLy)) rLy⟩

set_option maxRecDepth 100000 in
theorem rowAcons_eq : ConLeche.nestCtorNf rcfg.ctx fProg fHi rus rdsA ac1.1 [rdomB, hA] hA = rowAcons := by cbv

/-! ## The nested frame of `UserList Layers`, in each context it is met -/

set_option maxRecDepth 100000 in
theorem frameB_a : frameP rcfg 6 1022 fAct [] rus rdsB rgrp = some ([rowBnil] ++ [rowBcons]) :=
  frameP_two rcfg 6 5 3 4 1022 rfl rfl rfl fAct [] rus rdsB rgrp rctorsB bc0 bc1 [rowBnil] [rowBcons] fHi rfl
    rctorsB_eq rctorsB_l keysB_ok (by cbv) (by cbv)
set_option maxRecDepth 100000 in
theorem frameB_b : frameP rcfg 7 1022 fAct [] rus rdsB rgrp = some ([rowBnil] ++ [rowBcons]) :=
  frameP_two rcfg 7 6 4 5 1022 rfl rfl rfl fAct [] rus rdsB rgrp rctorsB bc0 bc1 [rowBnil] [rowBcons] fHi rfl
    rctorsB_eq rctorsB_l keysB_ok (by cbv) (by cbv)
set_option maxRecDepth 100000 in
theorem frameB_c : frameP rcfg 9 1025 fAct [] rus rdsB rgrp = some ([rowBnil] ++ [rowBcons]) :=
  frameP_two rcfg 9 8 6 7 1025 rfl rfl rfl fAct [] rus rdsB rgrp rctorsB bc0 bc1 [rowBnil] [rowBcons] fHi rfl
    rctorsB_eq rctorsB_l keysB_ok (by cbv) (by cbv)
-- The frame of `UserList Layers` met on its own, as the second seed.
set_option maxRecDepth 100000 in
theorem frameB_top : frameP rcfg 14 1025 [] [] rus rdsB rgrp = some ([rowBnil] ++ [rowBcons]) :=
  frameP_two rcfg 14 13 11 12 1025 rfl rfl rfl [] [] rus rdsB rgrp rctorsB bc0 bc1 [rowBnil] [rowBcons] fHi rfl
    rctorsB_eq rctorsB_l keysB_ok (by cbv) (by cbv)

/-! ## The outer frame, in each context it is met -/

set_option maxRecDepth 100000 in
theorem nilA_a : ctorsP rcfg 10 1023 fAct fProg fHi rus rdsA fNames fHoles [ac0] = some [rowAnil] := by cbv
set_option maxRecDepth 100000 in
theorem nilA_b : ctorsP rcfg 11 1023 fAct fProg fHi rus rdsA fNames fHoles [ac0] = some [rowAnil] := by cbv
set_option maxRecDepth 100000 in
theorem nilA_c : ctorsP rcfg 13 1026 fAct fProg fHi rus rdsA fNames fHoles [ac0] = some [rowAnil] := by cbv

/-- The rows of the outer frame: its `nil`, the nested frame's rows, its `cons`. -/
def rowsA : List ConLeche.NestCtorNf :=
  [rowAnil] ++ ((([rowBnil] ++ [rowBcons]) ++ ([] ++ [])) ++ rowAcons :: [])

theorem frameA_a : frameP rcfg 11 1023 [] [] rus rdsA rgrp = some rowsA := by
  have h := frameA_gen 4 1022 _ _ frameB_a nilA_a
  rw [rowAcons_eq] at h
  exact h
theorem frameA_b : frameP rcfg 12 1023 [] [] rus rdsA rgrp = some rowsA := by
  have h := frameA_gen 5 1022 _ _ frameB_b nilA_b
  rw [rowAcons_eq] at h
  exact h
theorem frameA_c : frameP rcfg 14 1026 [] [] rus rdsA rgrp = some rowsA := by
  have h := frameA_gen 7 1025 _ _ frameB_c nilA_c
  rw [rowAcons_eq] at h
  exact h

/-! ## The root's constructor `node` -/

def rnode : ConLeche.ConstantVal × Nat := (rshape.memberCtors.getD 0 default).getD 0 default
set_option maxRecDepth 100000 in
theorem mc_len : rshape.memberCtors.length = 1 := by cbv
set_option maxRecDepth 100000 in
theorem mc_len1 : (rshape.memberCtors.getD 0 default).length = 1 := by cbv
theorem mc : rshape.memberCtors = [[rnode]] :=
  (list1 _ mc_len).trans (congrArg (fun x => [x]) (list1 _ mc_len1))

set_option maxRecDepth 100000 in
theorem node_n : nselOf rshape [] rholes [rnode] = 1024 := by cbv
set_option maxRecDepth 100000 in
theorem node_arity : rnode.2 = 0 + 1 := by cbv
set_option maxRecDepth 100000 in
theorem node_nodup : ConLeche.Name.nodup rnode.1.levelParams = true := by cbv
def rcrestL : ConLeche.Expr := ConLeche.Expr.forallE rdomA rrose
set_option maxRecDepth 100000 in
theorem node_crest : ConLeche.nestCrest rshape.memberNames (rshape.lps.map .param) [] rholes
    (rnode.1.type.instantiateLevelParams rnode.1.levelParams (rshape.lps.map .param)) = some rcrestL := by
  cbv
set_option maxRecDepth 100000 in
theorem node_infer : (match inferAtTypeG rcfg.natSlot rcfg.strSlot rcfg.stage rcfg.view rcfg.ps rcfg.nfuel
    rcfg.ifuel (rcfg.ctx.hiAt 0) rcrestL with | some (.sort _) => true | _ => false) = true := by
  cbv

set_option maxRecDepth 100000 in
theorem cont : contPre rcfg [] [] rdomA = some (rdomA, rus, rdsA, rgrp) := by cbv
set_option maxRecDepth 100000 in
theorem fc : fieldConst rcfg [] rdomA = none := by cbv
set_option maxRecDepth 100000 in
theorem pp : piPre rcfg [] rdomA = none := by cbv
set_option maxRecDepth 100000 in
theorem hp : holePre rcfg 0 [] rdomA = none := by cbv
set_option maxRecDepth 100000 in
theorem fhp : frameHolePre rcfg [] rdomA = none := by cbv
set_option maxRecDepth 100000 in
theorem stack : ConLeche.nestWalkStack rcfg.ctx [] rdsA = [] := by cbv

theorem field_a : fieldP rcfg 12 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdomA = some (rk, rdomA, rowsA) := by
  rw [fieldP_cont_g rcfg 12 11 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdomA rdomA rus rdsA
    rgrp fc pp hp fhp cont, stack, frameA_a]
  rfl
theorem field_b : fieldP rcfg 13 1024 [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdomA = some (rk, rdomA, rowsA) := by
  rw [fieldP_cont_g rcfg 13 12 1024 1023 (by decide) (by decide) [] [] (rcfg.ctx.hiAt 0 + 0) 0 rdomA rdomA rus rdsA
    rgrp fc pp hp fhp cont, stack, frameA_b]
  rfl
theorem tele_a : teleP rcfg 13 1024 [] [] (rcfg.ctx.hiAt 0) rnode.2 0 rcrestL =
    some ([rk], [rdomA], rrose, rowsA ++ []) := by
  have h2 := teleP_zero_g rcfg 12 11 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rrose
  exact teleP_succ_g rcfg 13 12 rnode.2 1024 (by decide) 0 node_arity [] [] (rcfg.ctx.hiAt 0) 0 rdomA rrose rrose
    (by cbv) rk rdomA _ [] [] rrose [] field_a h2
theorem tele_b : teleP rcfg 14 1024 [] [] (rcfg.ctx.hiAt 0) rnode.2 0 rcrestL =
    some ([rk], [rdomA], rrose, rowsA ++ []) := by
  have h2 := teleP_zero_g rcfg 13 12 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (0 + 1) rrose
  exact teleP_succ_g rcfg 14 13 rnode.2 1024 (by decide) 0 node_arity [] [] (rcfg.ctx.hiAt 0) 0 rdomA rrose rrose
    (by cbv) rk rdomA _ [] [] rrose [] field_b h2

def rootRow : ConLeche.NestCtorNf :=
  ConLeche.nestCtorNf rcfg.ctx [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rnode.1 [rdomA] rrose

set_option maxRecDepth 100000 in
theorem node_cond : (((List.range rnode.2).any fun i => [rk].getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope [rdomA] (rcfg.ctx.hiAt 0) rrose) 0 i) = false ∧
    ConLeche.nestResHead rrose = true ∧
    (rrose.getAppArgs.all fun x => !x.nestOcc rcfg.ctx.names rcfg.ctx.nP (rcfg.ctx.hiAt 0)) = true) := by
  cbv

theorem node_a : ctorsP rcfg 14 1024 [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) [] rshape.memberNames rholes
    [rnode] = some ((rowsA ++ []) ++ rootRow :: []) := by
  obtain ⟨u, hu⟩ := infer_sort node_infer
  exact ctorsP_one_g rcfg 14 12 1024 (by decide) [] [] (rcfg.ctx.hiAt 0) (rshape.lps.map .param) []
    rshape.memberNames rholes rnode.1 rnode.2 _ u [rk] [rdomA] rrose (rowsA ++ [])
    node_nodup node_crest hu tele_a node_cond

set_option maxRecDepth 100000 in
theorem node_abs : absCtorB rcfg rnode (ConLeche.closeTelescope [rdomA] (rcfg.ctx.hiAt 0) rrose) = true := by
  cbv

set_option maxRecDepth 100000 in
theorem node_crest2 : ConLeche.nestCrest rcfg.ctx.names (rcfg.ctx.lps.map .param) rcfg.ctx.params rholes
    (rnode.1.type.instantiateLevelParams rnode.1.levelParams (rcfg.ctx.lps.map .param)) = some rcrestL := by
  cbv

theorem node_b : rootTeleB rcfg 14 1024 rholes rnode = some (rowsA ++ []) :=
  rootTeleB_of rcfg 14 1024 rholes rnode rcrestL [rk] [rdomA] rrose _ node_crest2 tele_b node_abs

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
  (((rowsA ++ []) ++ rootRow :: []) ++ []) ++ (((rowsA ++ []) ++ []) ++ [])

theorem root_h4 : collect (fun cs => ctorsP rcfg 14 (nselOf rshape [] rholes cs) [] [] (rcfg.ctx.hiAt 0)
    (rshape.lps.map .param) [] rshape.memberNames rholes cs) rshape.memberCtors =
    some (((rowsA ++ []) ++ rootRow :: []) ++ []) := by
  rw [mc, collect_single, node_n]
  simp only [node_a]
  rfl

theorem root_h5 : collect (fun cs => collect (rootTeleB rcfg 14 1024 rholes) cs) rshape.memberCtors =
    some (((rowsA ++ []) ++ []) ++ []) := by
  rw [mc, collect_single, collect_single, node_b]
  simp only [Option.map_some]

theorem root_eq : rootCertB rcfg 14 1024 (nselOf rshape [] rholes) rshape [] rholes = some rrootRows := by
  have h := rootCertB_of rcfg 14 1024 (nselOf rshape [] rholes) rshape [] rholes rcv rop.1 rop.2 _ _ rcv_eq rop_eq
    root_cond root_h4 root_h5
  unfold rrootRows
  exact h

/-! ## The classes and the seeds -/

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

def rseedA : ConLeche.NestKey × Nat := (⟨rcn, rus, rdsA⟩, 1)
def rseedB : ConLeche.NestKey × Nat := (⟨rcn, rus, rdsB⟩, 1)
set_option maxRecDepth 100000 in
theorem seeds_eq : ConLeche.classSeeds rctx rholes rMs = [rseedA, rseedB] := by cbv

def rqA : Nat × ConLeche.Expr := (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseedA.1).getD default
set_option maxRecDepth 100000 in
theorem qA_isSome : (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseedA.1).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem seedA_cond : rseedA.1.ds.length = rseedA.2 ∧
    1026 ≤ rseedA.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack := by cbv
set_option maxRecDepth 100000 in
theorem seedA_grp : grpTypes rcfg.ctx (rcfg.ctx.hiAt 0) rseedA.1.lvls rseedA.1.ds
    (rseedA.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseedA.1.cname) = some rgrp := by cbv
def rqB : Nat × ConLeche.Expr := (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseedB.1).getD default
set_option maxRecDepth 100000 in
theorem qB_isSome : (instLitOf rcfg.ctx (rcfg.ctx.hiAt 0) rseedB.1).isSome = true := by cbv
set_option maxRecDepth 100000 in
theorem seedB_cond : rseedB.1.ds.length = rseedB.2 ∧
    1025 ≤ rseedB.1.ds.foldl (fun a d => max a (ConLeche.whnfWalkFuel d)) ConLeche.fuelSlack := by cbv
set_option maxRecDepth 100000 in
theorem seedB_grp : grpTypes rcfg.ctx (rcfg.ctx.hiAt 0) rseedB.1.lvls rseedB.1.ds
    (rseedB.1.cname :: ConLeche.nestFrameMates rcfg.ctx rseedB.1.cname) = some rgrp := by cbv

theorem seedA_eq : seedB rcfg 14 1026 rseedA = some rowsA :=
  seedB_of rcfg 14 1026 rseedA rqA rgrp _ (eq_getD qA_isSome) seedA_cond seedA_grp frameA_c
theorem seedB_eq : seedB rcfg 14 1025 rseedB = some ([rowBnil] ++ [rowBcons]) :=
  seedB_of rcfg 14 1025 rseedB rqB rgrp _ (eq_getD qB_isSome) seedB_cond seedB_grp frameB_top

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

/-- Head support at the former bundle: the inductive slots are `UserList` (slot `0`) and `Layers` (slot `4`). -/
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

/-- **The root frame of the `Layers` witness**, over any row predicate its produced rows satisfy. -/
theorem rootCert_layers (P : ConLeche.NestCtorNf → Prop) (hr : ∀ r ∈ rrootRows, P r) :
    RootCertAt userBefore.1 rcfg.stage rcfg.ps rcfg.view P rshape rctx [] rholes :=
  rootCertB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
    formerHeads P root_eq hr

/-- **Every outside class's seed**, over any row predicate the seeds' produced rows satisfy. -/
theorem seedCert_layers (P : ConLeche.NestCtorNf → Prop) (hA : ∀ r ∈ rowsA, P r)
    (hB : ∀ r ∈ [rowBnil] ++ [rowBcons], P r) :
    ∀ s ∈ ConLeche.classSeeds rctx rholes rMs,
      SeedCertAt userBefore.1 rcfg.stage rcfg.ps rcfg.view P rctx s := by
  intro s hs
  rw [seeds_eq] at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
      formerHeads P seedA_eq hA
  · have := List.mem_singleton.mp hs
    subst this
    exact seedB_sound rcfg (fun _ h => by simp [rcfg] at h) (fun _ h => by simp [rcfg] at h)
      formerHeads P seedB_eq hB

end VLean.FamilySoundness.NestedLayers
