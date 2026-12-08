import Proof.Families.NestedRoseLiteralTyping
import Proof.Families.NestedLiteralRoot
import Proof.Families.NestedLiteralSeeds
import Proof.Families.NestedLiteralPass

/-!
# The Rose positivity stage, from a finite literal certificate

The first pass's positivity stage for the actual `listEnv`/`roseShape` block (`isRec = true`,
sort `Sort 1`, no parameters): the root `LiteralWalkP` for `Rose.node : UserList Rose → Rose`, with the
`UserList` container's frame (`nil`, `cons`) walked explicitly, and the field sort check, assembled
into the parent's `RootCert`. No `checkBlock`, `PositivityRun` or accepted-run premise is used, and no
literal typing is obtained by inverting an acceptance: every `LiteralInfer` comes from `literalType_sound`.
`rootRun` is the actual `checkBlockPositivity` run, with the table invariant.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRoseLiteralPass
open ConLeche VLean.FamilySoundness.NestedRose VLean.FamilySoundness.NestedLiteralCtors VLean.Families.NestedLiteralRoot VLean.FamilySoundness.NestedLiteralPass VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralWhnf VLean.FamilySoundness.NestedLiteralInference

def s1 : ConLeche.Level := .succ .zero
def p1 : BlockShape := roseShape.withSort s1
def env1 : Env := consBlockInds p1 true (p1.members.map (·.declared)) 0 listEnv
def ctx1 : NestCtx := p1.nestCtx [] env1.find?
def holes1 : List ConLeche.Expr := [.fvar 0 (.sort s1)]
def uName : Name := Name.str .anonymous "UserList"
def X : ConLeche.Expr := .fvar 0 (.sort s1)
def Y : ConLeche.Expr := .fvar 1 (.sort s1)
def aTy : ConLeche.Expr := .app (.const uName [.zero]) X
def cty1 : ConLeche.Expr := .sort s1
def grp1 : List (Name × ConLeche.Expr) := [(uName, cty1)]
def ctorsL : List (ConstantVal × Nat) := (groupCtors ctx1 1 [uName]).getD []
def nodeC : ConstantVal × Nat := (p1.memberCtors.head!.head!)

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 8000000

abbrev T : NestCtorNf → Prop := fun _ => True
abbrev W (n : Nat) (J : PosJR) : Prop := LiteralWalkP T env1 ctx1 n J

theorem ctorsEq : groupCtors ctx1 1 [uName] = some ctorsL := by cbv
theorem ctorsLEq : ctorsL.map (fun c => c.2) = [0, 2] := by cbv

-- leaf walks
def actF : List NestKey := grpKeys [.zero] [X] grp1 ++ []
def progF : List NestHole := (grpNews [.zero] [X] 1 grp1).reverse ++ []

theorem argsX : X.getAppArgs = [] := by cbv
theorem argsY : Y.getAppArgs = [] := by cbv

theorem holeX (dep : Nat) : W 1 (.field actF progF dep 0 X (.recursive 0) X) := by
  have free : ∀ x ∈ X.getAppArgs, x.nestOcc ctx1.names ctx1.nP (ctx1.hiAt progF.length) = false := by
    intro x hx
    rw [argsX] at hx
    simp at hx
  have := LiteralWalkP.hole (P := T) (env := env1) (ctx := ctx1) (n := 0) (act := actF) (prog := progF)
    (dep := dep) (kb := 0) (e := X) (i := 0) (ty := .sort s1) (Or.inr (.fvar 0 _)) (by cbv) rfl (by cbv)
    (by cbv) (by cbv) free
  simpa using this

theorem frameY (dep : Nat) : W 1 (.field actF progF dep 0 Y .inProgress Y) := by
  have free : ∀ x ∈ Y.getAppArgs, x.nestOcc ctx1.names ctx1.nP (ctx1.hiAt progF.length) = false := by
    intro x hx
    rw [argsY] at hx
    simp at hx
  exact LiteralWalkP.frameHole (P := T) (env := env1) (ctx := ctx1) (n := 0) (act := actF) (prog := progF)
    (dep := dep) (kb := 0) (e := Y) (i := 1) (ty := .sort s1) (h := (grpNews [.zero] [X] 1 grp1).head!)
    (Or.inr (.fvar 1 _)) (by cbv) rfl (by cbv) (by cbv) (by cbv) free (by cbv)


def listL : List (ConstantVal × Nat) := ((nestContainer ctx1 uName).getD (0, [])).2
def nilCV : ConstantVal := (ctorsL.head!).1
def consCV : ConstantVal := (ctorsL.tail!.head!).1
def consCrest : ConLeche.Expr := .forallE X (.forallE Y Y)
def nodeCrest : ConLeche.Expr := .forallE aTy X

theorem nilCrest : nestCrest [uName] [.zero] [X] [Y] (nilCV.type.instantiateLevelParams nilCV.levelParams [.zero]) = some Y := by cbv
theorem consCrestEq : nestCrest [uName] [.zero] [X] [Y] (consCV.type.instantiateLevelParams consCV.levelParams [.zero]) = some consCrest := by cbv
theorem nodeCrestEq : nestCrest ctx1.names (ctx1.lps.map .param) ctx1.params holes1 (nodeC.1.type.instantiateLevelParams nodeC.1.levelParams (ctx1.lps.map .param)) = some nodeCrest := by cbv

def sCons : ConLeche.Level := .imax s1 (.imax s1 s1)
theorem inferY : LiteralInfer env1 2 Y (.sort s1) := literalType_sound (fuel := 128) (by cbv)
theorem inferCons : LiteralInfer env1 2 consCrest (.sort sCons) := literalType_sound (fuel := 128) (by cbv)

def hiF : Nat := 2


theorem teleCons2 : W 2 (.tele actF progF 2 1 1 (.forallE Y Y) [.inProgress] [Y] Y) := by
  have e : Y.instantiate1 (.fvar (2 + 1) Y) = Y := by cbv
  have hb : W 2 (.tele actF progF 2 0 (1 + 1) (Y.instantiate1 (.fvar (2 + 1) Y)) [] [] Y) := by
    rw [e]; exact .teleNil
  exact .teleCons (m₁ := 1) (a := Y) (b := Y) (by omega) (frameY (2 + 1)) (Nat.le_refl _) hb

theorem consTele : W 2 (.tele actF progF 2 2 0 consCrest [.recursive 0, .inProgress] [X, Y] Y) := by
  have e : (ConLeche.Expr.forallE Y Y).instantiate1 (.fvar (2 + 0) X) = .forallE Y Y := by cbv
  have hb : W 2 (.tele actF progF 2 1 (0 + 1) ((ConLeche.Expr.forallE Y Y).instantiate1 (.fvar (2 + 0) X))
      [.inProgress] [Y] Y) := by
    rw [e]; exact teleCons2
  exact .teleCons (m₁ := 1) (a := X) (b := .forallE Y Y) (by omega) (holeX (2 + 0)) (Nat.le_refl _) hb

theorem consCtor : W 2 (.ctors actF progF 2 [.zero] [X] [uName] [Y] [(consCV, 2)]) := by
  refine .ctorsCons (m₁ := 2) (m₂ := 2) (crest := consCrest) (sv := sCons) (ks := [.recursive 0, .inProgress])
    (nds := [X, Y]) (cur := Y)
    (by cbv) consCrestEq inferCons trivial (Nat.le_refl _) consTele (by cbv) (by cbv) (by cbv) (Nat.le_refl _) .ctorsNil

theorem ctorsLEq2 : ctorsL = [(nilCV, 0), (consCV, 2)] := by cbv

theorem ctorsAll : W 2 (.ctors actF progF 2 [.zero] [X] [uName] [Y] ctorsL) := by
  rw [ctorsLEq2]
  exact .ctorsCons (m₁ := 2) (m₂ := 2) (crest := Y) (sv := s1) (ks := []) (nds := []) (cur := Y)
    (by cbv) nilCrest inferY trivial (Nat.le_refl _) .teleNil (by cbv) (by cbv) (by cbv) (Nat.le_refl _) consCtor

def listInd : ConstantVal × IndCaps :=
  match ctx1.find? uName with
  | some (.indInfo cv caps) => (cv, caps)
  | _ => default

theorem listFound : ctx1.find? uName = some (.indInfo listInd.1 listInd.2) := by cbv

theorem hiAt0 : ctx1.hiAt 0 = 1 := by cbv

theorem instU : NestInstLit ctx1 (ctx1.hiAt 0) ⟨uName, [.zero], [X]⟩ 0 cty1 := by
  refine ⟨listInd.1, listInd.2, s1, listFound, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv⟩

theorem keyU : FamilyKeyLit ctx1 env1 (ctx1.hiAt 0) uName [.zero] [X] := by
  have ty : listInd.1.type.instantiateLevelParams listInd.1.levelParams [.zero] =
      .forallE (.sort s1) (.sort s1) := by cbv
  have arg : LiteralInfer env1 (ctx1.hiAt 0) X (.sort s1) := by
    rw [hiAt0]; exact .fvar 1 0 _ (by omega)
  refine ⟨listInd.1, listInd.2, listFound, by cbv, by cbv, ?_⟩
  rw [ty]
  exact .cons _ _ _ _ arg (.nil _)

theorem frameWalk : W 3 (.frame [] [] [.zero] [X] grp1) := by
  have hg : grpHoles (ctx1.hiAt ([] : List NestHole).length) grp1 = [Y] := by cbv
  have hh : ctx1.hiAt ([] : List NestHole).length = 1 := hiAt0
  refine .frame (m := 2) (ctors := ctorsL) (by simp [grp1]) ⟨by cbv, by decide⟩ ⟨listL, by cbv⟩ (by simp [grp1]) ?_ (by simp [grp1]) (by cbv) ctorsEq ?_ (by omega) ?_
  · intro p hp
    simp only [grp1, List.mem_singleton] at hp
    subst hp
    rw [hh]
    exact ⟨0, instU⟩
  · intro p hp
    simp only [grp1, List.mem_singleton] at hp
    subst hp
    rw [hh]
    exact keyU
  · rw [hg, hh]
    exact ctorsAll

theorem argsA : aTy.getAppArgs = [X] := by cbv
theorem stackA : nestWalkStack ctx1 [] [X] = [] := by cbv

theorem whnfA : LiteralWhnf env1 aTy := by
  have found : env1.find? uName = some (.indInfo listInd.1 listInd.2) := listFound
  exact LiteralWhnf.indApp (args := [X]) found (by unfold NatOpName; decide) [.zero]

theorem contWalk : W 4 (.field [] [] 1 0 aTy (.nested false) aTy) := by
  have := LiteralWalkP.cont (P := T) (env := env1) (ctx := ctx1) (n := 4) (m := 3) (act := []) (prog := [])
    (dep := 1) (kb := 0) (e := aTy) (c := uName) (us := [.zero]) (L := listL) (nPc := 1) (nI := 0)
    (cty := cty1) (grp := grp1) whnfA (by cbv) rfl (by cbv) (by cbv) (by cbv) (by decide) ?_ ?_ ?_
    (by intro i hk h; simp at h) ?_ (by simp) rfl (by omega) ?_
  · simpa using this
  · intro x hx; rw [argsA] at hx; simp at hx
  · intro x hx; rw [argsA] at hx; simp at hx; subst hx; cbv
  · intro x hx; rw [argsA] at hx; simp at hx; subst hx
    have h0 : ctx1.hiAt ([] : List NestHole).length = 1 := hiAt0
    rw [h0]; simp [X, Expr.WScoped]
  · rw [argsA]; exact instU
  · rw [argsA]; simp only [List.take_succ_cons, List.take_zero]; rw [stackA]; exact frameWalk

theorem memCtors : p1.memberCtors = [[nodeC]] := by cbv

def sNode : ConLeche.Level := .imax s1 s1
theorem inferNode : LiteralInfer env1 1 nodeCrest (.sort sNode) := literalType_sound (fuel := 128) (by cbv)

theorem rootTeleWalk : W 4 (.tele [] [] 1 1 0 nodeCrest [.nested false] [aTy] X) := by
  have e : X.instantiate1 (.fvar (1 + 0) aTy) = X := by cbv
  have hb : W 4 (.tele [] [] 1 0 (0 + 1) (X.instantiate1 (.fvar (1 + 0) aTy)) [] [] X) := by
    rw [e]; exact .teleNil
  exact .teleCons (a := aTy) (b := X) (Nat.le_refl _) contWalk (Nat.le_refl _) hb

theorem rootCtors : W 5 (.ctors [] [] (ctx1.hiAt 0) (ctx1.lps.map .param) ctx1.params ctx1.names holes1 [nodeC]) := by
  refine .ctorsCons (m₁ := 4) (m₂ := 4) (crest := nodeCrest) (sv := sNode) (ks := [.nested false])
    (nds := [aTy]) (cur := X) (by cbv) nodeCrestEq ?_ trivial (by omega) ?_ (by cbv) (by cbv) (by cbv) (by omega) .ctorsNil
  · rw [hiAt0]; exact inferNode
  · rw [hiAt0]; exact rootTeleWalk

theorem inferA : LiteralInfer env1 (1 + 0) aTy (.sort s1) := literalType_sound (fuel := 128) (by cbv)

theorem rootAbs : AbsCtorLiteral env1 ctx1 nodeC (closeTelescope [aTy] (ctx1.hiAt 0) X) := by
  rw [hiAt0]
  refine ⟨by cbv, [.fvar 1 aTy], X, by cbv, ?_⟩
  intro k fv h
  cases k with
  | zero =>
    simp at h
    subst h
    refine ⟨s1, inferA, ?_, ?_⟩
    · intro _; cbv
    · intro hp; revert hp; cbv; simp
  | succ k => simp at h

theorem rootTele : RootTele T env1 ctx1 holes1 nodeC := by
  refine ⟨nodeCrest, 4, [.nested false], [aTy], X, nodeCrestEq, ?_, ?_⟩
  · rw [hiAt0]; exact rootTeleWalk
  · exact rootAbs

theorem nodeUniform : nestUniformOk ctx1 nodeC.1 = true := by cbv

theorem rootCert : RootCert T env1 p1 [] holes1 where
  head := ⟨p1.formers.head!, p1.formers.head!.type, by cbv, by cbv⟩
  holesRead := by cbv
  uniform := by
    intro cs hcs ctor hctor
    rw [memCtors] at hcs
    simp at hcs
    subst hcs
    simp at hctor
    subst hctor
    exact nodeUniform
  walk := by
    intro cs hcs
    rw [memCtors] at hcs
    simp at hcs
    subst hcs
    refine ⟨5, ?_, ?_⟩
    · intro x hx crest hcr
      simp at hx
      subst hx
      have e : nestCrest p1.memberNames (p1.lps.map .param) [] holes1
          (nodeC.1.type.instantiateLevelParams nodeC.1.levelParams (p1.lps.map .param)) = some nodeCrest :=
        nodeCrestEq
      rw [e] at hcr
      obtain rfl := Option.some.inj hcr
      unfold whnfWalkFuel fuelSlack
      omega
    · exact rootCtors
  fields := by
    intro cs hcs ctor hctor
    rw [memCtors] at hcs
    simp at hcs
    subst hcs
    simp at hctor
    subst hctor
    exact rootTele

theorem rootRun : ∃ outs pos, checkBlockPositivity (pureOps .verified) env1 env1.find? p1 = .ok (outs, pos) ∧
    RInvP T pos [] := rootCert.run

end VLean.FamilySoundness.NestedRoseLiteralPass
