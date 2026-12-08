import Proof.Families.NestedRoseLiteralTyping
import Proof.Families.NestedLiteralRoot
import Proof.Families.NestedLiteralSeeds
import Proof.Families.NestedLiteralPass
import Proof.Families.NestedLiteralRules

/-!
# The Rose positivity stage, from a finite literal certificate

The first pass's positivity stage for the actual `listEnv`/`roseShape` block (`isRec = true`,
sort `Sort 1`, no parameters): the root `LiteralWalkP` for `Rose.node : UserList Rose → Rose`, with the
`UserList` container's frame (`nil`, `cons`) walked explicitly, and the field sort check, assembled
into the parent's `RootCert`. No `checkBlock`, `PositivityRun` or accepted-run premise is used, and no
literal typing is obtained by inverting an acceptance: every `LiteralInfer` comes from `literalType_sound`.
`rootRun` is the actual `checkBlockPositivity` run, with the table invariant. The former, constructor,
class and seed certificates complete it: `rosePass` is the whole first pass (`checkBlockPass`) through
`pass_of_literal`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRoseLiteralPass
open ConLeche VLean.FamilySoundness.NestedRose VLean.FamilySoundness.NestedLiteralCtors VLean.Families.NestedLiteralRoot VLean.FamilySoundness.NestedLiteralPass VLean.Families.NestedLiteralWalk VLean.Families.NestedLiteralWalkRows
  VLean.Families.NestedLiteralWhnf VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralFormers VLean.FamilySoundness.NestedLiteralMajors
  VLean.Families.NestedLiteralKeys VLean.Families.NestedLiteralSeeds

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

abbrev W (P : NestCtorNf → Prop) (n : Nat) (J : PosJR) : Prop := LiteralWalkP P env1 ctx1 n J

variable {P : NestCtorNf → Prop}

theorem ctorsEq : groupCtors ctx1 1 [uName] = some ctorsL := by cbv
theorem ctorsLEq : ctorsL.map (fun c => c.2) = [0, 2] := by cbv

-- leaf walks
def actF : List NestKey := grpKeys [.zero] [X] grp1 ++ []
def progF : List NestHole := (grpNews [.zero] [X] 1 grp1).reverse ++ []

theorem argsX : X.getAppArgs = [] := by cbv
theorem argsY : Y.getAppArgs = [] := by cbv

theorem holeX (dep : Nat) : W P 1 (.field actF progF dep 0 X (.recursive 0) X) := by
  have free : ∀ x ∈ X.getAppArgs, x.nestOcc ctx1.names ctx1.nP (ctx1.hiAt progF.length) = false := by
    intro x hx
    rw [argsX] at hx
    simp at hx
  have := LiteralWalkP.hole (P := P) (env := env1) (ctx := ctx1) (n := 0) (act := actF) (prog := progF)
    (dep := dep) (kb := 0) (e := X) (i := 0) (ty := .sort s1) (Or.inr (.fvar 0 _)) (by cbv) rfl (by cbv)
    (by cbv) (by cbv) free
  simpa using this

theorem frameY (dep : Nat) : W P 1 (.field actF progF dep 0 Y .inProgress Y) := by
  have free : ∀ x ∈ Y.getAppArgs, x.nestOcc ctx1.names ctx1.nP (ctx1.hiAt progF.length) = false := by
    intro x hx
    rw [argsY] at hx
    simp at hx
  exact LiteralWalkP.frameHole (P := P) (env := env1) (ctx := ctx1) (n := 0) (act := actF) (prog := progF)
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


theorem teleCons2 : W P 2 (.tele actF progF 2 1 1 (.forallE Y Y) [.inProgress] [Y] Y) := by
  have e : Y.instantiate1 (.fvar (2 + 1) Y) = Y := by cbv
  have hb : W P 2 (.tele actF progF 2 0 (1 + 1) (Y.instantiate1 (.fvar (2 + 1) Y)) [] [] Y) := by
    rw [e]; exact .teleNil
  exact .teleCons (m₁ := 1) (a := Y) (b := Y) (by omega) (frameY (2 + 1)) (Nat.le_refl _) hb

theorem consTele : W P 2 (.tele actF progF 2 2 0 consCrest [.recursive 0, .inProgress] [X, Y] Y) := by
  have e : (ConLeche.Expr.forallE Y Y).instantiate1 (.fvar (2 + 0) X) = .forallE Y Y := by cbv
  have hb : W P 2 (.tele actF progF 2 1 (0 + 1) ((ConLeche.Expr.forallE Y Y).instantiate1 (.fvar (2 + 0) X))
      [.inProgress] [Y] Y) := by
    rw [e]; exact teleCons2
  exact .teleCons (m₁ := 1) (a := X) (b := .forallE Y Y) (by omega) (holeX (2 + 0)) (Nat.le_refl _) hb

def rowNil : NestCtorNf := nestCtorNf ctx1 progF 2 [.zero] [X] nilCV [] Y
def rowCons : NestCtorNf := nestCtorNf ctx1 progF 2 [.zero] [X] consCV [X, Y] Y
def rowNode : NestCtorNf :=
  nestCtorNf ctx1 [] (ctx1.hiAt 0) (ctx1.lps.map .param) ctx1.params nodeC.1 [aTy] X

/-- The three rows the walk records: the root constructor and the container's two. -/
structure Rows (P : NestCtorNf → Prop) : Prop where
  nil : P rowNil
  cons : P rowCons
  node : P rowNode

theorem consCtor (R : Rows P) : W P 2 (.ctors actF progF 2 [.zero] [X] [uName] [Y] [(consCV, 2)]) := by
  refine .ctorsCons (m₁ := 2) (m₂ := 2) (crest := consCrest) (sv := sCons) (ks := [.recursive 0, .inProgress])
    (nds := [X, Y]) (cur := Y)
    (by cbv) consCrestEq inferCons R.cons (Nat.le_refl _) consTele (by cbv) (by cbv) (by cbv) (Nat.le_refl _) .ctorsNil

theorem ctorsLEq2 : ctorsL = [(nilCV, 0), (consCV, 2)] := by cbv

theorem ctorsAll (R : Rows P) : W P 2 (.ctors actF progF 2 [.zero] [X] [uName] [Y] ctorsL) := by
  rw [ctorsLEq2]
  exact .ctorsCons (m₁ := 2) (m₂ := 2) (crest := Y) (sv := s1) (ks := []) (nds := []) (cur := Y)
    (by cbv) nilCrest inferY R.nil (Nat.le_refl _) .teleNil (by cbv) (by cbv) (by cbv) (Nat.le_refl _) (consCtor R)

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

theorem frameWalk (R : Rows P) : W P 3 (.frame [] [] [.zero] [X] grp1) := by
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
    exact ctorsAll R

theorem argsA : aTy.getAppArgs = [X] := by cbv
theorem stackA : nestWalkStack ctx1 [] [X] = [] := by cbv

theorem whnfA : LiteralWhnf env1 aTy := by
  have found : env1.find? uName = some (.indInfo listInd.1 listInd.2) := listFound
  exact LiteralWhnf.indApp (args := [X]) found (by unfold NatOpName; decide) [.zero]

theorem contWalk (R : Rows P) : W P 4 (.field [] [] 1 0 aTy (.nested false) aTy) := by
  have := LiteralWalkP.cont (P := P) (env := env1) (ctx := ctx1) (n := 4) (m := 3) (act := []) (prog := [])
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
  · rw [argsA]; simp only [List.take_succ_cons, List.take_zero]; rw [stackA]; exact frameWalk R

theorem memCtors : p1.memberCtors = [[nodeC]] := by cbv

def sNode : ConLeche.Level := .imax s1 s1
theorem inferNode : LiteralInfer env1 1 nodeCrest (.sort sNode) := literalType_sound (fuel := 128) (by cbv)

theorem rootTeleWalk (R : Rows P) : W P 4 (.tele [] [] 1 1 0 nodeCrest [.nested false] [aTy] X) := by
  have e : X.instantiate1 (.fvar (1 + 0) aTy) = X := by cbv
  have hb : W P 4 (.tele [] [] 1 0 (0 + 1) (X.instantiate1 (.fvar (1 + 0) aTy)) [] [] X) := by
    rw [e]; exact .teleNil
  exact .teleCons (a := aTy) (b := X) (Nat.le_refl _) (contWalk R) (Nat.le_refl _) hb

theorem rootCtors (R : Rows P) : W P 5 (.ctors [] [] (ctx1.hiAt 0) (ctx1.lps.map .param) ctx1.params ctx1.names holes1 [nodeC]) := by
  refine .ctorsCons (m₁ := 4) (m₂ := 4) (crest := nodeCrest) (sv := sNode) (ks := [.nested false])
    (nds := [aTy]) (cur := X) (by cbv) nodeCrestEq ?_ R.node (by omega) ?_ (by cbv) (by cbv) (by cbv) (by omega) .ctorsNil
  · rw [hiAt0]; exact inferNode
  · rw [hiAt0]; exact rootTeleWalk R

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

theorem rootTele (R : Rows P) : RootTele P env1 ctx1 holes1 nodeC := by
  refine ⟨nodeCrest, 4, [.nested false], [aTy], X, nodeCrestEq, ?_, ?_⟩
  · rw [hiAt0]; exact rootTeleWalk R
  · exact rootAbs

theorem nodeUniform : nestUniformOk ctx1 nodeC.1 = true := by cbv

theorem rootCert (R : Rows P) : RootCert P env1 p1 [] holes1 where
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
    · exact rootCtors R
  fields := by
    intro cs hcs ctor hctor
    rw [memCtors] at hcs
    simp at hcs
    subst hcs
    simp at hctor
    subst hctor
    exact rootTele R

theorem rootRun (R : Rows P) : ∃ outs pos, checkBlockPositivity (pureOps .verified) env1 env1.find? p1 = .ok (outs, pos) ∧
    RInvP P pos [] := (rootCert R).run

def m0 : MemberShape := roseShape.members.head!
theorem mem0 : roseShape.members = [m0] := by cbv
theorem m0ctors : m0.ctors = [nodeC] := by cbv
theorem env1Eq : env1 = formerEnv listEnv roseShape s1 true := rfl
theorem p1Eq : p1 = roseShape.withSort s1 := rfl

theorem formerCert : FormerCert listEnv roseShape s1 [] where
  nonempty := by rw [mem0]; simp
  guards := by
    intro m hm; rw [mem0] at hm; simp at hm; subst hm
    refine ⟨by cbv, by cbv, by cbv, by cbv, by cbv, by cbv <;> simp, by cbv, by cbv, by cbv, by cbv⟩
  typed := by
    intro m hm; rw [mem0] at hm; simp at hm; subst hm
    exact ⟨_, literalType_sound (fuel := 128) (by cbv)⟩
  telescopes := by
    intro m hm; rw [mem0] at hm; simp at hm; subst hm
    exact ⟨[], by cbv⟩
  parameters := by cbv
  opened := by
    intro m hm; rw [mem0] at hm; simp at hm; subst hm
    exact ⟨_, by cbv⟩

def roseN : Name := Name.str .anonymous "Rose"
def aTy0 : ConLeche.Expr := .app (.const uName [.zero]) (.const roseN [])

theorem inferA0 : LiteralInfer env1 (0 + 0) aTy0 (.sort s1) := literalType_sound (fuel := 128) (by cbv)

theorem ctorLit : ∀ m ∈ roseShape.members, ∀ c ∈ m.ctors,
    CtorLiteral (formerEnv listEnv roseShape s1 true) (formerEnv listEnv roseShape s1 true) m.cvT.name
      roseShape.lps roseShape.nP m.nIdx s1 (roseShape.withSort s1).isProp roseShape.large m.cvT c.1 c.2 := by
  intro m hm c hc
  rw [mem0] at hm; simp at hm; subst hm
  rw [m0ctors] at hc; simp at hc; subst hc
  rw [← env1Eq]
  refine ⟨?_, ⟨_, literalType_sound (fuel := 128) (by cbv)⟩, ⟨[aTy0], .const roseN [], by cbv, by cbv, by cbv, by cbv⟩,
    ⟨[], nodeC.1.type, m0.cvT.type, [.fvar 0 aTy0], .const roseN [], by cbv, by cbv, by cbv, by cbv, by cbv, by cbv,
      ?_, ?_, ?_⟩⟩
  · refine ⟨by cbv, by cbv, by cbv, by cbv, by cbv, by cbv <;> simp, by cbv, by cbv, by cbv, by cbv⟩
  · intro x hx; simp at hx; subst hx; cbv
  · intro e he
    have d : (ConLeche.Expr.const roseN []).getAppArgs.drop roseShape.nP = [] := by cbv
    rw [d] at he; simp at he
  · intro k fv h
    cases k with
    | zero =>
      simp at h; subst h
      refine ⟨s1, inferA0, ?_, ?_⟩
      · intro _; cbv
      · intro hp
        have hF : (roseShape.withSort s1).isProp = false := by cbv
        rw [hF] at hp; exact absurd hp (by decide)
    | succ k => simp at h

def rd1 : ClassRead := (classRead p1.nP (classNPcOf p1 (mkFEnv env1)) p1.recs).getD default
theorem rdRead : classRead p1.nP (classNPcOf p1 (mkFEnv env1)) p1.recs = some rd1 := by cbv
def keyRose : ClassKey := ⟨roseN, [], []⟩
def keyList : ClassKey := ⟨uName, [.zero], [.const roseN []]⟩
theorem rdClasses : rd1.classes = [keyRose, keyList] := by cbv
theorem canonClasses : rd1.classes.map (classKeyCanon ([] : List ConLeche.Expr)) = [keyRose, keyList] := by
  rw [rdClasses]; cbv

def MRose : TargetMajor :=
  { ind := roseN, lvls := p1.lps.map .param, ds := ([] : List ConLeche.Expr).take p1.nP, nPc := p1.nP,
    nIdx := m0.nIdx, ctors := m0.ctors, member := some 0, pfvs := [] }
def MList : TargetMajor :=
  { ind := uName, lvls := [.zero], ds := [.const roseN []], nPc := 1, nIdx := 0, ctors := ctorsL,
    member := none, pfvs := [] }

theorem majorRose : MajorLiteral (mkFEnv env1) p1 [] keyRose MRose := by
  exact .member roseN [] [] 0 m0 (by cbv) (by cbv) (by cbv) (by cbv)

theorem majorList : MajorLiteral (mkFEnv env1) p1 [] keyList MList := by
  have found : (mkFEnv env1).find? uName = some (.indInfo listInd.1 listInd.2) := by cbv
  exact .outside uName [.zero] [.const roseN []] 1 ctorsL listInd.1 listInd.2 cty1 s1 (by cbv) (by decide)
    (by cbv) (by cbv) (by cbv) (by cbv) found (by cbv) (by cbv) (by cbv) (by cbv)

theorem pinsRose : PinsLiteral (mkFEnv env1) p1.nP MRose := by
  intro h; simp [MRose] at h

theorem pinsList : PinsLiteral (mkFEnv env1) p1.nP MList := by
  intro _
  have found : (mkFEnv env1).find? uName = some (.indInfo listInd.1 listInd.2) := by cbv
  have d0 : p1.nP = 0 := by cbv
  have arg : LiteralInfer (mkFEnv env1).env p1.nP (.const roseN []) (.sort s1) := by
    rw [d0]; have := literalType_sound (env := env1) (fuel := 128) (d := 0) (e := .const roseN []) (by cbv)
    exact this
  refine ⟨?_, listInd.1, listInd.2, found, by cbv, by cbv, ?_⟩
  · intro a ha; simp [MList] at ha; subst ha; exact ⟨_, arg⟩
  · have ty : listInd.1.type.instantiateLevelParams listInd.1.levelParams MList.lvls = .forallE (.sort s1) (.sort s1) := by
      cbv
    rw [ty]
    exact .cons _ _ _ _ arg (.nil _)

theorem classesCert : ClassesCert (formerEnv listEnv roseShape s1 true) (roseShape.withSort s1) [] rd1 [MRose, MList] where
  read := rdRead
  scopeKeys := by
    intro key hk; rw [rdClasses] at hk; simp at hk
    rcases hk with rfl | rfl <;> cbv
  majors := by
    rw [canonClasses]
    exact .cons ⟨majorRose, pinsRose⟩ (.cons ⟨majorList, pinsList⟩ .nil)
  members := by cbv

theorem seedsEq : classSeeds ((roseShape.withSort s1).nestCtx [] (formerEnv listEnv roseShape s1 true).find?) holes1
    [MRose, MList] = [(⟨uName, [.zero], [X]⟩, 1)] := by cbv

theorem seedCert (R : Rows P) : ∀ seed ∈ classSeeds ((roseShape.withSort s1).nestCtx [] (formerEnv listEnv roseShape s1 true).find?)
      holes1 [MRose, MList],
    SeedCert P (formerEnv listEnv roseShape s1 true)
      ((roseShape.withSort s1).nestCtx [] (formerEnv listEnv roseShape s1 true).find?) seed := by
  intro seed hs
  rw [seedsEq] at hs
  simp at hs
  subst hs
  refine ⟨0, cty1, 3, grp1, instU, rfl, frameWalk R, rfl, ?_⟩
  show 3 ≤ [X].foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack
  unfold fuelSlack
  decide

/-- **The whole first pass of the Rose block**, from the finite certificates: the actual
`checkBlockPass` succeeds with the formers' environment, the sorted block, the parameters, and the
classes read and resolved, and every row of its table satisfies any row predicate that the three
recorded rows satisfy. -/
theorem rosePassP (R : Rows P) : ∃ q, checkBlockPass (pureOps .verified) listEnv roseShape true = .ok q ∧
    q.env₁ = formerEnv listEnv roseShape s1 true ∧ q.p = roseShape.withSort s1 ∧ q.params = [] ∧
    q.rd = rd1 ∧ q.cls = [MRose, MList] ∧ ∀ e ∈ q.tbl.toList, P e :=
  pass_of_literal (P := P) (holes := holes1) true formerCert ctorLit classesCert (rootCert R) (seedCert R)

theorem rosePass : ∃ q, checkBlockPass (pureOps .verified) listEnv roseShape true = .ok q ∧
    q.env₁ = formerEnv listEnv roseShape s1 true ∧ q.p = roseShape.withSort s1 ∧ q.params = [] ∧
    q.rd = rd1 ∧ q.cls = [MRose, MList] ∧ ∀ e ∈ q.tbl.toList, True :=
  rosePassP (P := fun _ => True) ⟨trivial, trivial, trivial⟩

end VLean.FamilySoundness.NestedRoseLiteralPass
