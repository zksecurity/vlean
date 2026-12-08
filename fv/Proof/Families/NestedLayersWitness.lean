import Proof.Families.NestedLayersWalk
import Proof.Families.NestedRoseRawWitness
import Proof.Families.NestedRelaxedFactsCheck

/-!
# The actual-prefix raw certificate of the doubly nested `Layers` witness

The witness of the public `Layers` block over the preceding `UserList` context `userBefore`, with the
sources table `roseSources` kept: the class reading and classes, the walked data, the generator, the
generated recursor types and right-hand sides, the projection tables, and the gate configuration.
Every gate component is evaluated on this witness by `cbv`, the root and seed rows by the composed walk
of `NestedLayersRawWalk`; `relaxedGate_sound` then gives the full `RelaxedCertificate` at the preceding
history's own annotation identities. No checker run is a field.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLayers
open VLean.FamilySoundness.NestedRose (roseSources userBefore actualRoles rann rcd rprior roseGroups)
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicRootProducer VLean.FamilySoundness.NestedPublicWalkProducer
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedRelaxedGate
  VLean.FamilySoundness.NestedRelaxedGeometry VLean.FamilySoundness.NestedRelaxedPure
  VLean.FamilySoundness.NestedRelaxedValidator VLean.FamilySoundness.NestedRelaxedBuild
  VLean.FamilySoundness.NestedPublicRowCertificate
open VLean.Core.Admission

/-! ## The gate configuration and the witness -/

def rG : GateCfg := ⟨none, none, 24, 24, 8, 8, 8, 14, 1024, 8, 8⟩

set_option maxRecDepth 100000 in
theorem root_rows_eq : rrootRows =
    [rowAnil, rowBnil, rowBcons, rowAcons, rowNode, rowAnil, rowBnil, rowBcons, rowAcons] := by
  unfold rrootRows rowsA rootRow
  cbv

set_option maxRecDepth 100000 in
theorem seedA_rows_eq : rowsA = [rowAnil, rowBnil, rowBcons, rowAcons] := by
  unfold rowsA
  cbv

def rdata : List (List ConLeche.Expr) := [[rowNode.ty], [rowAnil.ty, rowAcons.ty], [rowBnil.ty, rowBcons.ty]]
set_option maxRecDepth 100000 in
theorem gen_isSome : (pubGenWithData rfe rshape [] rread rdata).isSome = true := by cbv
def rgen : ConLeche.ClassGen := (pubGenWithData rfe rshape [] rread rdata).get gen_isSome
theorem gen_eq : pubGenWithData rfe rshape [] rread rdata = some rgen := (Option.some_get gen_isSome).symm
attribute [local irreducible] rMs rgen
set_option maxRecDepth 100000 in
theorem gen_cls_len : rgen.cls.length = 3 := by unfold rgen; cbv

set_option maxRecDepth 100000 in
theorem tables_isSome : (ConLeche.blockTables rshape rshape.members).isSome = true := by cbv
def rtables : List ConLeche.ProjTable := (ConLeche.blockTables rshape rshape.members).get tables_isSome
theorem tables_eq : ConLeche.blockTables rshape rshape.members = some rtables := (Option.some_get tables_isSome).symm

def gtysQ : Option (List ConLeche.Expr) :=
  rshape.recs.zipIdx.mapM fun (_, r) => rread.recCls[r]?.bind fun c => ConLeche.classGenRecTy rgen c
set_option maxRecDepth 100000 in
theorem gtys_isSome : gtysQ.isSome = true := by unfold gtysQ rgen; cbv
def rgtys : List ConLeche.Expr := gtysQ.get gtys_isSome

def gensQ : Option (List (List ConLeche.Expr)) :=
  rshape.recs.zipIdx.mapM fun (rc, r) => rread.recCls[r]?.bind fun c => (rgen.ctors.getD c []).mapM fun x =>
    ConLeche.classGenRule rgen (ConLeche.classRecOf rread.recCls (generatedConsts rshape.recs rgtys))
      (rc.cvR.levelParams.map .param) c x
set_option maxRecDepth 100000 in
theorem gens_isSome : gensQ.isSome = true := by unfold gensQ rgtys gtysQ rgen; cbv
def rgens : List (List ConLeche.Expr) := gensQ.get gens_isSome

def rw : RelaxedWitness :=
  { sort := rsort, params := [], holes := rholes, read := rread, classes := rMs, gen := rgen,
    tables := rtables, data := rdata, gtys := rgtys, gens := rgens }

/-! ## The gate's components -/

set_option maxRecDepth 100000 in
theorem c_structureB : structureB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_indexNodupB : indexNodupB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_namesB : namesB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_originalNamesB : originalNamesB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_auxNamesB : auxNamesB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_boundsB : boundsB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_formerTelescopesB : formerTelescopesB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_recursiveFlagB : recursiveFlagB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_ctorHeadsB : ctorHeadsB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_originalMajorsB : originalMajorsB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_auxRulesB : auxRulesB block roseGroups rcd = true := by cbv
set_option maxRecDepth 100000 in
theorem c_ruleKeysB : ruleKeysB block = true := by cbv
set_option maxRecDepth 100000 in
theorem c_formersTypedB : formersTypedB block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_formersSortB : formersSortB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_parametersB : parametersB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_openedB : openedB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_indicesB : indicesB actualRoles block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_ctorsB : ctorsB actualRoles block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_classScopesB : classScopesB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_classCountB : classCountB rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_memberClassesB : memberClassesB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_rootSitesB : rootSitesB block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_nestedClassB : nestedClassB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_largeAllowedB : largeAllowedB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_slotsB : slotsB rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_kindsB : kindsB rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_minorsB : minorsB rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_recordsB : recordsB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_generatedLengthsB : generatedLengthsB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_streamTypedB : streamTypedB actualRoles block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_recursorKB : recursorKB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_ruleShapesB : ruleShapesB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_majorsFireB : majorsFireB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_ruleBindersB : ruleBindersB block rw = true := by cbv
set_option maxRecDepth 100000 in
theorem c_projectionsB : projectionsB block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_iotaB : iotaB block roseSources rw rG rann = true := by cbv
set_option maxRecDepth 100000 in
theorem c_generatedTypesB : generatedTypesB actualRoles block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_generatedRulesB : generatedRulesB actualRoles block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_streamTypesB : streamTypesB actualRoles block roseSources rw rG = true := by cbv
set_option maxRecDepth 100000 in
theorem c_streamRulesB : streamRulesB actualRoles block roseSources rw rG = true := by cbv

set_option maxRecDepth 100000 in
theorem c_rowsRoot : rowsGateB actualRoles block roseSources rw rG [rowAnil, rowBnil, rowBcons, rowAcons, rowNode, rowAnil, rowBnil, rowBcons, rowAcons] = true := by
  cbv
set_option maxRecDepth 100000 in
theorem c_rowsSeedA : rowsGateB actualRoles block roseSources rw rG [rowAnil, rowBnil, rowBcons, rowAcons] = true := by
  cbv
set_option maxRecDepth 100000 in
theorem c_rowsSeedB : rowsGateB actualRoles block roseSources rw rG [rowBnil, rowBcons] = true := by cbv

theorem rootB_of {before : Context} {groups : List SourceGroup} (roles : Roles) (p : PublicBlock)
    (src : Sources before groups) (w : RelaxedWitness) (G : GateCfg) {rows : List ConLeche.NestCtorNf}
    (h : rootCertB (walkCfg roles p src w G) G.gas G.mfuel (nselOf (shape p w.sort) w.params w.holes)
      (shape p w.sort) w.params w.holes = some rows)
    (hr : rowsGateB roles p src w G rows = true) : rootB roles p src w G = true := by
  unfold rootB
  rw [h]
  exact hr

theorem seedsB_of {before : Context} {groups : List SourceGroup} (roles : Roles) (p : PublicBlock)
    (src : Sources before groups) (w : RelaxedWitness) (G : GateCfg) {s t : ConLeche.NestKey × Nat}
    {rows rows' : List ConLeche.NestCtorNf}
    (hs : ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes = [s, t])
    (h : seedB (walkCfg roles p src w G) G.gas (seedFuelOf s) s = some rows)
    (hr : rowsGateB roles p src w G rows = true)
    (h' : seedB (walkCfg roles p src w G) G.gas (seedFuelOf t) t = some rows')
    (hr' : rowsGateB roles p src w G rows' = true) : seedsB roles p src w G = true := by
  unfold seedsB
  rw [hs]
  simp only [List.all_cons, List.all_nil, h, hr, h', hr', Bool.and_true]


theorem majorLitB_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?)
    (p : ConLeche.BlockShape) (params : List ConLeche.Expr) (key : ConLeche.ClassKey)
    (M : ConLeche.TargetMajor) :
    VLean.FamilySoundness.NestedRelaxedClasses.majorLitB fe₁ p params key M =
      VLean.FamilySoundness.NestedRelaxedClasses.majorLitB fe₂ p params key M := by
  simp only [VLean.FamilySoundness.NestedRelaxedClasses.majorLitB,
    VLean.FamilySoundness.NestedPublicFEnvCongr.targetCtorsOf_congr h, h]

theorem pinsAtB_congr {fe₁ fe₂ : ConLeche.FEnv} (h : fe₁.find? = fe₂.find?)
    (natSlot strSlot : Option Nat) (b : StageBundle) (nfuel ifuel d : Nat) (M : ConLeche.TargetMajor) :
    VLean.FamilySoundness.NestedRelaxedClasses.pinsAtB natSlot strSlot b nfuel ifuel fe₁ d M =
      VLean.FamilySoundness.NestedRelaxedClasses.pinsAtB natSlot strSlot b nfuel ifuel fe₂ d M := by
  simp only [VLean.FamilySoundness.NestedRelaxedClasses.pinsAtB, h]

theorem find_agree' : (ConLeche.mkFEnv roseSources.environment).find? = rfe.find? := find_agree

theorem classesB_eq {before : Context} {groups : List SourceGroup} (roles : Roles) (p : PublicBlock)
    (src : Sources before groups) (w : RelaxedWitness) (G : GateCfg) (fe : ConLeche.FEnv)
    (h : (ConLeche.mkFEnv src.environment).find? = fe.find?) :
    classesB roles p src w G =
      w.read.classes.zipIdx.all (fun (key, i) =>
        match w.classes[i]? with
        | some M =>
          VLean.FamilySoundness.NestedRelaxedClasses.majorLitB fe (shape p w.sort) w.params
              (ConLeche.classKeyCanon w.params key) M &&
            VLean.FamilySoundness.NestedRelaxedClasses.pinsAtB G.natSlot G.strSlot
              (formerBundle roles src p) G.nfuel G.ifuel fe (shape p w.sort).nP M
        | none => false) := by
  unfold classesB
  simp only [majorLitB_congr h, pinsAtB_congr h]
  rfl

open VLean.FamilySoundness.NestedRelaxedClasses in
set_option maxRecDepth 100000 in
theorem c_cls0 : (majorLitB rfe (shape block rw.sort) rw.params (ConLeche.classKeyCanon rw.params (rread.classes.getD 0 default))
      (rMs.getD 0 default) &&
    pinsAtB rG.natSlot rG.strSlot (formerBundle actualRoles roseSources block) rG.nfuel rG.ifuel rfe
      (shape block rw.sort).nP (rMs.getD 0 default)) = true := by
  unfold rw; cbv
open VLean.FamilySoundness.NestedRelaxedClasses in
set_option maxRecDepth 100000 in
theorem c_cls1 : (majorLitB rfe (shape block rw.sort) rw.params (ConLeche.classKeyCanon rw.params (rread.classes.getD 1 default))
      (rMs.getD 1 default) &&
    pinsAtB rG.natSlot rG.strSlot (formerBundle actualRoles roseSources block) rG.nfuel rG.ifuel rfe
      (shape block rw.sort).nP (rMs.getD 1 default)) = true := by
  unfold rw; cbv

open VLean.FamilySoundness.NestedRelaxedClasses in
set_option maxRecDepth 100000 in
theorem c_cls2 : (majorLitB rfe (shape block rw.sort) rw.params (ConLeche.classKeyCanon rw.params (rread.classes.getD 2 default))
      (rMs.getD 2 default) &&
    pinsAtB rG.natSlot rG.strSlot (formerBundle actualRoles roseSources block) rG.nfuel rG.ifuel rfe
      (shape block rw.sort).nP (rMs.getD 2 default)) = true := by
  unfold rw; cbv

theorem classesB_of {before : Context} {groups : List SourceGroup} (roles : Roles) (p : PublicBlock)
    (src : Sources before groups) (w : RelaxedWitness) (G : GateCfg) (fe : ConLeche.FEnv)
    (h : (ConLeche.mkFEnv src.environment).find? = fe.find?)
    (hlen : w.read.classes.length ≤ w.classes.length)
    (hall : ∀ (i : Nat) key M, w.read.classes[i]? = some key → w.classes[i]? = some M →
      (VLean.FamilySoundness.NestedRelaxedClasses.majorLitB fe (shape p w.sort) w.params
          (ConLeche.classKeyCanon w.params key) M &&
        VLean.FamilySoundness.NestedRelaxedClasses.pinsAtB G.natSlot G.strSlot
          (formerBundle roles src p) G.nfuel G.ifuel fe (shape p w.sort).nP M) = true) :
    classesB roles p src w G = true := by
  rw [classesB_eq roles p src w G fe h]
  apply List.all_eq_true.mpr
  rintro ⟨key, i⟩ mem
  have hk : w.read.classes[i]? = some key := List.mk_mem_zipIdx_iff_getElem?.mp mem
  have hi : i < w.read.classes.length := by
    rcases Nat.lt_or_ge i w.read.classes.length with hc | hc
    · exact hc
    · simp [List.getElem?_eq_none hc] at hk
  obtain ⟨M, hM⟩ : ∃ M, w.classes[i]? = some M := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hlen)⟩
  simp only [hM]
  exact hall i key M hk hM

set_option maxRecDepth 100000 in
theorem rread_len : rread.classes.length = 3 := by cbv
set_option maxRecDepth 100000 in
theorem rMs_len : rMs.length = 3 := by unfold rMs; cbv

theorem c_classesB : classesB actualRoles block roseSources rw rG = true := by
  refine classesB_of actualRoles block roseSources rw rG rfe find_agree' ?_ ?_
  · show rread.classes.length ≤ rMs.length
    rw [rread_len, rMs_len]; exact Nat.le_refl _
  · intro i key M hk hM
    have hk' : rread.classes[i]? = some key := hk
    have hM' : rMs[i]? = some M := hM
    rw [list3 rread.classes rread_len] at hk'
    rw [list3 rMs rMs_len] at hM'
    rcases i with _ | _ | _ | i
    · simp at hk' hM'; subst hk' hM'; exact c_cls0
    · simp at hk' hM'; subst hk' hM'; exact c_cls1
    · simp at hk' hM'; subst hk' hM'; exact c_cls2
    · simp at hk'

theorem rw_walkCfg : walkCfg actualRoles block roseSources rw rG = rcfg := rfl

theorem root_rows_h : rootCertB (walkCfg actualRoles block roseSources rw rG) rG.gas rG.mfuel
    (nselOf (shape block rw.sort) rw.params rw.holes) (shape block rw.sort) rw.params rw.holes =
    some [rowAnil, rowBnil, rowBcons, rowAcons, rowNode, rowAnil, rowBnil, rowBcons, rowAcons] := by
  rw [rw_walkCfg]
  exact root_eq.trans (congrArg some root_rows_eq)

theorem c_rootB : rootB actualRoles block roseSources rw rG = true :=
  rootB_of actualRoles block roseSources rw rG root_rows_h c_rowsRoot

set_option maxRecDepth 100000 in
theorem gen_cls_eq : rgen.cls = rMs := by unfold rgen rMs; cbv

theorem rw_seeds : ConLeche.classSeeds (relaxedCtx roseSources block rw) rw.holes rw.classes = [rseedA, rseedB] := by
  have e1 : relaxedCtx roseSources block rw = rctx := by unfold rw; rfl
  have e2 : rw.holes = rholes := by unfold rw; rfl
  have e3 : rw.classes = rMs := by unfold rw; rfl
  rw [e1, e2, e3]
  exact seeds_eq

set_option maxRecDepth 100000 in
theorem seedA_fuel : seedFuelOf rseedA = 1026 := by cbv
set_option maxRecDepth 100000 in
theorem seedB_fuel : seedFuelOf rseedB = 1025 := by cbv

theorem seedA_rows_h : seedB (walkCfg actualRoles block roseSources rw rG) rG.gas (seedFuelOf rseedA) rseedA =
    some [rowAnil, rowBnil, rowBcons, rowAcons] := by
  rw [rw_walkCfg, seedA_fuel]
  exact seedA_eq.trans (congrArg some seedA_rows_eq)

theorem seedB_rows_h : seedB (walkCfg actualRoles block roseSources rw rG) rG.gas (seedFuelOf rseedB) rseedB =
    some [rowBnil, rowBcons] := by
  rw [rw_walkCfg, seedB_fuel]
  exact seedB_eq

theorem c_seedsB : seedsB actualRoles block roseSources rw rG = true :=
  seedsB_of actualRoles block roseSources rw rG rw_seeds seedA_rows_h c_rowsSeedA seedB_rows_h c_rowsSeedB

theorem gate_of {before : Context} {groups : List SourceGroup} (roles : Roles)
    (annotations : Nat → Option Nat) (p : PublicBlock) (src : Sources before groups) (w : RelaxedWitness)
    (G : GateCfg) (cd : Nat → Nat → Nat → Bool)
    (h0 : structureB p = true)
    (h1 : indexNodupB p = true)
    (h2 : namesB p = true)
    (h3 : originalNamesB p = true)
    (h4 : auxNamesB p = true)
    (h5 : boundsB p = true)
    (h6 : formerTelescopesB p = true)
    (h7 : recursiveFlagB p = true)
    (h8 : ctorHeadsB p = true)
    (h9 : originalMajorsB p = true)
    (h10 : auxRulesB p groups cd = true)
    (h11 : ruleKeysB p = true)
    (h12 : formersTypedB p src w G = true)
    (h13 : formersSortB p w = true)
    (h14 : parametersB p w = true)
    (h15 : openedB p w = true)
    (h16 : indicesB roles p src w G = true)
    (h17 : ctorsB roles p src w G = true)
    (h18 : classScopesB p w = true)
    (h19 : classCountB w = true)
    (h20 : classesB roles p src w G = true)
    (h21 : memberClassesB p w = true)
    (h22 : rootSitesB p src w G = true)
    (h23 : rootB roles p src w G = true)
    (h24 : seedsB roles p src w G = true)
    (h25 : nestedClassB p w = true)
    (h26 : largeAllowedB p w = true)
    (h27 : slotsB w = true)
    (h28 : kindsB w = true)
    (h29 : minorsB w = true)
    (h30 : recordsB p w = true)
    (h31 : generatedLengthsB p w = true)
    (h32 : streamTypedB roles p src w G = true)
    (h33 : generatedTypesB roles p src w G = true)
    (h34 : generatedRulesB roles p src w G = true)
    (h35 : recursorKB p w = true)
    (h36 : ruleShapesB p w = true)
    (h37 : majorsFireB p w = true)
    (h38 : ruleBindersB p w = true)
    (h39 : streamTypesB roles p src w G = true)
    (h40 : streamRulesB roles p src w G = true)
    (h41 : projectionsB p src w G = true)
    (h42 : iotaB p src w G annotations = true)
    : relaxedGateB roles annotations p src w G cd = true := by
  unfold relaxedGateB
  simp only [List.all_cons, List.all_nil, id, Bool.and_true, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42]

theorem layers_gate : relaxedGateB actualRoles rann block roseSources rw rG rcd = true :=
  gate_of actualRoles rann block roseSources rw rG rcd
    c_structureB
    c_indexNodupB
    c_namesB
    c_originalNamesB
    c_auxNamesB
    c_boundsB
    c_formerTelescopesB
    c_recursiveFlagB
    c_ctorHeadsB
    c_originalMajorsB
    c_auxRulesB
    c_ruleKeysB
    c_formersTypedB
    c_formersSortB
    c_parametersB
    c_openedB
    c_indicesB
    c_ctorsB
    c_classScopesB
    c_classCountB
    c_classesB
    c_memberClassesB
    c_rootSitesB
    c_rootB
    c_seedsB
    c_nestedClassB
    c_largeAllowedB
    c_slotsB
    c_kindsB
    c_minorsB
    c_recordsB
    c_generatedLengthsB
    c_streamTypedB
    c_generatedTypesB
    c_generatedRulesB
    c_recursorKB
    c_ruleShapesB
    c_majorsFireB
    c_ruleBindersB
    c_streamTypesB
    c_streamRulesB
    c_projectionsB
    c_iotaB


/-! ## The certificate -/

open VLean.FamilySoundness.NestedPublicSourceCertificate in
theorem layers_entries : Entries userBefore.1 rG :=
  ⟨fun s h => by simp [rG] at h, fun s h => by simp [rG] at h⟩

theorem layers_fresh : ∀ c ∈ block.constants, userBefore.1.slotPrivate c.index = false ∧
    ∀ u t q, ¬userBefore.1.constType c.index u t q := by
  intro c hc
  have hidx : block.constants.map (·.index) = [4, 5, 6, 7, 8] := by decide
  have hc4 : c.index ∈ [4, 5, 6, 7, 8] := hidx ▸ List.mem_map_of_mem (f := (·.index)) hc
  have big : 4 ≤ c.index := by simp at hc4; omega
  refine ⟨?_, fun u t q h => ?_⟩
  · show ((TermAdmission.UserListElimination.block.entries.find? fun e => e.constant.index == c.index).map
        fun _ => false).getD (empty.1.slotPrivate c.index) = false
    have hn : (TermAdmission.UserListElimination.block.entries.find? fun e => e.constant.index == c.index) = none := by
      rw [List.find?_eq_none]
      intro e he
      have hi : TermAdmission.UserListElimination.block.entries.map (fun (x : Entry) => x.constant.index) = [0, 1, 2, 3] := by decide
      have := hi ▸ List.mem_map_of_mem (f := fun (x : Entry) => x.constant.index) he
      simp at this
      simp
      omega
    rw [hn]
    rfl
  · rcases h with h | ⟨e, he, hidx', -⟩
    · exact h
    · have hi : TermAdmission.UserListElimination.block.entries.map (fun (x : Entry) => x.constant.index) = [0, 1, 2, 3] := by decide
      have := hi ▸ List.mem_map_of_mem (f := fun (x : Entry) => x.constant.index) he
      simp at this
      omega

theorem layers_hcd : ∀ i np nf, rcd i np nf = true → ∃ q, userBefore.2.ctorData i np nf q := by
  intro i np nf h
  simp only [rcd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact ⟨0, Or.inr ⟨_, .head _, _, .head _, rfl, rfl, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨_, .head _, _, .tail _ (.head _), rfl, rfl, rfl⟩⟩

theorem layers_hgen : pubGenWithData (ConLeche.mkFEnv roseSources.environment) (shape block rw.sort) rw.params
    rw.read rw.data = some rw.gen := by
  rw [VLean.FamilySoundness.NestedPublicFEnvCongr.pubGenWithData_congr find_agree']
  exact gen_eq

theorem layers_certificate :
    RelaxedCertificate actualRoles rann roseGroups userBefore block roseSources rw
      (block.published userBefore actualRoles) :=
  relaxedGate_sound actualRoles rann block roseSources rw rG rcd layers_entries
    (VLean.FamilySoundness.NestedPublicSourceCertificate.headSupport_beforeBundle roseSources block)
    (VLean.FamilySoundness.NestedPublicSourceCertificate.headSupport_formerBundle actualRoles roseSources block)
    (VLean.FamilySoundness.NestedPublicSourceCertificate.headSupport_ctorRowBundle actualRoles roseSources block)
    (VLean.FamilySoundness.NestedPublicSourceCertificate.headSupport_ctorRecBundle actualRoles roseSources block)
    (VLean.FamilySoundness.NestedPublicSourceCertificate.headSupport_rulesBundle actualRoles roseSources block rw)
    layers_fresh layers_hcd read_eq' layers_hgen gen_cls_eq.symm tables_eq layers_gate

theorem roseGroups_prior : roseGroups = sourceGroups rprior := rfl

/-- **The full raw certificate of the doubly nested `Layers` witness at the preceding history's own parameters**: the
source groups and annotation identities are those of the history `rprior`, the context is the actual
`userBefore`, the sources are the actual table. -/
theorem layers_certificate_prior :
    RelaxedCertificate actualRoles (Reserved.annotations (canonical rprior)) (sourceGroups rprior)
      userBefore block (roseSources : Sources userBefore (sourceGroups rprior)) rw
      (block.published userBefore actualRoles) :=
  layers_certificate

/-- The certificate in the shape `SmallBasis.extendPublicNested` takes: the roles and annotation
identities are the canonical ones of the preceding history `rprior`. -/
theorem layers_certificate_extension :
    RelaxedCertificate (Reserved.roles (canonical rprior)) (Reserved.annotations (canonical rprior))
      (sourceGroups rprior) userBefore block (roseSources : Sources userBefore (sourceGroups rprior)) rw
      (block.published userBefore (Reserved.roles (canonical rprior))) :=
  layers_certificate

end VLean.FamilySoundness.NestedLayers
