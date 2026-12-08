import Proof.Families.NestedRoseLiteralPass
import Proof.Families.NestedLiteralOwn
import Proof.Families.NestedLiteralRules

/-!
# The Rose block's finite certificate, and the declaration check from it

The generator input `g1` is the public generator's output at the constructors' environment, the
classes are `Ms1` (the member `Rose` and the outside class `UserList [Rose]`), and every field of the
generator, stream, projection, index and iota certificates is a computed equality, a `literalType`
derivation or a syntactic scoping fact of the actual source block. Nothing runs the checker stage as a
premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRoseBlockCert
open ConLeche VLean.FamilySoundness.NestedRose VLean.FamilySoundness.NestedLiteralBlock VLean.FamilySoundness.NestedPublicGenerator
  VLean.FamilySoundness.NestedLiteralStream VLean.FamilySoundness.NestedLiteralMatching VLean.FamilySoundness.NestedLiteralPass
  VLean.FamilySoundness.NestedRoseLiteralPass VLean.FamilySoundness.NestedPublicRows VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLiteralCtors VLean.FamilySoundness.NestedLiteralFormers VLean.FamilySoundness.NestedLiteralMajors
  VLean.FamilySoundness.NestedLiteralFinish VLean.FamilySoundness.NestedAliasCompare
open VLean.Families.NestedGeneratedRule (ER)

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option cbv.maxSteps 8000000

def cenv : Env := ctorEnv listEnv roseShape s1
def fe1 : FEnv := mkFEnv cenv
def gDefault : ClassGen := ⟨0, [], [], [], [], [], .zero, []⟩
def g1 : ClassGen := (pubGen fe1 (roseShape.withSort s1) [] rd1).getD gDefault
def pS : BlockShape := roseShape.withSort s1

theorem gen1 : pubGen fe1 pS [] rd1 = some g1 := by cbv
theorem isRec1 : blockIsRec roseShape = true := by cbv

def xA : ClassCtor := (g1.ctors.getD 0 []).getD 0 default
def xB : ClassCtor := (g1.ctors.getD 1 []).getD 0 default
def xC : ClassCtor := (g1.ctors.getD 1 []).getD 1 default
theorem ctorsEq : g1.ctors = [[xA], [xB, xC]] := by cbv

theorem mem_ctors (c : Nat) (x : ClassCtor) (h : x ∈ g1.ctors.getD c []) :
    (c = 0 ∧ x = xA) ∨ (c = 1 ∧ x = xB) ∨ (c = 1 ∧ x = xC) := by
  rw [List.getD_eq_getElem?_getD, ctorsEq] at h
  match c, h with
  | 0, h => simp at h; exact Or.inl ⟨rfl, h⟩
  | 1, h => simp at h; rcases h with h | h
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
  | c + 2, h => simp at h

theorem slotOk : ∀ (c : Nat) (x : ClassCtor), x ∈ g1.ctors.getD c [] →
    ∃ s' ihs, classMinorSlot (m := CheckM) rd1 c x.cv.name = .ok (s', ihs) := by
  intro c x h
  rcases mem_ctors c x h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, by cbv⟩
  · exact ⟨_, _, by cbv⟩
  · exact ⟨_, _, by cbv⟩

def rc0 : RecShape := pS.recs.getD 0 default
def rc1 : RecShape := pS.recs.getD 1 default
theorem recsEq : pS.recs = [rc0, rc1] := by cbv
theorem recClsEq : rd1.recCls = [0, 1] := by cbv

theorem mem_recs (r : Nat) (rc : RecShape) (c : Nat) (h1 : pS.recs[r]? = some rc)
    (h2 : rd1.recCls[r]? = some c) : (r = 0 ∧ rc = rc0 ∧ c = 0) ∨ (r = 1 ∧ rc = rc1 ∧ c = 1) := by
  rw [recsEq] at h1; rw [recClsEq] at h2
  match r, h1, h2 with
  | 0, h1, h2 => simp at h1 h2; exact Or.inl ⟨rfl, h1.symm, h2.symm⟩
  | 1, h1, h2 => simp at h1 h2; exact Or.inr ⟨rfl, h1.symm, h2.symm⟩
  | r + 2, h1, h2 => simp at h1

theorem recConsts : ∀ rc ∈ pS.recs,
    ConstantSyntax cenv rc.cvR ∧ ∃ u, LiteralInfer cenv 0 rc.cvR.type (.sort u) := by
  intro rc h
  rw [recsEq] at h; simp at h
  rcases h with rfl | rfl
  · exact ⟨⟨by cbv, by cbv, by cbv, by cbv, by cbv, by cbv <;> simp, by cbv, by cbv, by cbv, by cbv⟩,
      _, literalType_sound (fuel := 128) (by cbv)⟩
  · exact ⟨⟨by cbv, by cbv, by cbv, by cbv, by cbv, by cbv <;> simp, by cbv, by cbv, by cbv, by cbv⟩,
      _, literalType_sound (fuel := 128) (by cbv)⟩

theorem recTypes : ∀ (r : Nat) rc c, pS.recs[r]? = some rc → rd1.recCls[r]? = some c →
    (rc.tgt = (g1.cls.getD c default).member.getD pS.k ∧ rc.rP = g1.nP + g1.slots.length ∧
      rc.mI = rc.rP + (g1.cls.getD c default).nIdx) ∧ classGenRecTy g1 c = some rc.cvR.type := by
  intro r rc c h1 h2
  rcases mem_recs r rc c h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨by cbv, by cbv⟩
  · exact ⟨by cbv, by cbv⟩

def RuleBools (feT feR : FEnv) (cvR : ConstantVal) (n : Nat) (gen : ConLeche.Expr) : Bool :=
  gen.looseBVarsBounded 0 && !gen.hasFvar && gen.allLevelParamsDefined cvR.levelParams &&
    gen.constsResolveF feR &&
    (match gen.stripLams n with
     | some (rbs, _) => rbs.all (·.constsResolveF feT)
     | none => false)

theorem ruleSyntax_of_bools {feT feR : FEnv} {cvR : ConstantVal} {n : Nat} {gen : ConLeche.Expr}
    (h : RuleBools feT feR cvR n gen = true) : RuleSyntax feT feR cvR n gen := by
  unfold RuleBools at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h
  refine ⟨b1, b2, b3, b4, ?_⟩
  cases hs : gen.stripLams n with
  | none => rw [hs] at b5; simp at b5
  | some q =>
    rw [hs] at b5
    exact ⟨q.1, q.2, rfl, List.all_eq_true.mp b5⟩

def ra : RecRule := rc0.rules.getD 0 default
def rb : RecRule := rc1.rules.getD 0 default
def rcc : RecRule := rc1.rules.getD 1 default
theorem rules0 : rc0.rules = [ra] := by cbv
theorem rules1 : rc1.rules = [rb, rcc] := by cbv

abbrev feR1 : FEnv := classFeR pS g1.cls (pS.recs.map (·.cvR)) rd1.recCls (mkFEnv cenv)

theorem recRules : ∀ (r : Nat) rc c, pS.recs[r]? = some rc → rd1.recCls[r]? = some c →
    RulesCertified (mkFEnv cenv) feR1 g1 (classRecOf rd1.recCls (pS.recs.map (·.cvR))) rc c := by
  intro r rc c h1 h2
  rcases mem_recs r rc c h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨by cbv, ?_⟩
    intro j x rule hx hr
    rw [rules0] at hr
    have hxs : (g1.ctors.getD 0 []) = [xA] := by cbv
    rw [hxs] at hx
    cases j with
    | succ j => simp at hx
    | zero =>
      simp at hx hr
      subst hx hr
      refine ⟨by cbv, ruleSyntax_of_bools (by cbv), _, literalType_sound (fuel := 128) (by cbv)⟩
  · refine ⟨by cbv, ?_⟩
    intro j x rule hx hr
    rw [rules1] at hr
    have hxs : (g1.ctors.getD 1 []) = [xB, xC] := by cbv
    rw [hxs] at hx
    match j, hx, hr with
    | 0, hx, hr =>
      simp at hx hr; subst hx hr
      exact ⟨by cbv, ruleSyntax_of_bools (by cbv), _, literalType_sound (fuel := 128) (by cbv)⟩
    | 1, hx, hr =>
      simp at hx hr; subst hx hr
      exact ⟨by cbv, ruleSyntax_of_bools (by cbv), _, literalType_sound (fuel := 128) (by cbv)⟩
    | j + 2, hx, hr => simp at hx

theorem kindsOk : ∀ (c : Nat) (x : ClassCtor), x ∈ g1.ctors.getD c [] → x.kinds.length = x.nF := by
  intro c x h
  rcases mem_ctors c x h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cbv

def Ms1 : List TargetMajor := [MRose, MList]

theorem genCert : GenCert listEnv roseShape s1 [] rd1 Ms1 g1 where
  gen := gen1
  nested := by cbv
  large := Or.inr (by cbv)
  classes := by cbv
  slot := slotOk
  kinds := kindsOk
  minors := by cbv
  records := by cbv
  consts := recConsts
  types := recTypes
  rules := recRules

theorem streamCert : StreamCert roseShape s1 rd1 Ms1 where
  isK := by
    intro r rc c h1 h2
    rcases mem_recs r rc c h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cbv
  shape := by
    intro r rc c h1 h2
    rcases mem_recs r rc c h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cbv
  major := by
    intro r rc c h1 h2
    rcases mem_recs r rc c h1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cbv
  binders := by
    intro rc h r hr
    have h' : rc ∈ pS.recs := h
    rw [recsEq] at h'; simp at h'
    rcases h' with rfl | rfl
    · rw [rules0] at hr; simp at hr; subst hr; cbv
    · rw [rules1] at hr; simp at hr; rcases hr with rfl | rfl <;> cbv

theorem rulePartsLiteral_of_reads {find? : Name → Option ConstantInfo} {cv : ConstantVal}
    {major pre i : Nat} {rl : RecRule} (h : ruleReadsB find? cv major pre i rl = true) :
    RulePartsLiteral find? cv major pre i rl := by
  unfold ruleReadsB at h
  split at h
  · rename_i p' cvj cnP a b hm hf
    split at h
    · rename_i p hp
      exact ⟨⟨cvj, cnP, a, b, p', p, hm, hf, hp, h⟩⟩
    · simp at h
  · simp at h

def Q1 : List ProjTable := (blockTables roseShape roseShape.members).getD []
theorem tables1 : blockTables roseShape roseShape.members = some Q1 := by cbv
def t0 : ProjTable := Q1.head!
theorem Q1eq : Q1 = [t0] := by cbv

def dEnv : Env := listEnv.pushDelta (blockConstants roseShape) Q1

theorem iota1 : ∀ rc ∈ roseShape.recs, ∀ i rl, rc.rules[i]? = some rl →
    RulePartsLiteral dEnv.find? rc.cvR rc.mI rc.rP i {rl with fire := recFire roseShape rc} := by
  intro rc h i rl hr
  have h' : rc ∈ pS.recs := h
  rw [recsEq] at h'; simp at h'
  rcases h' with rfl | rfl
  · rw [rules0] at hr
    cases i with
    | succ i => simp at hr
    | zero => simp at hr; subst hr; exact rulePartsLiteral_of_reads (by cbv)
  · rw [rules1] at hr
    match i, hr with
    | 0, hr => simp at hr; subst hr; exact rulePartsLiteral_of_reads (by cbv)
    | 1, hr => simp at hr; subst hr; exact rulePartsLiteral_of_reads (by cbv)
    | i + 2, hr => simp at hr

theorem nodup1 : (roseShape.allCtors.map (·.1.name)).Nodup ∧ roseShape.memberNames.Nodup := by
  constructor <;> (cbv <;> simp)

theorem bools1 : boolTrueName ∉ roseShape.memberNames ∧ boolFalseName ∉ roseShape.memberNames := by
  constructor <;> (cbv; intro h; have h' : _ ∈ [Name.anonymous.str "Rose"] := h; simp at h')

theorem indices1 : ∀ m ∈ roseShape.members, ∃ tfvs trest,
    openPisAtFvars ((roseShape.withSort s1).nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest) ∧
      IndicesLiteral (formerEnv listEnv roseShape s1 (blockIsRec roseShape)) (roseShape.withSort s1).nP tfvs := by
  intro m hm; rw [mem0] at hm; simp at hm; subst hm
  refine ⟨[], m0.cvT.type, by cbv, ?_⟩
  intro k fv h; simp at h

theorem proj1 : ∀ t ∈ Q1, ProjectionLiteral cenv t := by
  intro t h; rw [Q1eq] at h; simp at h; subst h
  exact ⟨by cbv, by cbv, by cbv, by cbv⟩

def pairsCheck (absM : ConLeche.Expr → ConLeche.Expr) (pfvs : List ConLeche.Expr) :
    List ConLeche.Expr → List ConLeche.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) && decide (b.fvarB ≤ pfvs.length) &&
      absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) && pairsCheck absM pfvs as bs
  | _, _ => false

theorem pairsLit_of_check {env : Env} {absM : ConLeche.Expr → ConLeche.Expr} {pfvs : List ConLeche.Expr} :
    ∀ {as bs : List ConLeche.Expr}, pairsCheck absM pfvs as bs = true → PairsLit env absM pfvs as bs
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [pairsCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact .cons ⟨by simpa using h1, by simpa using h2, h3, h4, Or.inl h5⟩ (pairsLit_of_check h6)
  | [], _ :: _, h => by simp [pairsCheck] at h
  | _ :: _, [], h => by simp [pairsCheck] at h

theorem keyMatch_of_check {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {M : TargetMajor}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    (h1 : Level.isEquivList M.lvls us = some true)
    (h2 : pairsCheck (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length))
      M.pfvs M.ds ds = true) : KeyMatchLiteral env p formerTys M us ds :=
  ⟨h1, pairsLit_of_check h2⟩

theorem imp_of_false {b : Bool} {Q : Prop} (hb : b = false) : b = true → Q := fun h => by
  rw [hb] at h; exact absurd h (by decide)

def RowA (e : NestCtorNf) : Prop := ∀ M ∈ Ms1, M.ctors.any (·.1.name == e.ctor) = true →
      KeyMatchLiteral cenv pS (pS.formers.map (·.type)) M e.lvls e.ds

theorem rowA_of (e : NestCtorNf)
    (hR : MRose.ctors.any (·.1.name == e.ctor) = true → KeyMatchLiteral cenv pS (pS.formers.map (·.type)) MRose e.lvls e.ds)
    (hL : MList.ctors.any (·.1.name == e.ctor) = true → KeyMatchLiteral cenv pS (pS.formers.map (·.type)) MList e.lvls e.ds) :
    RowA e := by
  intro M hM
  simp [Ms1] at hM
  rcases hM with rfl | rfl
  · exact hR
  · exact hL

theorem rowA_node : RowA rowNode := rowA_of rowNode (fun _ => keyMatch_of_check (by cbv) (by cbv)) (imp_of_false (by cbv))
theorem rowA_nil : RowA rowNil := rowA_of rowNil (imp_of_false (by cbv)) (fun _ => keyMatch_of_check (by cbv) (by cbv))
theorem rowA_cons : RowA rowCons := rowA_of rowCons (imp_of_false (by cbv)) (fun _ => keyMatch_of_check (by cbv) (by cbv))

abbrev fTys : List ConLeche.Expr := pS.formers.map (·.type)

theorem name_ne {a b : Name} (h : (a == b) = false) : a = b → False := fun e => by
  subst e; simp at h

-- the node row against the node constructor
theorem matchNode : RowMatchLiteral cenv pS fTys g1 xA rowNode := by
  intro i t tele h
  have hk : xA.kinds = [.recursive 1 0] := by cbv
  rw [hk] at h
  match i, h with
  | 0, h =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hW : canonLeaf (pS.nP + pS.k) xA.nF rowNode.ty 0 0 =
        some ((canonLeaf (pS.nP + pS.k) xA.nF rowNode.ty 0 0).getD ([], default)) := by cbv
    refine ⟨_, _, [.zero], hW, by cbv, keyMatch_of_check (by cbv) (by cbv)⟩
  | i + 1, h => simp at h

theorem matchNil : RowMatchLiteral cenv pS fTys g1 xB rowNil := by
  intro i t tele h
  have hk : xB.kinds = [] := by cbv
  rw [hk] at h
  simp at h

theorem matchCons : RowMatchLiteral cenv pS fTys g1 xC rowCons := by
  intro i t tele h
  have hk : xC.kinds = [.recursive 0 0, .recursive 1 0] := by cbv
  rw [hk] at h
  match i, h with
  | 0, h =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hW : canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 0 0 =
        some ((canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 0 0).getD ([], default)) := by cbv
    refine ⟨_, _, [], hW, by cbv, keyMatch_of_check (by cbv) (by cbv)⟩
  | 1, h =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hW : canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 1 0 =
        some ((canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 1 0).getD ([], default)) := by cbv
    refine ⟨_, _, [.zero], hW, by cbv, keyMatch_of_check (by cbv) (by cbv)⟩
  | i + 2, h => simp at h

theorem rowP_of {c : Nat} {x : ClassCtor} {e : NestCtorNf} {s0 : Nat} {ihs0 : List (Nat × Nat)}
    {W : List ConLeche.Expr × ConLeche.Expr}
    (hc : e.ctor = x.cv.name)
    (htele : teleRelB (specsOf g1 x) (ER x.tyD) (ER e.ty) = true)
    (hslot : classMinorSlot (m := CheckM) rd1 c x.cv.name = .ok (s0, ihs0))
    (hopen : openPisAtFvars x.nF e.ty (pS.nP + pS.k) = some W)
    (hkinds : classFieldsOf (m := CheckM) pS x.cv.name ihs0 0 W.1 = .ok x.kinds)
    (hleaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
      ∃ bs l us, canonLeaf (pS.nP + pS.k) x.nF e.ty i tele = some (bs, l) ∧
        l.getAppFn = .const (g1.cls.getD t default).ind us ∧
        (ConLeche.Expr.mkAppN (.const (g1.cls.getD t default).ind us)
          (l.getAppArgs.take (g1.cls.getD t default).nPc)).nestOcc pS.memberNames 0 0 = true) :
    RowP pS g1 rd1 c x e :=
  ⟨hc, htele, fun s ihs h => by
    rw [hslot] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨W.1, W.2, hopen, hkinds⟩, hleaf⟩

def slotOf (c : Nat) (n : Name) : Nat × List (Nat × Nat) :=
  match classMinorSlot (m := CheckM) rd1 c n with
  | .ok v => v
  | .error _ => (0, [])

theorem rowP_node : RowP pS g1 rd1 0 xA rowNode := by
  refine rowP_of (s0 := (slotOf 0 xA.cv.name).1) (ihs0 := (slotOf 0 xA.cv.name).2)
    (W := (openPisAtFvars xA.nF rowNode.ty (pS.nP + pS.k)).getD ([], default)) (by cbv) (by cbv) ?_ (by cbv) (by cbv) ?_
  · have : classMinorSlot (m := CheckM) rd1 0 xA.cv.name = .ok (slotOf 0 xA.cv.name) := by cbv
    exact this
  · intro i t tele h
    have hk : xA.kinds = [.recursive 1 0] := by cbv
    rw [hk] at h
    match i, h with
    | 0, h =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hW : canonLeaf (pS.nP + pS.k) xA.nF rowNode.ty 0 0 =
          some ((canonLeaf (pS.nP + pS.k) xA.nF rowNode.ty 0 0).getD ([], default)) := by cbv
      exact ⟨_, _, [.zero], hW, by cbv, by cbv⟩
    | i + 1, h => simp at h

theorem rowP_nil : RowP pS g1 rd1 1 xB rowNil := by
  refine rowP_of (s0 := (slotOf 1 xB.cv.name).1) (ihs0 := (slotOf 1 xB.cv.name).2)
    (W := (openPisAtFvars xB.nF rowNil.ty (pS.nP + pS.k)).getD ([], default)) (by cbv) (by cbv) ?_ (by cbv) (by cbv) ?_
  · have : classMinorSlot (m := CheckM) rd1 1 xB.cv.name = .ok (slotOf 1 xB.cv.name) := by cbv
    exact this
  · intro i t tele h
    have hk : xB.kinds = [] := by cbv
    rw [hk] at h
    simp at h

theorem rowP_cons : RowP pS g1 rd1 1 xC rowCons := by
  refine rowP_of (s0 := (slotOf 1 xC.cv.name).1) (ihs0 := (slotOf 1 xC.cv.name).2)
    (W := (openPisAtFvars xC.nF rowCons.ty (pS.nP + pS.k)).getD ([], default)) (by cbv) (by cbv) ?_ (by cbv) (by cbv) ?_
  · have : classMinorSlot (m := CheckM) rd1 1 xC.cv.name = .ok (slotOf 1 xC.cv.name) := by cbv
    exact this
  · intro i t tele h
    have hk : xC.kinds = [.recursive 0 0, .recursive 1 0] := by cbv
    rw [hk] at h
    match i, h with
    | 0, h =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hW : canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 0 0 =
          some ((canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 0 0).getD ([], default)) := by cbv
      exact ⟨_, _, [], hW, by cbv, by cbv⟩
    | 1, h =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hW : canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 1 0 =
          some ((canonLeaf (pS.nP + pS.k) xC.nF rowCons.ty 1 0).getD ([], default)) := by cbv
      exact ⟨_, _, [.zero], hW, by cbv, by cbv⟩
    | i + 2, h => simp at h

/-- A row against every public constructor of the same name: each is the one the row records. -/
def RowB (e : NestCtorNf) : Prop :=
  ∀ (c : Nat) (x : ClassCtor), x ∈ g1.ctors.getD c [] → e.ctor = x.cv.name →
    RowP pS g1 rd1 c x e ∧ RowMatchLiteral cenv pS fTys g1 x e

theorem rowB_node : RowB rowNode := by
  intro c x h hc
  rcases mem_ctors c x h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rowP_node, matchNode⟩
  · exact absurd hc (name_ne (by cbv))
  · exact absurd hc (name_ne (by cbv))

theorem rowB_nil : RowB rowNil := by
  intro c x h hc
  rcases mem_ctors c x h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hc (name_ne (by cbv))
  · exact ⟨rowP_nil, matchNil⟩
  · exact absurd hc (name_ne (by cbv))

theorem rowB_cons : RowB rowCons := by
  intro c x h hc
  rcases mem_ctors c x h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hc (name_ne (by cbv))
  · exact absurd hc (name_ne (by cbv))
  · exact ⟨rowP_cons, matchCons⟩

theorem rows1 : Rows (RowOK listEnv roseShape s1 g1 rd1 Ms1) :=
  ⟨⟨rowA_nil, rowB_nil⟩, ⟨rowA_cons, rowB_cons⟩, ⟨rowA_node, rowB_node⟩⟩

theorem passCert : PassCert listEnv roseShape s1 [] holes1 rd1 Ms1 g1 := by
  refine ⟨formerCert, ?_, ?_, ?_, ?_⟩
  · simp only [isRec1]; exact ctorLit
  · simp only [isRec1]; exact classesCert
  · simp only [isRec1]; exact rootCert rows1
  · simp only [isRec1]; exact seedCert rows1

theorem blockCert : BlockCert listEnv roseRecords 0 roseShape s1 [] holes1 rd1 Ms1 g1 Q1 where
  nodup := nodup1
  bools := bools1
  pass := passCert
  indices := indices1
  generator := genCert
  stream := streamCert
  tables := tables1
  projections := proj1
  params := by cbv
  names := by cbv
  iota := iota1

theorem pins1 : targetRecPins (m := CheckM) (roseShape.withSort s1) roseRecords = .ok () := by cbv

theorem listWF : ConLeche.EnvWF listEnv :=
  ConLeche.Semantics.checkDeclsPure_envWF (pins := []) listChecked

/-- **The actual declaration check accepts the Rose block**, from the finite certificate alone: the
read of the published records, the recursor pins computed on the source, and the well-formedness of
the prefix. -/
theorem roseDecl : checkDecl .verified (pureOps .verified) [] listEnv (.indDecl roseRecords 0) =
    .ok (listEnv.pushDelta (blockConstants roseShape) Q1) :=
  VLean.FamilySoundness.NestedLiteralOwn.checkDecl_of_cert_prefixWF blockCert roseRead pins1 listWF

end VLean.FamilySoundness.NestedRoseBlockCert
