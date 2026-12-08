import Proof.Families.NestedRoseCompilerProof
import Proof.Families.MutualTreeForestSyntax
import Spec.Rules.Families.Mutual
import Spec.TermAdmission.Reserved
import Proof.Families.NestedLiteralRules
import Proof.Families.SwitchedTelescopes

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.Shadow
open Core Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (piCheck appCheck appInfer atIndex close closable agrees closePis closeLams plugCorrect)
open Core.Families.Example.TreeForest (checkPiAt localsAfter tailAt atomicStrip)

def v : Level := .param 0
def R : Expr := shadowRose
def C : Expr := shadowChildren
def mRType : Expr := .pi R (.sort v)
def mCType : Expr := .pi C (.sort v)
def mR : Expr := .fvar 0 mRType
def mC : Expr := .fvar 1 mCType

def x : Expr := .fvar 5 C
def ihN : Expr := .fvar 6 (.app mC x)
def nodeResult : Expr := .app mR (.app shadowNode x)
def nodeType : Expr := close true [ihN,x] nodeResult
def hn : Expr := .fvar 2 nodeType
def nilType : Expr := .app mC shadowNil
def hnil : Expr := .fvar 3 nilType
def r : Expr := .fvar 5 R
def c : Expr := .fvar 6 C
def ihR : Expr := .fvar 7 (.app mR r)
def ihC : Expr := .fvar 8 (.app mC c)
def consResult : Expr := .app mC (apps shadowCons [r,c])
def consType : Expr := close true [ihC,ihR,c,r] consResult
def hc : Expr := .fvar 4 consType
def prefixVars : List Expr := [mR,mC,hn,hnil,hc]
def rMajor : Expr := .fvar 5 R
def cMajor : Expr := .fvar 5 C
def RR : Expr := .const 13 [v]
def RC : Expr := .const 14 [v]
def roseRecType : Expr := close true [rMajor,hc,hnil,hn,mC,mR] (.app mR rMajor)
def childrenRecType : Expr := close true [cMajor,hc,hnil,hn,mC,mR] (.app mC cMajor)
def rCall (y : Expr) : Expr := .app (apps RR prefixVars) y
def cCall (y : Expr) : Expr := .app (apps RC prefixVars) y
def openedNode : Expr := apps hn [x,cCall x]
def openedCons : Expr := apps hc [r,c,rCall r,cCall c]
def nodeBody : Expr := close false [x,hc,hnil,hn,mC,mR] openedNode
def nilBody : Expr := close false [hc,hnil,hn,mC,mR] hnil
def consBody : Expr := close false [c,r,hc,hnil,hn,mC,mR] openedCons

theorem recEq : shadowRecType = roseRecType := rfl
theorem auxEq : shadowAuxType = childrenRecType := rfl
theorem nodeEq : shadowNodeRhs = nodeBody := rfl
theorem nilEq : shadowNilRhs = nilBody := rfl
theorem consEq : shadowConsRhs = consBody := rfl


/-! ## Shapes -/

def roseName' : ConLeche.Name := sRoseName
def nodeCtor : Constructor := ⟨⟨10,sRoseName.str "node",.pi shadowChildren shadowRose⟩,1,shadowNodeRhs⟩
def nilCtor : Constructor := ⟨⟨11,sChildrenName.str "nil",shadowChildren⟩,0,shadowNilRhs⟩
def consCtor : Constructor :=
  ⟨⟨12,sChildrenName.str "cons",.pi shadowRose (.pi shadowChildren shadowChildren)⟩,2,shadowConsRhs⟩

theorem sRoseCtors : sRose.ctors = [nodeCtor] := rfl
theorem sChildrenCtors : sChildren.ctors = [nilCtor,consCtor] := rfl
theorem shadowMembers : shadow.members = [sRose,sChildren] := rfl

def nodeLayout : MutualConstructorLayout where
  shifted := .pi C R
  fields := [x]
  paramDomains := []
  domains := [C]
  resultIndices := []
  sorts := [one]
  erasable := false
  hyps := [ihN]
  calls := [cCall x]
  walked := [C]
  recursiveFields := [x]
  recursive := true
  minorDepth := 2
  minorType := nodeType

def nilLayout : MutualConstructorLayout where
  shifted := C
  fields := []
  paramDomains := []
  domains := []
  resultIndices := []
  sorts := []
  erasable := true
  hyps := []
  calls := []
  walked := []
  recursiveFields := []
  recursive := false
  minorDepth := 3
  minorType := nilType

def consLayout : MutualConstructorLayout where
  shifted := .pi R (.pi C C)
  fields := [r,c]
  paramDomains := []
  domains := [R,C]
  resultIndices := []
  sorts := [one,one]
  erasable := false
  hyps := [ihR,ihC]
  calls := [rCall r,cCall c]
  walked := [R,C]
  recursiveFields := [r,c]
  recursive := true
  minorDepth := 4
  minorType := consType

def roseLayout : MutualMemberLayout where
  shifted := .sort one
  indices := []
  paramDomains := []
  indexDomains := []
  terminal := .sort one
  result := one
  motiveDepth := 0
  motiveType := mRType
  majorDepth := 5
  ctors := [nodeLayout]

def childrenLayout : MutualMemberLayout where
  shifted := .sort one
  indices := []
  paramDomains := []
  indexDomains := []
  terminal := .sort one
  result := one
  motiveDepth := 1
  motiveType := mCType
  majorDepth := 5
  ctors := [nilLayout,consLayout]

def layout : MutualLayout := ⟨[],one,[roseLayout,childrenLayout]⟩

theorem layoutPrefix : layout.prefixVars = prefixVars := rfl
theorem layoutMotives : layout.motives = [mR,mC] := rfl

/-! ## Stored types -/

theorem entriesEq : shadow.entries =
    [⟨sRose.former,.former 0,0⟩,⟨sChildren.former,.former 1,0⟩,
     ⟨nodeCtor.toConstant,.ctor 0 0,0⟩,⟨nilCtor.toConstant,.ctor 1 0,0⟩,⟨consCtor.toConstant,.ctor 1 1,0⟩,
     ⟨sRose.recursor,.recursor 0,1⟩,⟨sChildren.recursor,.recursor 1,1⟩] := rfl

theorem formersEq : shadow.formers =
    [⟨sRose.former,.former 0,0⟩,⟨sChildren.former,.former 1,0⟩] := rfl

abbrev ΓF (Γ : Context) (roles : Roles) := privateMutualStage Γ shadow roles shadow.formers
abbrev ΓR (Γ : Context) (roles : Roles) := privateMutualStage Γ shadow roles shadow.entries

variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

/-- A family constant with no arguments is kept by the strip, since no wrapper annotation has arity 0. -/
theorem constStrip (h : ∀ i, ann i ≠ some 0) (i : Nat) : Strips ann (.const i []) (.const i []) :=
  .keep (IotaWitness.spine i [] []) (fun j us eq => by
    obtain ⟨rfl,rfl⟩ := Expr.const.inj eq
    exact h _)

local macro "shadowLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_zero
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_zero
  | apply LInstLS.linstls_param)

def formerType : Expr := .sort one

theorem substFormer : LInstS formerType [] formerType := by shadowLevels
theorem substNode : LInstS (.pi C R) [] (.pi C R) := by shadowLevels
theorem substNil : LInstS C [] C := by shadowLevels
theorem substCons : LInstS (.pi R (.pi C C)) [] (.pi R (.pi C C)) := by shadowLevels
theorem shiftFormer : LInst formerType (universes 0 1) formerType := by shadowLevels
theorem shiftNode : LInst (.pi C R) (universes 0 1) (.pi C R) := by shadowLevels
theorem shiftNil : LInst C (universes 0 1) C := by shadowLevels
theorem shiftCons : LInst (.pi R (.pi C C)) (universes 0 1) (.pi R (.pi C C)) := by shadowLevels

theorem storedF (e : Entry) (mem : e ∈ shadow.formers) :
    (ΓF Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

theorem storedR (e : Entry) (mem : e ∈ shadow.entries) :
    (ΓR Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

theorem roseF : (ΓF Γ roles).1.constType 8 0 formerType 0 :=
  storedF ⟨sRose.former,.former 0,0⟩ (by rw [formersEq]; exact .head _)
theorem childF : (ΓF Γ roles).1.constType 9 0 formerType 0 :=
  storedF ⟨sChildren.former,.former 1,0⟩ (by rw [formersEq]; exact .tail _ (.head _))
theorem roseR : (ΓR Γ roles).1.constType 8 0 formerType 0 :=
  storedR ⟨sRose.former,.former 0,0⟩ (by rw [entriesEq]; exact .head _)
theorem childR : (ΓR Γ roles).1.constType 9 0 formerType 0 :=
  storedR ⟨sChildren.former,.former 1,0⟩ (by rw [entriesEq]; exact .tail _ (.head _))
theorem nodeR : (ΓR Γ roles).1.constType 10 0 (.pi C R) 0 :=
  storedR ⟨nodeCtor.toConstant,.ctor 0 0,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem nilR : (ΓR Γ roles).1.constType 11 0 C 0 :=
  storedR ⟨nilCtor.toConstant,.ctor 1 0,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem consR : (ΓR Γ roles).1.constType 12 0 (.pi R (.pi C C)) 0 :=
  storedR ⟨consCtor.toConstant,.ctor 1 1,0⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem roseRecR : (ΓR Γ roles).1.constType 13 1 roseRecType 0 :=
  storedR ⟨sRose.recursor,.recursor 0,1⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem childRecR : (ΓR Γ roles).1.constType 14 1 childrenRecType 0 :=
  storedR ⟨sChildren.recursor,.recursor 1,1⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)

theorem checkFamily {G : Context} {i : Nat} (stored : G.1.constType i 0 formerType 0) :
    Core.Check G.1 G.2 (.const i []) (.sort one) :=
  baseFull (.check_const _ _ 0 _ _ _ rfl stored substFormer ⟨rfl,rfl⟩)

theorem formedFormer (G : Context) : HasSort G formerType (.succ one) :=
  ⟨_,baseFull (.check_sort _ ⟨rfl,rfl⟩),.inl rfl⟩

/-! ## Constructor types are formed -/

theorem formedNode : HasSort (ΓF Γ roles) (.pi C R) one :=
  ⟨_,piCheck (Γ := ΓF Γ roles) (A := C) (B := R) (checkFamily childF) (checkFamily roseF)
    (.limax_same _) rfl,.inl rfl⟩

theorem formedNil : HasSort (ΓF Γ roles) C one := ⟨_,checkFamily childF,.inl rfl⟩

theorem formedCons : HasSort (ΓF Γ roles) (.pi R (.pi C C)) one :=
  ⟨_,piCheck (Γ := ΓF Γ roles) (A := R) (B := .pi C C) (checkFamily roseF)
    (piCheck (Γ := ΓF Γ roles) (A := C) (B := C) (checkFamily childF) (checkFamily childF) (.limax_same _) rfl)
    (.limax_same _) rfl,.inl rfl⟩

/-! ## Terms in the recursor context -/

theorem checkedR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 R (.sort one) := checkFamily roseR
theorem checkedC : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 C (.sort one) := checkFamily childR

theorem checkedNode {a : Expr} (ha : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 a C) (cla : a.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app shadowNode a) R :=
  appCheck (Γ := ΓR Γ roles) (B := R)
    (baseFull (.check_const _ _ 0 _ _ _ rfl nodeR substNode ⟨rfl,rfl⟩)) ha cla (by decide)
    ⟨by simp [Expr.lbr,shadowNode,cla],rfl⟩

theorem checkedNil : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 shadowNil C :=
  baseFull (.check_const _ _ 0 _ _ _ rfl nilR substNil ⟨rfl,rfl⟩)

theorem checkedCons {a b : Expr} (ha : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 a R)
    (hb : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 b C) (cla : a.lbr = 0) (clb : b.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (apps shadowCons [a,b]) C := by
  let G := ΓR Γ roles
  have z : Core.Check G.1 G.2 (.app shadowCons a) (.pi C C) :=
    appCheck (Γ := G) (B := .pi C C)
      (baseFull (.check_const _ _ 0 _ _ _ rfl consR substCons ⟨rfl,rfl⟩)) ha cla (by decide)
      ⟨by simp [Expr.lbr,shadowCons,cla],rfl⟩
  exact appCheck (Γ := G) (B := C) z hb clb (by decide) ⟨by simp [Expr.lbr,shadowCons,cla,clb],rfl⟩

theorem checkedMotR {y : Expr} (hy : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 y R) (cly : y.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app mR y) (.sort v) :=
  appCheck (Γ := ΓR Γ roles) (B := .sort v) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hy cly (by decide)
    ⟨by simp [Expr.lbr,mR,mRType,R,shadowRose,cly],rfl⟩

theorem checkedMotC {y : Expr} (hy : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 y C) (cly : y.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app mC y) (.sort v) :=
  appCheck (Γ := ΓR Γ roles) (B := .sort v) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hy cly (by decide)
    ⟨by simp [Expr.lbr,mC,mCType,C,shadowChildren,cly],rfl⟩


/-! ## Sorts of minors and recursors -/

abbrev motLevel : Level := .max one (.succ v)

local macro "shadowImax" : tactic => `(tactic|
  first | exact .limax_same _ | exact .limax_one_l _ rfl | familyImaxFact)

theorem sortNodeType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 nodeType (.sort v) := by
  let G := ΓR Γ roles
  have a : Core.Check G.1 G.2 x C := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have res : Core.Check G.1 G.2 nodeResult (.sort v) := checkedMotR (checkedNode a rfl) rfl
  have ih : Core.Check G.1 G.2 (.app mC x) (.sort v) := checkedMotC a rfl
  have s1 : Core.Check G.1 G.2 (close true [ihN] nodeResult) (.sort v) :=
    checkPiAt (G := G) (d := 6) ih res (.limax_same _) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 5) checkedC s1 (by shadowImax) (by decide) (by decide) rfl rfl

theorem sortNilType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 nilType (.sort v) :=
  checkedMotC checkedNil rfl

theorem sortConsType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 consType (.sort v) := by
  let G := ΓR Γ roles
  have a : Core.Check G.1 G.2 r R := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have b : Core.Check G.1 G.2 c C := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have res : Core.Check G.1 G.2 consResult (.sort v) := checkedMotC (checkedCons a b rfl rfl) rfl
  have s1 : Core.Check G.1 G.2 (close true [ihC] consResult) (.sort v) :=
    checkPiAt (G := G) (d := 8) (checkedMotC b rfl) res (.limax_same _) (by decide) (by decide) rfl rfl
  have s2 : Core.Check G.1 G.2 (close true [ihC,ihR] consResult) (.sort v) :=
    checkPiAt (G := G) (d := 7) (checkedMotR a rfl) s1 (.limax_same _) (by decide) (by decide) rfl rfl
  have s3 : Core.Check G.1 G.2 (close true [ihC,ihR,c] consResult) (.sort v) :=
    checkPiAt (G := G) (d := 6) checkedC s2 (by shadowImax) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 5) checkedR s3 (by shadowImax) (by decide) (by decide) rfl rfl

theorem sortMotR : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 mRType (.sort motLevel) :=
  piCheck (Γ := ΓR Γ roles) checkedR (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
theorem sortMotC : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 mCType (.sort motLevel) :=
  piCheck (Γ := ΓR Γ roles) checkedC (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl

theorem sortRoseRec : ∃ k, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 roseRecType (.sort k) := by
  let G := ΓR Γ roles
  have m : Core.Check G.1 G.2 rMajor R := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have e1 : Core.Check G.1 G.2 (close true [rMajor] (.app mR rMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 5) checkedR (checkedMotR m rfl) (by shadowImax) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 (close true [rMajor,hc] (.app mR rMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 4) sortConsType e1 (by shadowImax) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 (close true [rMajor,hc,hnil] (.app mR rMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 3) sortNilType e2 (by shadowImax) (by decide) (by decide) rfl rfl
  have e4 : Core.Check G.1 G.2 (close true [rMajor,hc,hnil,hn] (.app mR rMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 2) sortNodeType e3 (by shadowImax) (by decide) (by decide) rfl rfl
  have e5 : Core.Check G.1 G.2 (close true [rMajor,hc,hnil,hn,mC] (.app mR rMajor))
      (.sort (.imax motLevel v)) :=
    checkPiAt (G := G) (d := 1) sortMotC e4 (by shadowImax) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) sortMotR e5 (by shadowImax) (by decide) (by decide) rfl rfl⟩

theorem sortChildrenRec : ∃ k, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 childrenRecType (.sort k) := by
  let G := ΓR Γ roles
  have m : Core.Check G.1 G.2 cMajor C := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have e1 : Core.Check G.1 G.2 (close true [cMajor] (.app mC cMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 5) checkedC (checkedMotC m rfl) (by shadowImax) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 (close true [cMajor,hc] (.app mC cMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 4) sortConsType e1 (by shadowImax) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 (close true [cMajor,hc,hnil] (.app mC cMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 3) sortNilType e2 (by shadowImax) (by decide) (by decide) rfl rfl
  have e4 : Core.Check G.1 G.2 (close true [cMajor,hc,hnil,hn] (.app mC cMajor)) (.sort v) :=
    checkPiAt (G := G) (d := 2) sortNodeType e3 (by shadowImax) (by decide) (by decide) rfl rfl
  have e5 : Core.Check G.1 G.2 (close true [cMajor,hc,hnil,hn,mC] (.app mC cMajor))
      (.sort (.imax motLevel v)) :=
    checkPiAt (G := G) (d := 1) sortMotC e4 (by shadowImax) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) sortMotR e5 (by shadowImax) (by decide) (by decide) rfl rfl⟩


/-! ## Recursor equations -/

/-- The recursor applied to the prefix and a field, under the field binders. -/
def recApplied (head : Nat) (field : Nat) : Expr :=
  .app (apps (.const head [v]) [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1]) (.bvar field)

local macro "lamTails" : tactic => `(tactic|
  (repeat' apply LamTail.lam_tail_step) <;> exact tailAt rfl)

theorem nodeTail : LamTail nodeBody 6 (apps (.bvar 3) [.bvar 0,recApplied 14 0]) := by lamTails
theorem nilTail : LamTail nilBody 5 (.bvar 1) := by lamTails
theorem consTail : LamTail consBody 7
    (apps (.bvar 2) [.bvar 1,.bvar 0,.app (apps (.const 13 [v]) [.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]) (.bvar 1),
      .app (apps (.const 14 [v]) [.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]) (.bvar 0)]) := by lamTails

theorem inferRoseRec :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps RR prefixVars) (.pi R (.app mR (.bvar 0))) := by
  let G := ΓR Γ roles
  have h : Core.Infer G.1 G.2 RR roseRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl roseRecR (by shadowLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := mR) h rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := mC) a rfl (by decide) ⟨rfl,rfl⟩
  have d := appInfer (Γ := G) (x := hn) b rfl (by decide) ⟨rfl,rfl⟩
  have e := appInfer (Γ := G) (x := hnil) d rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := hc) e rfl (by decide) ⟨rfl,rfl⟩

theorem inferChildrenRec :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps RC prefixVars) (.pi C (.app mC (.bvar 0))) := by
  let G := ΓR Γ roles
  have h : Core.Infer G.1 G.2 RC childrenRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl childRecR (by shadowLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := mR) h rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := mC) a rfl (by decide) ⟨rfl,rfl⟩
  have d := appInfer (Γ := G) (x := hn) b rfl (by decide) ⟨rfl,rfl⟩
  have e := appInfer (Γ := G) (x := hnil) d rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := hc) e rfl (by decide) ⟨rfl,rfl⟩

theorem inferNode : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedNode nodeResult := by
  let G := ΓR Γ roles
  have h : Core.Infer G.1 G.2 hn nodeType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := x) h rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := cCall x) a rfl (by decide) ⟨rfl,rfl⟩

theorem inferCons : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedCons consResult := by
  let G := ΓR Γ roles
  have h : Core.Infer G.1 G.2 hc consType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := r) h rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := c) a rfl (by decide) ⟨rfl,rfl⟩
  have d := appInfer (Γ := G) (x := rCall r) b rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := cCall c) d rfl (by decide) ⟨rfl,rfl⟩

theorem nodeEquation :
    IndexedEquation (ΓR Γ roles) 1 prefixVars [x] [] RR (apps (.const 10 []) [x]) shadowNodeRhs := by
  constructor
  refine ⟨nodeBody,_,openedNode,nodeResult,nodeResult,?_,nodeTail,?_,?_,inferNode,.inl rfl⟩
  · shadowLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := R) (B := .app mR (.bvar 0))
      inferRoseRec rfl (by decide) ⟨rfl,rfl⟩


theorem nilEquation :
    IndexedEquation (ΓR Γ roles) 1 prefixVars [] [] RC (apps (.const 11 []) []) shadowNilRhs := by
  constructor
  refine ⟨nilBody,_,hnil,nilType,nilType,?_,nilTail,?_,?_,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
  · shadowLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := C) (B := .app mC (.bvar 0))
      inferChildrenRec rfl (by decide) ⟨rfl,rfl⟩

theorem consEquation :
    IndexedEquation (ΓR Γ roles) 1 prefixVars [r,c] [] RC (apps (.const 12 []) [r,c]) shadowConsRhs := by
  constructor
  refine ⟨consBody,_,openedCons,consResult,consResult,?_,consTail,?_,?_,inferCons,.inl rfl⟩
  · shadowLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := C) (B := .app mC (.bvar 0))
      inferChildrenRec rfl (by decide) ⟨rfl,rfl⟩

/-! ## Telescope openings in the formation context -/

local macro "openShadowBinder" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (by simp) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,C,R,shadowRose,shadowChildren,Expr.fvb,Expr.lbr]) rfl
      (plugCorrect _ rfl _ 0 (by decide)) ?_)

theorem openRoseFormer : OpensWith ann (ΓF Γ roles) false false 0 formerType [] [] (.sort one) := .nil _ rfl

theorem openNode (h : ∀ i, ann i ≠ some 0) :
    OpensWith ann (ΓF Γ roles) true false 0 (.pi C R) [x] [C] R := by
  openShadowBinder
  · intro _; exact constStrip h 9
  · exact .nil _ rfl

theorem openNil : OpensWith ann (ΓF Γ roles) true false 0 C [] [] C := .nil _ rfl

theorem openCons (h : ∀ i, ann i ≠ some 0) :
    OpensWith ann (ΓF Γ roles) true false 0 (.pi R (.pi C C)) [r,c] [R,C] C := by
  openShadowBinder
  · intro _; exact constStrip h 8
  · openShadowBinder
    · intro _; exact constStrip h 9
    · exact .nil _ rfl

/-! ## Field sorts -/

theorem normOne : LNorm one one :=
  .lnorm_atom _ _ 1 (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h))) (.inl rfl)

theorem sortedR : HasSort (ΓF Γ roles) R one := ⟨_,checkFamily roseF,.inl rfl⟩
theorem sortedC : HasSort (ΓF Γ roles) C one := ⟨_,checkFamily childF,.inl rfl⟩

private theorem oneFieldSorts {y Y : Expr} (hY : HasSort (ΓF Γ roles) Y one) :
    IndexedFieldSorts (ΓF Γ roles) [y] [Y] [] one [one] false := by
  refine ⟨rfl,?_,?_⟩
  · intro i a q ha hq
    match i, ha, hq with
    | 0, ha, hq =>
      obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hq
      exact ⟨hY,.inr (.geq_eq _ _ _ normOne normOne)⟩
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 y one rfl rfl
    simp [one,Level.isZero] at no

private theorem twoFieldSorts {y z Y Z : Expr} (hY : HasSort (ΓF Γ roles) Y one)
    (hZ : HasSort (ΓF Γ roles) Z one) :
    IndexedFieldSorts (ΓF Γ roles) [y,z] [Y,Z] [] one [one,one] false := by
  refine ⟨rfl,?_,?_⟩
  · intro i a q ha hq
    match i, ha, hq with
    | 0, ha, hq =>
      obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hq
      exact ⟨hY,.inr (.geq_eq _ _ _ normOne normOne)⟩
    | 1, ha, hq =>
      obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hq
      exact ⟨hZ,.inr (.geq_eq _ _ _ normOne normOne)⟩
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 y one rfl rfl
    simp [one,Level.isZero] at no

theorem nodeSorts : IndexedFieldSorts (ΓF Γ roles) [x] [C] [] one [one] false := oneFieldSorts sortedC
theorem nilSorts : IndexedFieldSorts (ΓF Γ roles) [] [] [] one [] true := ⟨rfl,by simp,by simp⟩
theorem consSorts : IndexedFieldSorts (ΓF Γ roles) [r,c] [R,C] [] one [one,one] false :=
  twoFieldSorts sortedR sortedC

/-! ## Binder closures -/

local macro "closeShadow" : tactic => `(tactic|
  simp [closable,agrees,close,Core.Families.Example.bind,apps,prefixVars,hc,hnil,hn,consType,nilType,nodeType,mR,mC,
    mRType,mCType,rMajor,cMajor,x,r,c,ihN,ihR,ihC,nodeResult,consResult,R,C,v,RR,RC,rCall,cCall,
    openedNode,openedCons,shadowRose,shadowChildren,shadowNode,shadowNil,shadowCons,Expr.fvb,Expr.lbr])

theorem nodeMinorShape : ClosePi Abs nodeResult [x,ihN] nodeType :=
  closePis [ihN,x] _ (by closeShadow)
theorem nilMinorShape : ClosePi Abs nilType [] nilType := .close_pi_nil _ rfl
theorem consMinorShape : ClosePi Abs consResult [r,c,ihR,ihC] consType :=
  closePis [ihC,ihR,c,r] _ (by closeShadow)

theorem nodeBodyShape : CloseLam Abs openedNode (prefixVars ++ [x]) nodeBody :=
  closeLams [x,hc,hnil,hn,mC,mR] _ (by closeShadow)
theorem nilBodyShape : CloseLam Abs hnil (prefixVars ++ []) nilBody :=
  closeLams [hc,hnil,hn,mC,mR] _ (by closeShadow)
theorem consBodyShape : CloseLam Abs openedCons (prefixVars ++ [r,c]) consBody :=
  closeLams [c,r,hc,hnil,hn,mC,mR] _ (by closeShadow)

theorem roseRecShape : ClosePi Abs (.app mR rMajor) (prefixVars ++ [] ++ [rMajor]) roseRecType :=
  closePis [rMajor,hc,hnil,hn,mC,mR] _ (by closeShadow)
theorem childrenRecShape : ClosePi Abs (.app mC cMajor) (prefixVars ++ [] ++ [cMajor]) childrenRecType :=
  closePis [cMajor,hc,hnil,hn,mC,mR] _ (by closeShadow)

theorem roseMotiveShape : ClosePi Abs (.pi R (.sort (.param 0))) [] mRType := .close_pi_nil _ rfl
theorem childrenMotiveShape : ClosePi Abs (.pi C (.sort (.param 0))) [] mCType := .close_pi_nil _ rfl

/-! ## Local order -/

theorem prefixOrderR : LocalsAfter (prefixVars ++ [] ++ [rMajor]) 0 := localsAfter (by decide)
theorem prefixOrderC : LocalsAfter (prefixVars ++ [] ++ [cMajor]) 0 := localsAfter (by decide)
theorem nodeOrder : LocalsAfter ([] ++ [x]) 0 := localsAfter (by decide)
theorem consOrder : LocalsAfter ([] ++ [r,c]) 0 := localsAfter (by decide)
theorem nodeFieldOrder : LocalsAfter [x] (arrayFvb prefixVars) := localsAfter (by decide)
theorem consFieldOrder : LocalsAfter [r,c] (arrayFvb prefixVars) := localsAfter (by decide)
theorem nodeHypOrder : LocalsAfter [ihN] (max (arrayFvb [x]) (arrayFvb prefixVars)) := localsAfter (by decide)
theorem consHypOrder : LocalsAfter [ihR,ihC] (max (arrayFvb [r,c]) (arrayFvb prefixVars)) :=
  localsAfter (by decide)

/-! ## Block occurrences and recursive fields -/

def heads : List Expr := [R,C]

theorem headsEq : heads = blockHeads shadow := rfl

theorem headsMember (slot : Nat) :
    IndMember slot heads (decide (slot = 9) || (decide (slot = 8) || false)) :=
  .ind_member_snoc slot 9 [] [.const 8 []] _ (.ind_member_snoc slot 8 [] [] _ (.ind_member_nil slot))

theorem leafAbsent {e : Expr} (leaf : occurrenceLeaf e = true) : Occurs e heads false :=
  .occurs_leaf _ _ leaf

theorem formerIndependent : Occurs formerType heads false := .occurs_leaf _ _ rfl

theorem roseOccurs : Occurs R heads true := .occurs_const _ _ _ _ (headsMember 8)
theorem childOccurs : Occurs C heads true := .occurs_const _ _ _ _ (headsMember 9)

theorem roseIndApp : IndApp R heads 0 [] [] 0 :=
  .ind_app R heads [] [] 0 8 0 [] [] (IotaWitness.spine 8 [] []) (atIndex rfl) (.ind_args_base _ _) rfl
theorem childIndApp : IndApp C heads 1 [] [] 0 :=
  .ind_app C heads [] [] 1 9 0 [] [] (IotaWitness.spine 9 [] []) (atIndex rfl) (.ind_args_base _ _) rfl

theorem roseUniform : Uniform R heads [] [] := .uniform_target _ _ _ _ 0 roseIndApp
theorem childUniform : Uniform C heads [] [] := .uniform_target _ _ _ _ 1 childIndApp

theorem roseView (d : Nat) : MutualFieldViewWith ann (ΓF Γ roles) shadow [] d R R [] [] R false :=
  ⟨roseOccurs,roseUniform,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩
theorem childView (d : Nat) : MutualFieldViewWith ann (ΓF Γ roles) shadow [] d C C [] [] C false :=
  ⟨childOccurs,childUniform,.locals_after_nil _,.nil _ rfl,.inl rfl,by simp⟩

theorem roseHypShape : ClosePi Abs (.app (apps mR []) (apps r [])) [] (.app mR r) := .close_pi_nil _ rfl
theorem childHypShape : ClosePi Abs (.app (apps mC []) (apps c [])) [] (.app mC c) := .close_pi_nil _ rfl
theorem nodeHypShape : ClosePi Abs (.app (apps mC []) (apps x [])) [] (.app mC x) := .close_pi_nil _ rfl
theorem roseCallShape : CloseLam Abs (.app (apps (apps RR prefixVars) []) (apps r [])) [] (rCall r) :=
  .close_lam_nil _ rfl
theorem childCallShape : CloseLam Abs (.app (apps (apps RC prefixVars) []) (apps c [])) [] (cCall c) :=
  .close_lam_nil _ rfl
theorem nodeCallShape : CloseLam Abs (.app (apps (apps RC prefixVars) []) (apps x [])) [] (cCall x) :=
  .close_lam_nil _ rfl

/-- `node`: one recursive field targeting member 1. -/
theorem nodeFold :
    MutualFieldsWith ann (ΓF Γ roles) false shadow [] prefixVars [mR,mC] 6 [x] [C] [ihN] [cCall x] [C] [x] true :=
  .recursive [] [] [] [] [] [] [] [] [] x C C C (.app mC x) (cCall x) 6 false 1 sChildren mC .nil
    (childView 6) rfl rfl rfl childIndApp nodeHypShape nodeCallShape

theorem nilFold :
    MutualFieldsWith ann (ΓF Γ roles) false shadow [] prefixVars [mR,mC] 5 [] [] [] [] [] [] false := .nil

/-- `cons`: a field targeting member 0, then one targeting member 1. -/
theorem consFold :
    MutualFieldsWith ann (ΓF Γ roles) false shadow [] prefixVars [mR,mC] 7 [r,c] [R,C] [ihR,ihC]
      [rCall r,cCall c] [R,C] [r,c] true :=
  .recursive [r] [R] [ihR] [rCall r] [R] [r] [] [] [] c C C C (.app mC c) (cCall c) 8 true 1 sChildren mC
    (.recursive [] [] [] [] [] [] [] [] [] r R R R (.app mR r) (rCall r) 7 false 0 sRose mR .nil
      (roseView 7) rfl rfl rfl roseIndApp roseHypShape roseCallShape)
    (childView 7) rfl rfl rfl childIndApp childHypShape childCallShape


/-! ## Constructors -/

theorem nodeCheck (h : ∀ i, ann i ≠ some 0) :
    MutualConstructorWith ann (ΓF Γ roles) (ΓR Γ roles) shadow layout sRose mR nodeCtor nodeLayout false :=
  ⟨⟨_,formedNode⟩,
   ⟨shiftNode,openNode h,rfl,rfl,rfl,nodeOrder,nodeFieldOrder,by simp [nodeLayout],by simp [nodeLayout]⟩,
   nodeSorts,nodeFold,trivial,
   ⟨rfl,nodeHypOrder,nodeMinorShape,nodeBodyShape⟩,nodeEquation⟩

theorem nilCheck :
    MutualConstructorWith ann (ΓF Γ roles) (ΓR Γ roles) shadow layout sChildren mC nilCtor nilLayout false :=
  ⟨⟨_,formedNil⟩,
   ⟨shiftNil,openNil,rfl,rfl,rfl,.locals_after_nil _,.locals_after_nil _,by simp [nilLayout],by simp [nilLayout]⟩,
   nilSorts,nilFold,trivial,
   ⟨rfl,.locals_after_nil _,nilMinorShape,nilBodyShape⟩,nilEquation⟩

theorem consCheck (h : ∀ i, ann i ≠ some 0) :
    MutualConstructorWith ann (ΓF Γ roles) (ΓR Γ roles) shadow layout sChildren mC consCtor consLayout false :=
  ⟨⟨_,formedCons⟩,
   ⟨shiftCons,openCons h,rfl,rfl,rfl,consOrder,consFieldOrder,by simp [consLayout],by simp [consLayout]⟩,
   consSorts,consFold,trivial,
   ⟨rfl,consHypOrder,consMinorShape,consBodyShape⟩,consEquation⟩

/-! ## Members -/

theorem roseFormerOpening :
    MutualFormerOpeningWith ann (ΓF Γ roles) shadow 0 sRose [] one roseLayout false :=
  ⟨rfl,rfl,rfl,shiftFormer,openRoseFormer,fun h => (h rfl).elim,by simp,.inl rfl,.inl rfl⟩

theorem childrenFormerOpening :
    MutualFormerOpeningWith ann (ΓF Γ roles) shadow 1 sChildren [] one childrenLayout false :=
  ⟨rfl,rfl,rfl,shiftFormer,openRoseFormer,fun _ a ha => by simp [childrenLayout] at ha,by simp,.inl rfl,.inl rfl⟩

theorem roseCheck (h : ∀ i, ann i ≠ some 0) :
    MutualMemberCheckWith ann (ΓF Γ roles) (ΓR Γ roles) shadow layout 0 sRose roseLayout false := by
  refine ⟨roseFormerOpening,rfl,?_,⟨prefixOrderR,roseMotiveShape,roseRecShape,sortRoseRec⟩,rfl⟩
  intro j k kl hk hkl
  match j, hk, hkl with
  | 0, hk, hkl =>
    obtain rfl := Option.some.inj hk
    obtain rfl := Option.some.inj hkl
    exact nodeCheck h

theorem childrenCheck (h : ∀ i, ann i ≠ some 0) :
    MutualMemberCheckWith ann (ΓF Γ roles) (ΓR Γ roles) shadow layout 1 sChildren childrenLayout false := by
  refine ⟨childrenFormerOpening,rfl,?_,⟨prefixOrderC,childrenMotiveShape,childrenRecShape,sortChildrenRec⟩,rfl⟩
  intro j k kl hk hkl
  match j, hk, hkl with
  | 0, hk, hkl =>
    obtain rfl := Option.some.inj hk
    obtain rfl := Option.some.inj hkl
    exact nilCheck
  | 1, hk, hkl =>
    obtain rfl := Option.some.inj hk
    obtain rfl := Option.some.inj hkl
    exact consCheck h

/-! ## The block -/

/-- The private Rose/Children shadow block satisfies the mutual family relation over any
preceding context, provided no wrapper annotation has arity zero. -/
theorem shadowCheck (h : ∀ i, ann i ≠ some 0) :
    PrivateMutualFamily roles ann Γ shadow layout false := by
  refine ⟨by decide,?_,?_,rfl,?_,rfl,rfl⟩
  · intro m hm
    change m ∈ [sRose,sChildren] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨_,formedFormer Γ⟩
  · intro m hm
    change m ∈ [sRose,sChildren] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> exact formerIndependent
  · intro i m ml hm hml
    match i, hm, hml with
    | 0, hm, hml =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hml
      exact roseCheck h
    | 1, hm, hml =>
      obtain rfl := Option.some.inj hm
      obtain rfl := Option.some.inj hml
      exact childrenCheck h


/-- Reserved wrapper annotations have arity one or two. -/
theorem reservedAnnotationsNeZero (h : Core.Admission.Reserved.History) (i : Nat) :
    Core.Admission.Reserved.annotations h i ≠ some 0 := by
  unfold Core.Admission.Reserved.annotations
  cases h i <;> simp <;> split <;> simp


/-- The `shadowCheck` field of the nested `Certificate` for the Rose block, in its stated form,
over any public block and roles. -/
theorem shadowField (p : Nested.PublicBlock) (roles : Roles) (h : ∀ i, ann i ≠ some 0) :
    PrivateMutualFamily (fun _ _ => none) ann
      (Nested.markPrivate (withColumns (p.columns compiler.before roles) shadow (fun _ _ => none))
        compiler.hidden) shadow layout false :=
  shadowCheck h

end VLean.FamilySoundness.NestedRose.Shadow
