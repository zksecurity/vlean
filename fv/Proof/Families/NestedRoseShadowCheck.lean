import Proof.Families.NestedRoseCompilerProof
import Proof.Families.MutualTreeForestSyntax
import Spec.Rules.Families.Mutual

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose.Shadow
open Core Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (piCheck appCheck appInfer atIndex close closable agrees closePis closeLams)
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

abbrev ΓF (Γ : Context) (roles : Roles) := mutualStage Γ shadow roles shadow.formers true
abbrev ΓR (Γ : Context) (roles : Roles) := mutualStage Γ shadow roles shadow.entries true

variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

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

end VLean.FamilySoundness.NestedRose.Shadow
