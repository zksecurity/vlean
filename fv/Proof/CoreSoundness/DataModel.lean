import Proof.CoreSoundness.AndModel
import Proof.CoreSoundness.AccExpressions

set_option autoImplicit false
namespace VLean.CoreSoundness.DataWitness
open ConLeche ConLeche.Model
open ConLeche.BasisDSL (bn)

def pairName := bn "Pair"
def pairMk := pairName.str "mk"
def accName := bn "Acc"
def className := bn "NatDefault"
def names : Names := ⟨fun i => match i with
  | 0 => ConLeche.stringName | 1 => stringOfListName | 2 => listNilName | 3 => listConsName
  | 4 => charName | 5 => charOfNatName | 6 => natName | 7 => listName | 8 => ConLeche.stringName.str "rec"
  | 9 => pairName | 10 => pairMk | 11 => pairName.str "rec"
  | 12 => accName | 13 => accName.str "intro" | 14 => accName.str "rec"
  | 15 => className | 16 => className.str "mk" | 17 => className.str "rec"
  | 18 => natZeroName | 19 => natSuccName | 20 => natAddName | 21 => bn "plusImpl" | _ => .anonymous, fun i => if i = 0 then BasisDSL.uN else BasisDSL.vN⟩

private abbrev b := ConLeche.Expr.bvar
private abbrev piE := ConLeche.Expr.forallE
private abbrev lam := ConLeche.Expr.lam
private abbrev ap := ConLeche.Expr.app
private abbrev type₁ := ConLeche.Expr.sort (.succ .zero)
private def const (n : Name) := ConLeche.Expr.const n []
private def v := ConLeche.Level.param BasisDSL.vN
private def u := ConLeche.Level.param BasisDSL.uN

-- The two constructors and their recursor use the ordinary List telescope.
private def listBlock : List ConstantInfo :=
  let α := ConLeche.Expr.sort (.succ u)
  let ls x := ap (.const listName [u]) x
  let nil x := ap (.const listNilName [u]) x
  let cons x a as := ((.const listConsName [u] : ConLeche.Expr).app x |>.app a).app as
  let mot := piE (ls (b 0)) (.sort v)
  let z := ap (b 0) (nil (b 1))
  let step := piE (b 2) (piE (ls (b 3)) (piE (ap (b 3) (b 0)) (ap (b 4) (cons (b 5) (b 2) (b 1)))))
  let ruleBody := fun t => lam α (lam mot (lam z (lam step t)))
  let recName := listName.str "rec"
  let ih := ConLeche.Expr.mkAppN (.const recName [v,u]) [b 5,b 4,b 3,b 2,b 0]
  [.indInfo ⟨listName,[BasisDSL.uN],piE α α⟩ {},
   .ctorInfo ⟨listNilName,[BasisDSL.uN],piE α (ls (b 0))⟩ 1 0 listName,
   .ctorInfo ⟨listConsName,[BasisDSL.uN],piE α (piE (b 0) (piE (ls (b 1)) (ls (b 2))))⟩ 1 2 listName,
   .recInfo ⟨recName,[BasisDSL.vN,BasisDSL.uN],piE α (piE mot (piE z (piE step (piE (ls (b 3)) (ap (b 3) (b 0))))))⟩
     4 4 false [⟨listNilName,0,.plain,ruleBody (b 1)⟩,
       ⟨listConsName,2,.plain,ruleBody (lam (b 3) (lam (ls (b 4)) ((b 2).mkAppN [b 1,b 0,ih])))⟩]]

-- A one-field data type with the ordinary dependent eliminator.
private def single (n k : Name) (field : ConLeche.Expr) : List ConstantInfo :=
  let t := const n
  let mot := piE t (.sort u)
  let minor := piE field (ap (b 1) (ap (const k) (b 0)))
  [.indInfo ⟨n,[],type₁⟩ {},.ctorInfo ⟨k,[],piE field t⟩ 0 1 n,
   .recInfo ⟨n.str "rec",[BasisDSL.uN],piE mot (piE minor (piE t (ap (b 2) (b 0))))⟩ 2 2 false
     [⟨k,1,.plain,lam mot (lam minor (lam field (ap (b 1) (b 0))))⟩]]

def pairFamily (a b : VLean.Expr) := VLean.Expr.app (.app (.const 9 []) a) b
def pairConstructor (a b x y : VLean.Expr) := [a,b,x,y].foldl VLean.Expr.app (.const 10 [])
def typeSort := VLean.Expr.sort (.succ .zero)
def pairType := VLean.Expr.pi typeSort (.pi typeSort typeSort)
def mkType := VLean.Expr.pi typeSort (.pi typeSort (.pi (.bvar 1) (.pi (.bvar 1) (pairFamily (.bvar 3) (.bvar 2)))))
private def pairBlock : List ConstantInfo :=
  let t x y := (const pairName).mkAppN [x,y]
  let mk a b x y := (const pairMk).mkAppN [a,b,x,y]
  let mot := piE (t (b 1) (b 0)) (.sort u)
  let minor := piE (b 2) (piE (b 2) (ap (b 2) (mk (b 4) (b 3) (b 1) (b 0))))
  let ty := piE type₁ (piE type₁ (piE mot (piE minor (piE (t (b 3) (b 2)) (ap (b 2) (b 0))))))
  let rhs := lam type₁ (lam type₁ (lam mot (lam minor (lam (b 3) (lam (b 3) ((b 2).mkAppN [b 1,b 0]))))))
  [.indInfo ⟨pairName,[],term names id pairType⟩ {},
   .ctorInfo ⟨pairMk,[],term names id mkType⟩ 2 2 pairName,
   .recInfo ⟨pairName.str "rec",[BasisDSL.uN],ty⟩ 4 4 false [⟨pairMk,2,.plain,rhs⟩]]

private def charCtor := charName.str "mk"
private def charBlock := single charName charCtor (const natName)
private def charVal : ConstantVal := ⟨charOfNatName,[],piE (const natName) (const charName)⟩
private def charDef := Declaration.defnDecl charVal (const charCtor) (.regular 1)
def stringField := VLean.Expr.app (.const 7 [.zero]) (.const 4 [])
private def stringBlock := single ConLeche.stringName stringOfListName (term names id stringField)

-- Acc carries one index and a recursive constructor field. The model checker verifies
-- the generated recursor type and its recursive RHS against this declaration stream.
private def accBlock : List ConstantInfo :=
  let vleanU := VLean.Level.param 0
  let vleanV := VLean.Level.param 1
  let tr := term names id
  [.indInfo ⟨accName,[BasisDSL.uN],tr (AccExample.former vleanU)⟩ {},
   .ctorInfo ⟨accName.str "intro",[BasisDSL.uN],tr (AccExample.constructorType vleanU)⟩ 2 2 accName,
   .recInfo ⟨accName.str "rec",[BasisDSL.vN,BasisDSL.uN],tr (AccExample.recType vleanV vleanU)⟩
     5 4 false [⟨accName.str "intro",2,.plain,tr (AccExample.rhs vleanV vleanU)⟩]]

private def classBlock := single className (className.str "mk") (const natName)

private def installBlock (E : Env) (np : Nat) (cs : List ConstantInfo) : Env :=
  match readBlock np cs with
  | .error _ => E
  | .ok p => E.pushDelta (blockConstants p) ((blockTables p p.members).getD [])
private def eqEnv := installBlock Env.empty 2 eqBasis
private def natEnv := installBlock eqEnv 0 natBasis
private def listEnv := installBlock natEnv 1 listBlock
private def charEnv := installBlock listEnv 0 charBlock
private def ofNatEnv := charEnv.consC (.defnInfo charVal (const charCtor) (.regular 1))
private def stringEnv := installBlock ofNatEnv 0 stringBlock
private def pairEnv := installBlock stringEnv 2 pairBlock
private def accEnv := installBlock pairEnv 2 accBlock
private def classEnv := installBlock accEnv 0 classBlock

def addType := VLean.Expr.pi (.const 6 []) (.pi (.const 6 []) (.const 6 []))
private def addCV (slot : Nat) : ConstantVal := ⟨names.constant slot,[],term names id addType⟩
private def addImpl : ConLeche.Expr :=
  let n := const natName
  lam n (lam n ((ConLeche.Expr.const (natName.str "rec") [.succ .zero]).mkAppN
    [lam n n,b 1,lam n (lam n (ap (const natSuccName) (b 0))),b 0]))
private def helperDecl := Declaration.defnDecl (addCV 21) addImpl (.regular 1)
private def additionDecl := Declaration.defnDecl (addCV 20) (const (names.constant 21)) .abbrev
private def helperEnv := classEnv.consC (.defnInfo (addCV 21) addImpl (.regular 1))
def target := helperEnv.consC (.defnInfo (addCV 20) (const (names.constant 21)) .abbrev)
private def declarations : List Declaration :=
  [.indDecl eqBasis 2,.indDecl natBasis 0,.indDecl listBlock 1,.indDecl charBlock 0,charDef,
   .indDecl stringBlock 0,.indDecl pairBlock 2,.indDecl accBlock 2,.indDecl classBlock 0,helperDecl,additionDecl]

attribute [local cbv_eval] Std.HashMap.isEmpty_insert ConLeche.whnfCore_unfold ConLeche.whnf_unfold
  ConLeche.inferTypeCore_unfold ConLeche.inferTypeIO_unfold ConLeche.isDefEqCore_unfold
  ConLeche.Expr.bvarB_eq ConLeche.Expr.fvarB_eq
set_option maxRecDepth 8192
set_option cbv.maxSteps 2500000
set_option maxHeartbeats 3200000
private theorem checkEq : checkDecl .verified (pureOps .verified) [] Env.empty (.indDecl eqBasis 2) = .ok eqEnv := by cbv

private theorem checkNat : checkDecl .verified (pureOps .verified) [] eqEnv (.indDecl natBasis 0) = .ok natEnv := by cbv

private theorem checkList : checkDecl .verified (pureOps .verified) [] natEnv (.indDecl listBlock 1) = .ok listEnv := by cbv

private theorem checkChar : checkDecl .verified (pureOps .verified) [] listEnv (.indDecl charBlock 0) = .ok charEnv := by cbv

private theorem checkCharOfNat : checkDecl .verified (pureOps .verified) [] charEnv (charDef) = .ok ofNatEnv := by cbv

private theorem checkString : checkDecl .verified (pureOps .verified) [] ofNatEnv (.indDecl stringBlock 0) = .ok stringEnv := by cbv

private theorem checkPair : checkDecl .verified (pureOps .verified) [] stringEnv (.indDecl pairBlock 2) = .ok pairEnv := by cbv

private theorem checkAcc : checkDecl .verified (pureOps .verified) [] pairEnv (.indDecl accBlock 2) = .ok accEnv := by cbv

private theorem checkClass : checkDecl .verified (pureOps .verified) [] accEnv (.indDecl classBlock 0) = .ok classEnv := by cbv

private theorem checkHelper : checkDecl .verified (pureOps .verified) [] classEnv helperDecl = .ok helperEnv := by cbv

private theorem checkAdd : checkDecl .verified (pureOps .verified) [] helperEnv additionDecl = .ok target := by cbv

private theorem accepted : checkDeclsPure .verified (pureOps .verified) [] declarations = .ok target := by
  simp only [declarations, checkDeclsPure, List.foldlM, checkEq, Bind.bind, Except.bind,
    checkNat, checkList, checkChar, checkCharOfNat, checkString, checkPair, checkAcc, checkClass, checkHelper, checkAdd, pure, Except.pure]

theorem folded (V : Type _) [ConLeche.SetTheory V] : FoldInv V target :=
  checkDeclsPure_inv (indTier (V := V)) accepted

theorem modeled (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) :=
  (checkDeclsPure_inv (indTier (V := V)) accepted).nonempty

end VLean.CoreSoundness.DataWitness
