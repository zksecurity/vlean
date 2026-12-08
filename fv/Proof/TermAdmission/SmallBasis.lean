import Proof.TermAdmission.BooleanReuse
import Proof.Families.RecursorRecord
import Proof.Families.ListExample
import ConLeche.Kernel.Basis.Nat
import ConLeche.Model.IndTier

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Families
open Core.Families.Example
open ConLeche ConLeche.Model

def eqRaw : List ConstantInfo :=
  [eqA.atLps (familyFormals 1), eqReflA.atLps (familyFormals 1),
    eqRecA.atLps (motiveFormal :: familyFormals 1)]

def boolFormerVal : ConstantVal := ⟨boolName,[],.sort (.succ .zero)⟩

def boolCtor (value : Bool) : ConstantInfo :=
  .ctorInfo ⟨if value then boolTrueName else boolFalseName,[],.const boolName []⟩ 0 0 boolName

def boolRec : ConstantInfo :=
  recursorInfo (Enumeration.exampleBlock true) (Enumeration.exampleMember true)
    ReservedBoolean.referenceNames

def boolRaw : List ConstantInfo :=
  [.indInfo boolFormerVal {}, boolCtor false, boolCtor true, boolRec]

def boolFormer : ConstantInfo :=
  .indInfo boolFormerVal { all := [boolName], ctors := [boolFalseName, boolTrueName], neverZero := true }

def natRaw : List ConstantInfo :=
  [natA, natZeroA, natSuccA, natRecA.atLps [motiveFormal]]

def listFormerVal : ConstantVal :=
  ListFamily.member.former.translate ListFamily.names (familyFormals 1)

def listCtor (c : Constructor) : ConstantInfo :=
  .ctorInfo (c.translate ListFamily.names (familyFormals 1)) 1 c.numFields listName

def listRec : ConstantInfo := recursorInfo ListFamily.block ListFamily.member ListFamily.names

def listRaw : List ConstantInfo :=
  [.indInfo listFormerVal {}, listCtor ListFamily.nilCtor, listCtor ListFamily.consCtor, listRec]

def listFormer : ConstantInfo :=
  .indInfo listFormerVal
    { all := [listName], nparams := 1, ctors := [listNilName, listConsName], neverZero := true }

def records : List ConstantInfo :=
  [listRec, listCtor ListFamily.consCtor, listCtor ListFamily.nilCtor, listFormer,
    natRecA.atLps [motiveFormal], natSuccA, natZeroA, natI,
    boolRec, boolCtor true, boolCtor false, boolFormer,
    eqRecA.atLps (motiveFormal :: familyFormals 1), eqReflA.atLps (familyFormals 1),
    eqI.atLps (familyFormals 1)]

def env : Env := ⟨records, []⟩

def declarations : List Declaration := [.indDecl eqRaw 2, .indDecl boolRaw 0, .indDecl natRaw 0,
  .indDecl listRaw 1]

attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 5000000 in
theorem checked : checkDeclsPure .verified (pureOps .verified) [] declarations = .ok env := by
  cbv

theorem modeled (V : Type _) [SetTheory V] :
    ∃ m : EnvModel V env, LfpCover m [] :=
  (checkDeclsPure_inv (indTier (V := V)) checked).model

end VLean.TermAdmission.SmallBasis
