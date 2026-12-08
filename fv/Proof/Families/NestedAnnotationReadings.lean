import ConLeche.Kernel.Inductives.IotaRead

/-!
Positive identity-definition and inhabited-witness readings for the iota
annotation branch. The constants' names in this proof-side interface are
the actual environment's names. A positional certificate must transport
its authenticated annotation roles and explicit witness slot into these
readings; no checker-acceptance premise is used here.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedAnnotationReadings
open ConLeche

inductive IdentityAt (find : Name → Option ConstantInfo) (name : Name) : Nat → Prop where
  | unary (cv : ConstantVal) (p : Name)
      (hint : ReducibilityHint)
      (stored : find name = some (.defnInfo cv (.lam (.sort (.param p)) (.bvar 0)) hint))
      (levels : cv.levelParams = [p]) : IdentityAt find name 1
  | parameter (cv : ConstantVal) (p : Name) (hint : ReducibilityHint)
      (stored : find name = some (.defnInfo cv
        (.lam (.sort (.param p)) (.lam (.bvar 0) (.bvar 1))) hint))
      (levels : cv.levelParams = [p]) : IdentityAt find name 2
  | inhabited (cv : ConstantVal) (p typeName : Name) (hint : ReducibilityHint)
      (stored : find name = some (.defnInfo cv
        (.lam (.sort (.param p)) (.lam (.const typeName []) (.bvar 1))) hint))
      (levels : cv.levelParams = [p]) (witness : ConstantInfo)
      (found : find (typeName.str "missing") = some witness)
      (type : witness.toConstantVal.type = .const typeName [])
      (monomorphic : witness.toConstantVal.levelParams = []) : IdentityAt find name 2

theorem IdentityAt.read {find name arity} (h : IdentityAt find name arity) :
    annIdent find name arity = true := by
  cases h with
  | unary cv p hint stored levels => simp [annIdent, stored, annIdentVal, levels]
  | parameter cv p hint stored levels => simp [annIdent, stored, annIdentVal, levels]
  | inhabited cv p typeName hint stored levels witness found type monomorphic =>
    simp [annIdent, stored, annIdentVal, levels, annWitness, found, type, monomorphic]

inductive AnnotationEq (find : Name → Option ConstantInfo) : Expr → Expr → Prop where
  | levels (s c : Expr) (same : s.lvlEq c = true) : AnnotationEq find s c
  | unary (s a : Expr) (n : Name) (u : Level)
      (role : n = outParamName ∨ n = semiOutParamName)
      (identity : IdentityAt find n 1) (inner : AnnotationEq find s a) :
      AnnotationEq find s (.app (.const n [u]) a)
  | binary (s a x : Expr) (n : Name) (u : Level)
      (role : n = optParamName ∨ n = autoParamName)
      (identity : IdentityAt find n 2) (inner : AnnotationEq find s a) :
      AnnotationEq find s (.app (.app (.const n [u]) a) x)

theorem AnnotationEq.read {find s c} (h : AnnotationEq find s c) : annEq find s c = true := by
  induction h with
  | levels c same =>
    unfold annEq
    split <;> simp_all
  | unary a n u role identity inner ih =>
    rcases role with rfl | rfl <;> simp [annEq, identity.read, ih]
  | binary a x n u role identity inner ih =>
    rcases role with rfl | rfl <;> simp [annEq, identity.read, ih]

theorem listRel_of_annotationEq {find : Name → Option ConstantInfo} {ss cs : List Expr}
    (length : ss.length = cs.length)
    (h : ∀ (i : Nat) (s c : Expr), ss[i]? = some s → cs[i]? = some c → AnnotationEq find s c) :
    listRel (annEq find) ss cs = true := by
  induction ss generalizing cs with
  | nil => cases cs <;> simp_all [listRel]
  | cons s ss ih =>
    cases cs with
    | nil => simp at length
    | cons c cs =>
      have head := (h 0 s c rfl rfl).read
      have tail := ih (Nat.succ.inj length) (fun i a b ha hb => h (i+1) a b ha hb)
      simp [listRel, head, tail]

end VLean.FamilySoundness.NestedAnnotationReadings
