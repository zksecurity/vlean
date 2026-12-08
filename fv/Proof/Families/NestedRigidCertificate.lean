import Proof.Families.NestedRigidHeads
import Proof.Families.NestedUnarySelection
import Proof.Families.NestedLevelInference
import Proof.Families.NestedLiteralRules

/-!
# A finite check for rigid inequality

`apartCheck` is a computable check on two terms: lookups, spine shapes, `levelType` walks and
`Level.isEquiv` readings only. Its soundness (`apart_of_check`) produces the `Apart` derivation of
`NestedRigidHeads`, and so the checker's `false`, without running the checker to accept anything.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRigidCertificate
open ConLeche VLean.FamilySoundness.NestedRigidHeads VLean.FamilySoundness.NestedLiteralInference
  VLean.FamilySoundness.NestedLevelCompare
open VLean.FamilySoundness.NestedRelaxedInference (InferWith)
open VLean.FamilySoundness.NestedLevelInference (levelCmp levelCmp_refl levelCmp_sound levelType
  levelType_sound)

/-- The checker's terms, names and levels (the enclosing namespaces also bind these). -/
private abbrev Expr := ConLeche.Expr
private abbrev Name := ConLeche.Name
private abbrev Level := ConLeche.Level

/-- **The typing the apartness is checked at**: literal typing with the arguments compared up to
the levels of their sorts. -/
abbrev LvlTy : Typing := fun env d e ty => InferWith levelCmp env d e ty

theorem inferWith_runIO' {cmp : VLean.FamilySoundness.NestedRelaxedInference.Cmp} {env : Env}
    {d : Nat} {e ty : Expr} (h : InferWith cmp env d e ty) (mode : CheckMode) (eager : Bool) :
    inferTypeIO mode eager env d e = .ok ty := by
  induction h with
  | sort d u => rw [inferTypeIO_unfold]; rfl
  | fvar d i ty scope =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, scope, pure, Except.pure]
  | const d n us ci stored arity =>
    rw [inferTypeIO_unfold]
    simp [inferBodyIO, stored, arity, pure, Except.pure]
  | app d f a dom body ta fn arg agree ihf iha =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h1 : (pureFns mode eager env).inferIO d f = .ok (.forallE dom body) := ihf
    have h2 : (pureFns mode eager env).whnf d (.forallE dom body) = .ok (.forallE dom body) :=
      whnf_forallE d _ _
    simp [h1, h2, bind, Except.bind, pure, Except.pure]
  | pi d dom body u v domain range ihd ihr =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h1 : (pureFns mode eager env).inferIO d dom = .ok (.sort u) := ihd
    have h2 : (pureFns mode eager env).inferIO (d + 1) (body.instantiate1 (.fvar d dom)) =
      .ok (.sort v) := ihr
    have h3 : ∀ w, (pureFns mode eager env).whnf d (.sort w) = .ok (.sort w) :=
      fun w => whnf_sort env d w
    have h4 : (pureFns mode eager env).whnf (d + 1) (.sort v) = .ok (.sort v) :=
      whnf_sort env (d + 1) v
    simp [h1, h2, h3, h4, ensureSort, bind, Except.bind, pure, Except.pure]
  | lam d dom body ty u domain range ihd ihr =>
    rw [inferTypeIO_unfold]
    simp only [inferBodyIO, CoreFns.ioView]
    have h2 : (pureFns mode eager env).inferIO (d + 1) (body.instantiate1 (.fvar d dom)) =
      .ok ty := ihr
    simp [h2, bind, Except.bind, pure, Except.pure]

/-- **The level-compared judgment is such a typing**: run by the checker's inference at both
grades, and the strict judgment embeds. -/
theorem lvlTy_ok : TyOK LvlTy :=
  ⟨fun _ _ _ _ h => InferWith.ofLiteral levelCmp_refl h,
    fun _ _ _ _ h mode eager => h.run (levelCmp_sound mode) eager,
    fun _ _ _ _ h mode eager => inferWith_runIO' h mode eager⟩

/-! ## The leaf checks -/

/-- `NatFree`, decided. -/
def natFreeB (c : Name) : Bool :=
  !(c == natZeroName || c == natSuccName || c == natAddName || c == natSubName ||
    c == natMulName || c == natPowName || c == natBeqName || c == natBleName ||
    c == natDivName || c == natModName || c == natGcdName || c == natLandName ||
    c == natLorName || c == natXorName || c == natShiftLeftName || c == natShiftRightName)

theorem natFreeB_sound {c : Name} (h : natFreeB c = true) : NatFree c := by
  unfold natFreeB at h
  intro hc
  simp only [Bool.not_eq_true'] at h
  rcases hc with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
    simp at h

/-- `EndsInSort`, decided. -/
def endsInSortB : Expr → Bool
  | .sort _ => true
  | .forallE _ b => endsInSortB b
  | _ => false

theorem endsInSortB_sound : ∀ {T : Expr}, endsInSortB T = true → EndsInSort T
  | .sort u, _ => .sort u
  | .forallE a b, h => .pi a b (endsInSortB_sound (by simpa [endsInSortB] using h))
  | .bvar _, h => by simp [endsInSortB] at h
  | .fvar _ _, h => by simp [endsInSortB] at h
  | .const _ _, h => by simp [endsInSortB] at h
  | .app _ _, h => by simp [endsInSortB] at h
  | .lam _ _, h => by simp [endsInSortB] at h
  | .letE _ _ _, h => by simp [endsInSortB] at h
  | .lit _, h => by simp [endsInSortB] at h
  | .proj _ _ _, h => by simp [endsInSortB] at h

/-- `Inert`, decided. -/
def inertB (env : Env) : Expr → Bool
  | .fvar _ _ => true
  | .const C _ =>
    match env.find? C with
    | some (.indInfo _ _) => natFreeB C
    | _ => false
  | .app f _ => inertB env f
  | _ => false

theorem inertB_sound {env : Env} : ∀ {x : Expr}, inertB env x = true → Inert env x
  | .fvar i t, _ => .fvar i t
  | .const C us, h => by
    unfold inertB at h
    split at h
    · rename_i cv caps hC
      exact .const C us hC (natFreeB_sound h)
    · contradiction
  | .app f a, h => .app a (inertB_sound (by simpa [inertB] using h))
  | .bvar _, h => by simp [inertB] at h
  | .sort _, h => by simp [inertB] at h
  | .lam _ _, h => by simp [inertB] at h
  | .forallE _ _, h => by simp [inertB] at h
  | .letE _ _ _, h => by simp [inertB] at h
  | .lit _, h => by simp [inertB] at h
  | .proj _ _ _, h => by simp [inertB] at h

/-- `HeadSort`, decided. -/
def headSortB (env : Env) (x : Expr) : Bool :=
  match x.getAppFn with
  | .fvar _ t => endsInSortB t
  | .const C us =>
    match env.find? C with
    | some (.indInfo cv _) => us.length == cv.levelParams.length && endsInSortB cv.type
    | _ => false
  | _ => false

theorem headSortB_sound {env : Env} {x : Expr} (h : headSortB env x = true) : HeadSort env x := by
  unfold headSortB at h
  split at h
  · rename_i i t e
    exact Or.inl ⟨i, t, e, endsInSortB_sound h⟩
  · rename_i C us e
    split at h
    · rename_i cv caps hC
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr ⟨C, us, cv, caps, e, hC, h.1, endsInSortB_sound h.2⟩
    · contradiction
  · contradiction

/-- Is the term literally typed by a sort? -/
def sortTypedB (env : Env) (fuel d : Nat) (x : Expr) : Bool :=
  match levelType env fuel d x with
  | some (.sort _) => true
  | _ => false

theorem sortTypedB_sound {env : Env} {fuel d : Nat} {x : Expr} (h : sortTypedB env fuel d x = true) :
    ∃ p, LvlTy env d x (.sort p) := by
  unfold sortTypedB at h
  split at h
  · rename_i p e
    exact ⟨p, levelType_sound e⟩
  · contradiction

/-- The shapes at which the stuck comparison goes straight to the fallbacks. -/
def directB : Expr → Expr → Bool
  | .fvar i _, .fvar j _ => i != j
  | .const n _, .const m _ => n != m
  | .fvar _ _, .const _ _ => true
  | .const _ _, .fvar _ _ => true
  | .fvar _ _, .app _ _ => true
  | .app _ _, .fvar _ _ => true
  | .const _ _, .app _ _ => true
  | .app _ _, .const _ _ => true
  | .app f a, .app g b => (ConLeche.Expr.app f a).getAppArgs.length != (ConLeche.Expr.app g b).getAppArgs.length
  | _, _ => false

theorem directB_sound {x y : Expr} (h : directB x y = true) : Direct x y := by
  cases x <;> cases y <;> simp [directB] at h
  · exact .fvars h
  · exact .fvarConst
  · exact .fvarApp
  · exact .constFvar
  · exact .consts h
  · exact .constApp
  · exact .appFvar
  · exact .appConst
  · exact .lengths h

/-- The pair's standing facts. -/
def pairB (env : Env) (fuel d : Nat) (x y : Expr) : Bool :=
  inertB env x && inertB env y && !(x == y) && sortTypedB env fuel d x && sortTypedB env fuel d y &&
    (headSortB env x || headSortB env y)

theorem pairB_sound {env : Env} {fuel d : Nat} {x y : Expr} (h : pairB env fuel d x y = true) :
    Pair LvlTy env d x y := by
  unfold pairB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ix, iy⟩, ne⟩, tx⟩, ty⟩, hs⟩ := h
  obtain ⟨p, tx'⟩ := sortTypedB_sound tx
  obtain ⟨q, ty'⟩ := sortTypedB_sound ty
  exact Pair.mk' (inertB_sound ix) (inertB_sound iy) ne tx' ty'
    (hs.imp headSortB_sound headSortB_sound)

/-- The data of one atomic head: a telescope into a sort, its own sort decided nonzero. -/
def headDataB (env : Env) (fuel d : Nat) (h : Expr) : Bool :=
  match levelType env fuel d h with
  | some T =>
    endsInSortB T &&
      match levelType env fuel d T with
      | some (.sort u) => Level.isEquiv u .zero == some false
      | _ => false
  | none => false

theorem headDataB_sound {env : Env} {fuel d : Nat} {h : Expr} (hd : headDataB env fuel d h = true) :
    ∃ T u, LvlTy env d h T ∧ EndsInSort T ∧ LvlTy env d T (.sort u) ∧
      Level.isEquiv u .zero = some false := by
  unfold headDataB at hd
  split at hd
  · rename_i T e
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hd1, hd2⟩ := hd
    split at hd2
    · rename_i u e2
      simp only [beq_iff_eq] at hd2
      exact ⟨T, u, levelType_sound e, endsInSortB_sound hd1, levelType_sound e2, hd2⟩
    · simp at hd2
  · contradiction

/-- Two different atomic heads of sort-telescope types. -/
def headsApartB (env : Env) (fuel d : Nat) (h1 h2 : Expr) : Bool :=
  inertB env h1 && inertB env h2 && !(h1 == h2) && directB h1 h2 && (headSortB env h1 || headSortB env h2) &&
    headDataB env fuel d h1 && headDataB env fuel d h2

theorem headsApartB_sound {env : Env} {fuel d : Nat} {h1 h2 : Expr}
    (h : headsApartB env fuel d h1 h2 = true) : HeadsApart LvlTy env d h1 h2 := by
  unfold headsApartB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨i1, i2⟩, ne⟩, D⟩, hs⟩, d1⟩, d2⟩ := h
  exact ⟨inertB_sound i1, inertB_sound i2, ne, directB_sound D, hs.imp headSortB_sound headSortB_sound,
    headDataB_sound d1, headDataB_sound d2⟩

/-! ## The recursive check -/

mutual
/-- **The check**: a pair of terms is rigidly apart by a bounded descent. -/
def apartCheck (env : Env) (fuel d : Nat) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, x, y =>
    (directB x y && pairB env fuel d x y) ||
    (match x, y with
      | .app f a, .app g b =>
        pairB env fuel d x y &&
          (ConLeche.Expr.app f a).getAppArgs.length == (ConLeche.Expr.app g b).getAppArgs.length &&
          headsApartB env fuel d (ConLeche.Expr.app f a).getAppFn (ConLeche.Expr.app g b).getAppFn
      | _, _ => false) ||
    (pairB env fuel d x y && x.getAppFn == y.getAppFn &&
      x.getAppArgs.length == y.getAppArgs.length &&
      argsApartCheck env fuel d n x.getAppArgs y.getAppArgs)

/-- The arguments: equal up to sort levels until one apart pair. -/
def argsApartCheck (env : Env) (fuel d : Nat) : Nat → List Expr → List Expr → Bool
  | 0, _, _ => false
  | n + 1, a :: as, b :: bs =>
    apartCheck env fuel d n a b || (skelCheck a b && argsApartCheck env fuel d n as bs)
  | _, _, _ => false
end

/-- **Soundness of the check**: a successful check is an `Apart` derivation. -/
theorem apartCheck_sound (env : Env) (fuel d : Nat) : ∀ n : Nat,
    (∀ x y, apartCheck env fuel d n x y = true → Apart LvlTy env d x y) ∧
    (∀ as bs, argsApartCheck env fuel d n as bs = true → ArgsApart LvlTy env d as bs) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun x y h => by simp [apartCheck] at h, fun as bs h => by simp [argsApartCheck] at h⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro x y h
      unfold apartCheck at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (⟨hd, hp⟩ | h2) | ⟨⟨⟨hp, hfn⟩, hlen⟩, ha⟩
      · exact .direct (pairB_sound hp) (directB_sound hd)
      · cases x <;> cases y <;> simp at h2
        rename_i f a g b
        obtain ⟨⟨hp, hlen⟩, hh⟩ := h2
        exact .heads (pairB_sound hp) hlen (headsApartB_sound hh)
      · exact .spine (pairB_sound hp) hfn hlen (ih.2 _ _ ha)
    · intro as bs h
      cases as with
      | nil => simp [argsApartCheck] at h
      | cons a as =>
        cases bs with
        | nil => simp [argsApartCheck] at h
        | cons b bs =>
          simp only [argsApartCheck, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | ⟨hs, ht⟩
          · exact .here (ih.1 _ _ h)
          · obtain ⟨k, hk⟩ := skelCheck_skel a b hs
            exact .skip hk (ih.2 _ _ ht)

/-- **A successful check is the checker's `false`**, at every mode and eagerness. -/
theorem isDefEqCore_false_of_check {env : Env} {fuel d n : Nat} {x y : Expr}
    (h : apartCheck env fuel d n x y = true) (mode : CheckMode) (eager : Bool) :
    isDefEqCore mode eager env d x y = .ok false :=
  ((apartCheck_sound env fuel d n).1 x y h).run lvlTy_ok mode eager

/-- A successful check is a `RigidApart` of the class selection. -/
theorem rigidApart_of_check {env : Env} {fuel d n : Nat} {x y : Expr}
    (h : apartCheck env fuel d n x y = true) :
    VLean.FamilySoundness.NestedUnarySelection.RigidApart env d x y :=
  .general lvlTy_ok ((apartCheck_sound env fuel d n).1 x y h)

/-! ## A worked toy: `Prod Expr _` against `Prod FVarId _`, and a hole -/

section Toy

private def nm (s : String) : Name := .str .anonymous s
private def ty1 : Expr := .sort (.succ .zero)
private def toyEnv : Env :=
  ⟨[.indInfo ⟨nm "Prod", [], .forallE ty1 (.forallE ty1 ty1)⟩ {}, .indInfo ⟨nm "Expr", [], ty1⟩ {},
    .indInfo ⟨nm "FVarId", [], ty1⟩ {}], []⟩
private def prod (a b : String) : Expr :=
  .app (.app (.const (nm "Prod") []) (.const (nm a) [])) (.const (nm b) [])

example (mode : CheckMode) (eager : Bool) :
    isDefEqCore mode eager toyEnv 0 (prod "Expr" "Expr") (prod "FVarId" "Expr") = .ok false :=
  isDefEqCore_false_of_check (fuel := 20) (n := 6) (by decide) mode eager

example (mode : CheckMode) (eager : Bool) :
    isDefEqCore mode eager toyEnv 0 (prod "Expr" "FVarId") (prod "Expr" "Expr") = .ok false :=
  isDefEqCore_false_of_check (fuel := 20) (n := 6) (by decide) mode eager

example (mode : CheckMode) (eager : Bool) :
    isDefEqCore mode eager toyEnv 1 (.fvar 0 ty1) (prod "Expr" "Expr") = .ok false :=
  isDefEqCore_false_of_check (fuel := 20) (n := 6) (by decide) mode eager

example (mode : CheckMode) (eager : Bool) :
    isDefEqCore mode eager toyEnv 0 (.const (nm "Expr") []) (.const (nm "FVarId") []) = .ok false :=
  isDefEqCore_false_of_check (fuel := 20) (n := 6) (by decide) mode eager

end Toy

end VLean.FamilySoundness.NestedRigidCertificate
