import Proof.Families.NestedRigidCompare
import Proof.Families.NestedRigidHeads
import Proof.Families.NestedRigidIOCore
import Proof.Families.NestedLiteralMatching
import Proof.Families.NestedLiteralInference
import Proof.Families.NestedLiteralRules

/-!
# Class selection by positive match or positive apartness

`targetMajorNfs` keeps, of the table's rows whose constructor belongs to a class, those the class
matches (`targetClassMatch`). A recorded row of the same container at another key is no match: its
instantiation differs from the class's in some parameter. This module certifies both outcomes
from finite readings. A row is either a literal match (`KeyMatchLiteral`) or *apart*: its levels
differ, or the parameters agree literally up to one component, which is rigidly unequal, both sides
literally typed so that the earlier inferences do not fail. Rigid inequality is derived from the
checker's comparison (a free variable of a sort against an application of an inductive, and peeling
a unary inductive head), never assumed. The class selection is then exactly the rows that match.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedUnarySelection
open ConLeche VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedAliasCompare
  VLean.FamilySoundness.NestedLiteralInference VLean.FamilySoundness.NestedLiteralMatching

private abbrev Expr := ConLeche.Expr
private abbrev Level := ConLeche.Level
private abbrev Name := ConLeche.Name

/-! ## Rigid inequality of two terms -/

/-- **A rigid inequality**, derived from the structure of the two terms: a free variable of a sort
against an application of a stored unary inductive former to a term with a free variable, in either
orientation; or the same unary former applied to two rigidly unequal terms. -/
inductive RigidApart (env : Env) (d : Nat) : Expr → Expr → Prop
  | holeApp (i : Nat) (s : Level) (C : Name) (us : List Level) (x : Expr) (cv : ConstantVal)
      (caps : IndCaps) (dom : Expr) (r0 : Level) (hi : i < d) (hx : x.hasFvar = true)
      (hC : env.find? C = some (.indInfo cv caps)) (hne : C ≠ natSuccName)
      (hlen : us.length = cv.levelParams.length) (hty : cv.type = .forallE dom (.sort r0)) :
      RigidApart env d (.fvar i (.sort s)) (.app (.const C us) x)
  | appHole (i : Nat) (s : Level) (C : Name) (us : List Level) (x : Expr) (cv : ConstantVal)
      (caps : IndCaps) (dom : Expr) (r0 : Level) (hi : i < d) (hx : x.hasFvar = true)
      (hC : env.find? C = some (.indInfo cv caps)) (hne : C ≠ natSuccName)
      (hlen : us.length = cv.levelParams.length) (hty : cv.type = .forallE dom (.sort r0)) :
      RigidApart env d (.app (.const C us) x) (.fvar i (.sort s))
  | peel (C : Name) (us : List Level) (a b : Expr) (cv : ConstantVal) (caps : IndCaps) (dom : Expr)
      (r0 : Level) (hC : env.find? C = some (.indInfo cv caps)) (hne : C ≠ natSuccName)
      (hlen : us.length = cv.levelParams.length) (hty : cv.type = .forallE dom (.sort r0))
      (ha : a.hasFvar = true) (hb : b.hasFvar = true) (h : RigidApart env d a b) :
      RigidApart env d (.app (.const C us) a) (.app (.const C us) b)
  | general {Ty : VLean.FamilySoundness.NestedRigidHeads.Typing}
      (hT : VLean.FamilySoundness.NestedRigidHeads.TyOK Ty) {a b : Expr}
      (h : VLean.FamilySoundness.NestedRigidHeads.Apart Ty env d a b) : RigidApart env d a b
  | generalIO {Ty : VLean.FamilySoundness.NestedRigidHeads.Typing}
      (io : VLean.FamilySoundness.NestedRigidIORun.IOGrade Ty) {a b : Expr}
      (h : VLean.FamilySoundness.NestedRigidHeads.Apart Ty env d a b) : RigidApart env d a b

/-- **A rigid inequality is the checker's answer**: `isDefEqCore` returns `false`. -/
theorem RigidApart.run {env : Env} {d : Nat} {a b : Expr} (h : RigidApart env d a b) :
    isDefEqCore .verified false env d a b = .ok false := by
  induction h with
  | holeApp i s C us x cv caps dom r0 hi hx hC hne hlen hty =>
    obtain ⟨rr, hio⟩ := inferTypeIO_unary_former env d C us x hC hlen hty
    exact (isDefEqCore_fvar_app_ind_arg env d i hi s rr C us hx hC hne hio).1
  | appHole i s C us x cv caps dom r0 hi hx hC hne hlen hty =>
    obtain ⟨rr, hio⟩ := inferTypeIO_unary_former env d C us x hC hlen hty
    exact (isDefEqCore_fvar_app_ind_arg env d i hi s rr C us hx hC hne hio).2
  | peel C us a b cv caps dom r0 hC hne hlen hty ha hb h ih =>
    exact isDefEqCore_ind_peel_former env d C us hC hne hlen hty ha hb ih
  | general hT h => exact h.run hT .verified false
  | generalIO io h => exact VLean.FamilySoundness.NestedRigidIORun.Apart.run_io io h .verified false

/-! ## One parameter pair, matched or apart -/

/-- **One matched pair never changes the verdict of the rest.** -/
theorem targetParamsDefEq_pair_step {env : Env} {d : Nat} {absM : Expr → Expr} {pfvs : List Expr}
    {a b : Expr} {as bs : List Expr} {r : Except CheckError Bool}
    (h : ParamPairLit env absM pfvs a b)
    (tail : targetParamsDefEq (pureOps .verified) env d absM pfvs as bs = r) :
    targetParamsDefEq (pureOps .verified) env d absM pfvs (a :: as) (b :: bs) = r := by
  obtain ⟨ha, hb, hfa, hfb, hmatch⟩ := h
  unfold targetParamsDefEq
  simp only [ha, hb, hfa, hfb, beq_self_eq_true, Bool.true_and, decide_true, ite_true]
  rcases hmatch with heq | ⟨N, C, hp, ho⟩
  · simp [heq, tail]
  · rcases ho with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false := by
        rw [e1, e2]; simp [beq_eq_false_iff_ne, hp.ne]
      obtain ⟨t1, i1⟩ := hp.inferN d
      obtain ⟨t2, i2⟩ := hp.inferC d
      have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
          (absM (targetCanonParams pfvs b)) = .ok true := by rw [e1, e2]; exact (hp.run d).1
      have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok t1 := by
        rw [e1]; exact i1
      have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok t2 := by
        rw [e2]; exact i2
      simp only [hne, j1, j2, hd, tail, bind, Except.bind, pure, Except.pure]
      simp
    · have hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false := by
        rw [e1, e2]; simp [beq_eq_false_iff_ne, Ne.symm hp.ne]
      obtain ⟨t1, i1⟩ := hp.inferC d
      obtain ⟨t2, i2⟩ := hp.inferN d
      have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
          (absM (targetCanonParams pfvs b)) = .ok true := by rw [e1, e2]; exact (hp.run d).2
      have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok t1 := by
        rw [e1]; exact i1
      have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok t2 := by
        rw [e2]; exact i2
      simp only [hne, j1, j2, hd, tail, bind, Except.bind, pure, Except.pure]
      simp

/-- **One parameter pair, apart**: either it is not closed over the openers (`targetParamsDefEq`
answers `false` before any inference), or it is closed, the two moved and abstracted terms differ,
both are literally typed, and they are rigidly unequal. -/
inductive ParamApart (env : Env) (absM : Expr → Expr) (pfvs : List Expr) (d : Nat) :
    Expr → Expr → Prop
  | open_ {a b : Expr}
      (h : (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) &&
        decide (b.fvarB ≤ pfvs.length)) = false) : ParamApart env absM pfvs d a b
  | rigid {a b : Expr} {ta tb : Expr}
      (ha : a.bvarB = 0) (hb : b.bvarB = 0) (hfa : a.fvarB ≤ pfvs.length)
      (hfb : b.fvarB ≤ pfvs.length)
      (hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false)
      (ia : LiteralInfer env d (absM (targetCanonParams pfvs a)) ta)
      (ib : LiteralInfer env d (absM (targetCanonParams pfvs b)) tb)
      (r : RigidApart env d (absM (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b))) :
      ParamApart env absM pfvs d a b
  /-- The same, with the two terms typed at any judgment run by the checker's inference (for
  instance the level-compared `InferWith levelCmp`). -/
  | rigidTy {Ty : VLean.FamilySoundness.NestedRigidHeads.Typing}
      (hT : VLean.FamilySoundness.NestedRigidHeads.TyOK Ty) {a b : Expr} {ta tb : Expr}
      (ha : a.bvarB = 0) (hb : b.bvarB = 0) (hfa : a.fvarB ≤ pfvs.length)
      (hfb : b.fvarB ≤ pfvs.length)
      (hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false)
      (ia : Ty env d (absM (targetCanonParams pfvs a)) ta)
      (ib : Ty env d (absM (targetCanonParams pfvs b)) tb)
      (r : RigidApart env d (absM (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b))) :
      ParamApart env absM pfvs d a b
  | typed {Ty : VLean.FamilySoundness.NestedRigidHeads.Typing}
      (typed : ∀ env d e ty, Ty env d e ty → inferTypeCore .verified false env d e = .ok ty) {a b : Expr} {ta tb : Expr}
      (ha : a.bvarB = 0) (hb : b.bvarB = 0) (hfa : a.fvarB ≤ pfvs.length)
      (hfb : b.fvarB ≤ pfvs.length)
      (hne : (absM (targetCanonParams pfvs a) == absM (targetCanonParams pfvs b)) = false)
      (ia : Ty env d (absM (targetCanonParams pfvs a)) ta)
      (ib : Ty env d (absM (targetCanonParams pfvs b)) tb)
      (r : RigidApart env d (absM (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b))) :
      ParamApart env absM pfvs d a b

/-- The parameter lists, matched up to one rigidly unequal component, or of different lengths. -/
inductive ParamsApart (env : Env) (absM : Expr → Expr) (pfvs : List Expr) (d : Nat) :
    List Expr → List Expr → Prop
  | here {a b : Expr} {as bs : List Expr} (h : ParamApart env absM pfvs d a b) :
      ParamsApart env absM pfvs d (a :: as) (b :: bs)
  | skip {a b : Expr} {as bs : List Expr} (m : ParamPairLit env absM pfvs a b)
      (t : ParamsApart env absM pfvs d as bs) : ParamsApart env absM pfvs d (a :: as) (b :: bs)
  | shortL {b : Expr} {bs : List Expr} : ParamsApart env absM pfvs d [] (b :: bs)
  | shortR {a : Expr} {as : List Expr} : ParamsApart env absM pfvs d (a :: as) []

theorem targetParamsDefEq_of_apart {env : Env} {d : Nat} {absM : Expr → Expr} {pfvs : List Expr} :
    ∀ {as bs : List Expr}, ParamsApart env absM pfvs d as bs →
      targetParamsDefEq (pureOps .verified) env d absM pfvs as bs = .ok false
  | _, _, .shortL => rfl
  | _, _, .shortR => rfl
  | _, _, .skip m t => targetParamsDefEq_pair_step m (targetParamsDefEq_of_apart t)
  | _, _, @ParamsApart.here _ _ _ _ a b as bs (.open_ h) => by
    unfold targetParamsDefEq
    simp only [h, Bool.false_eq_true, ite_false, pure, Except.pure]
  | _, _, @ParamsApart.here _ _ _ _ a b as bs (.rigid ha hb hfa hfb hne ia ib r) => by
    have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok _ :=
      ia.run .verified false
    have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok _ :=
      ib.run .verified false
    have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
        (absM (targetCanonParams pfvs b)) = .ok false := r.run
    unfold targetParamsDefEq
    simp only [ha, hb, hfa, hfb, beq_self_eq_true, Bool.true_and, decide_true, ite_true, hne,
      Bool.false_eq_true, ite_false, j1, j2, hd, bind, Except.bind, pure, Except.pure]
  | _, _, @ParamsApart.here _ _ _ _ a b as bs (.rigidTy hT ha hb hfa hfb hne ia ib r) => by
    have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok _ :=
      hT.core _ _ _ _ ia .verified false
    have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok _ :=
      hT.core _ _ _ _ ib .verified false
    have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
        (absM (targetCanonParams pfvs b)) = .ok false := r.run
    unfold targetParamsDefEq
    simp only [ha, hb, hfa, hfb, beq_self_eq_true, Bool.true_and, decide_true, ite_true, hne,
      Bool.false_eq_true, ite_false, j1, j2, hd, bind, Except.bind, pure, Except.pure]
  | _, _, @ParamsApart.here _ _ _ _ a b as bs (.typed typed ha hb hfa hfb hne ia ib r) => by
    have j1 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs a)) = .ok _ :=
      typed _ _ _ _ ia
    have j2 : (pureOps .verified).inferType env d (absM (targetCanonParams pfvs b)) = .ok _ :=
      typed _ _ _ _ ib
    have hd : (pureOps .verified).isDefEq env d (absM (targetCanonParams pfvs a))
        (absM (targetCanonParams pfvs b)) = .ok false := r.run
    unfold targetParamsDefEq
    simp only [ha, hb, hfa, hfb, beq_self_eq_true, Bool.true_and, decide_true, ite_true, hne,
      Bool.false_eq_true, ite_false, j1, j2, hd, bind, Except.bind, pure, Except.pure]

/-! ## A class against a recorded instantiation -/

/-- **A class is apart from a recorded instantiation `(us, ds)`**: its levels are not positively
equivalent, or they are and the parameters are apart. -/
def KeyApart (env : Env) (p : BlockShape) (formerTys : List Expr) (M : TargetMajor)
    (us : List Level) (ds : List Expr) : Prop :=
  (Level.isEquivList M.lvls us == some true) = false ∨
    (Level.isEquivList M.lvls us = some true ∧
      ParamsApart env (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length))
        M.pfvs (M.pfvs.length + formerTys.length) M.ds ds)

/-- **An apart key is the checker's `false`.** -/
theorem KeyApart.run {env : Env} {p : BlockShape} {formerTys : List Expr} {M : TargetMajor}
    {us : List Level} {ds : List Expr} (h : KeyApart env p formerTys M us ds) :
    targetClassMatch (pureOps .verified) env p formerTys M.pfvs M.lvls M.ds us ds = .ok false := by
  rcases h with hl | ⟨hl, hp⟩
  · simp [targetClassMatch, hl, pure, Except.pure]
  · have := targetParamsDefEq_of_apart hp
    simp [targetClassMatch, hl, this]

/-- A class cannot both match and be apart from one key. -/
theorem not_match_of_apart {env : Env} {p : BlockShape} {formerTys : List Expr} {M : TargetMajor}
    {us : List Level} {ds : List Expr} (h : KeyApart env p formerTys M us ds) :
    ¬ KeyMatchLiteral env p formerTys M us ds := fun m => by
  have a := h.run
  have b := m.run
  rw [a] at b
  cases b

/-! ## The selected rows -/

open Classical in
/-- **The rows a class selects**: those of its constructors' names whose key it matches literally. -/
noncomputable def keyRows (env : Env) (p : BlockShape) (formerTys : List Expr) (M : TargetMajor)
    (table : List NestCtorNf) : List NestCtorNf :=
  table.filter fun e => M.ctors.any (·.1.name == e.ctor) &&
    decide (KeyMatchLiteral env p formerTys M e.lvls e.ds)

open Classical in
/-- **The class's rows, from a selection certificate**: every row of the class's constructors is a
literal match or apart from the class (rows of the same container at other keys). The actual
`targetMajorNfs` returns exactly the matching rows. -/
theorem targetMajorNfs_of_select {env : Env} {p : BlockShape} {formerTys : List Expr}
    (M : TargetMajor) : ∀ table : List NestCtorNf,
      (∀ e ∈ table, M.ctors.any (·.1.name == e.ctor) = true →
        KeyMatchLiteral env p formerTys M e.lvls e.ds ∨ KeyApart env p formerTys M e.lvls e.ds) →
      targetMajorNfs (pureOps .verified) env p formerTys M.pfvs M.lvls M.ds M.ctors table =
        .ok (keyRows env p formerTys M table)
  | [], _ => rfl
  | e :: table, h => by
    have tail := targetMajorNfs_of_select M table (fun e he => h e (List.mem_cons_of_mem _ he))
    by_cases has : M.ctors.any (·.1.name == e.ctor) = true
    · rcases h e (List.mem_cons_self ..) has with m | a
      · have key := m.run
        have dm : decide (KeyMatchLiteral env p formerTys M e.lvls e.ds) = true := by simpa using m
        simp [targetMajorNfs, tail, has, key, keyRows, dm, bind, Except.bind, pure,
          Except.pure]
      · have key := a.run
        have dm : decide (KeyMatchLiteral env p formerTys M e.lvls e.ds) = false := by
          simpa using not_match_of_apart a
        simp [targetMajorNfs, tail, has, key, keyRows, dm, bind, Except.bind, pure,
          Except.pure]
    · have no : M.ctors.any (·.1.name == e.ctor) = false := Bool.eq_false_iff.mpr has
      simp [targetMajorNfs, tail, no, keyRows, bind, Except.bind, pure, Except.pure]

/-- The selection certificate of a class set against the table. -/
def SelectsTable (env : Env) (p : BlockShape) (formerTys : List Expr) (Ms : List TargetMajor)
    (table : List NestCtorNf) : Prop :=
  ∀ M ∈ Ms, ∀ e ∈ table, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatchLiteral env p formerTys M e.lvls e.ds ∨ KeyApart env p formerTys M e.lvls e.ds

/-- The classes with the rows they select. -/
noncomputable def selectedByKey (env : Env) (p : BlockShape) (formerTys : List Expr)
    (table : List NestCtorNf) (Ms : List TargetMajor) : List TargetMajor :=
  Ms.map fun M => { M with nfs := keyRows env p formerTys M table }

/-- **`classesNfs` returns exactly the certified selection.** -/
theorem classesNfs_of_select {env : Env} {p : BlockShape} {formerTys : List Expr}
    (table : List NestCtorNf) : ∀ Ms : List TargetMajor,
      SelectsTable env p formerTys Ms table →
      classesNfs (pureOps .verified) env p formerTys table Ms =
        .ok (selectedByKey env p formerTys table Ms)
  | [], _ => rfl
  | M :: Ms, h => by
    have head := targetMajorNfs_of_select (env := env) (p := p) (formerTys := formerTys) M table
      (h M (List.mem_cons_self ..))
    have tail := classesNfs_of_select table Ms (fun N hN => h N (List.mem_cons_of_mem _ hN))
    simp [classesNfs, head, tail, selectedByKey, bind, Except.bind, pure, Except.pure]

open Classical in
/-- When every row of a class's constructors matches, the selection is the whole name-filtered
table (the earlier all-match certificate is the special case). -/
theorem keyRows_eq_selectedRows {env : Env} {p : BlockShape} {formerTys : List Expr}
    (M : TargetMajor) (table : List NestCtorNf)
    (h : ∀ e ∈ table, M.ctors.any (·.1.name == e.ctor) = true →
      KeyMatchLiteral env p formerTys M e.lvls e.ds) :
    keyRows env p formerTys M table = selectedRows M table := by
  unfold keyRows selectedRows
  apply List.filter_congr
  intro e he
  by_cases has : M.ctors.any (·.1.name == e.ctor) = true
  · have := h e he has
    simp [has, this]
  · simp [has]

end VLean.FamilySoundness.NestedUnarySelection
