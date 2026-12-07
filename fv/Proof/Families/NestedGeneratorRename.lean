import Proof.TermAdmission.PublicRename
import ConLeche.Kernel.Inductives.GenRec

/-!
# The recursor generator commutes with a renaming of constants

`renameExpr c u` renames constants by `c` and level parameters by `u`, leaving bound and free
variables, literals and the binder structure alone. The generator's term operations (abstraction,
opening and closing of telescopes, instantiation along a telescope) commute with it, and so do the
generator's types: with the classes, slots, constructors and prefix renamed, every generated
recursor type is the renamed one. The generator compares constant names only in the finite lookups
of `prefixBinders` and `classGenRule` (the constructor the slot names); those commute under
injectivity of `c` on the finitely many constructor names involved.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedGeneratorRename
open ConLeche VLean.TermAdmission.PublicRename

/-! ## Term helpers -/

theorem renameExpr_abstract1 (c u : Name → Name) (e : Expr) (d k : Nat) :
    renameExpr c u (e.abstract1 d k) = (renameExpr c u e).abstract1 d k := by
  induction e generalizing k with
  | fvar idx ty => by_cases h : idx = d <;> simp [Expr.abstract1, renameExpr, h]
  | _ => simp_all [Expr.abstract1, renameExpr]

theorem renameExpr_closeTelescope (c u : Name → Name) :
    ∀ (ds : List Expr) (i : Nat) (b : Expr),
      renameExpr c u (closeTelescope ds i b) =
        closeTelescope (ds.map (renameExpr c u)) i (renameExpr c u b)
  | [], _, _ => rfl
  | d :: ds, i, b => by
    simp [closeTelescope, renameExpr, renameExpr_abstract1, renameExpr_closeTelescope c u ds (i + 1) b]

theorem renameExpr_closeLams (c u : Name → Name) :
    ∀ (ds : List Expr) (i : Nat) (b : Expr),
      renameExpr c u (closeLams ds i b) =
        closeLams (ds.map (renameExpr c u)) i (renameExpr c u b)
  | [], _, _ => rfl
  | d :: ds, i, b => by
    simp [closeLams, renameExpr, renameExpr_abstract1, renameExpr_closeLams c u ds (i + 1) b]

theorem renameExpr_instPisWith (c u : Name → Name) :
    ∀ (as : List Expr) (e : Expr),
      (instPisWith as e).map (renameExpr c u) = instPisWith (as.map (renameExpr c u)) (renameExpr c u e)
  | [], e => rfl
  | a :: as, .forallE t b => by
    simp [instPisWith, renameExpr, renameExpr_instantiate1, renameExpr_instPisWith c u as]
  | a :: as, .bvar _ => rfl
  | a :: as, .fvar _ _ => rfl
  | a :: as, .sort _ => rfl
  | a :: as, .const _ _ => rfl
  | a :: as, .app _ _ => rfl
  | a :: as, .lam _ _ => rfl
  | a :: as, .letE _ _ _ => rfl
  | a :: as, .lit _ => rfl
  | a :: as, .proj _ _ _ => rfl

theorem renameExpr_openPisAtFvars (c u : Name → Name) :
    ∀ (n : Nat) (e : Expr) (d : Nat),
      (openPisAtFvars n e d).map (fun p => (p.1.map (renameExpr c u), renameExpr c u p.2)) =
        openPisAtFvars n (renameExpr c u e) d
  | 0, e, d => rfl
  | n + 1, .forallE t b, d => by
    have ih := renameExpr_openPisAtFvars c u n (b.instantiate1 (.fvar d t) 0) (d + 1)
    simp only [openPisAtFvars, renameExpr, renameExpr_instantiate1] at ih ⊢
    cases h : openPisAtFvars n (b.instantiate1 (.fvar d t)) (d + 1) with
    | none => rw [h] at ih; simp at ih; simp [← ih]
    | some q =>
      rw [h] at ih
      simp at ih
      simp [← ih, renameExpr]
  | n + 1, .bvar _, d => rfl
  | n + 1, .fvar _ _, d => rfl
  | n + 1, .sort _, d => rfl
  | n + 1, .const _ _, d => rfl
  | n + 1, .app _ _, d => rfl
  | n + 1, .lam _ _, d => rfl
  | n + 1, .letE _ _ _, d => rfl
  | n + 1, .lit _, d => rfl
  | n + 1, .proj _ _ _, d => rfl

theorem renameExpr_targetPiDomsWith (c u : Name → Name) :
    ∀ (xs : List Expr) (e : Expr),
      (targetPiDomsWith xs e).map (List.map (renameExpr c u)) =
        targetPiDomsWith (xs.map (renameExpr c u)) (renameExpr c u e)
  | [], e => rfl
  | x :: xs, .forallE d b => by
    have ih := renameExpr_targetPiDomsWith c u xs (b.instantiate1 x 0)
    rw [renameExpr_instantiate1] at ih
    simp only [targetPiDomsWith, renameExpr, List.map_cons]
    rw [← ih]
    cases targetPiDomsWith xs (b.instantiate1 x) <;> rfl
  | x :: xs, .bvar _ => rfl
  | x :: xs, .fvar _ _ => rfl
  | x :: xs, .sort _ => rfl
  | x :: xs, .const _ _ => rfl
  | x :: xs, .app _ _ => rfl
  | x :: xs, .lam _ _ => rfl
  | x :: xs, .letE _ _ _ => rfl
  | x :: xs, .lit _ => rfl
  | x :: xs, .proj _ _ _ => rfl

theorem renameExpr_fvarTypeD (c u : Name → Name) (e : Expr) :
    renameExpr c u e.fvarTypeD = (renameExpr c u e).fvarTypeD := by
  cases e <;> simp [Expr.fvarTypeD, renameExpr]

theorem getD_map_default {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (hf : f default = default)
    (l : List α) (q : Nat) : (l.map f).getD q default = f (l.getD q default) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[q]? <;> simp [hf]

theorem mapM_option_map {α β γ : Type} (f : α → Option β) (f' : α → Option γ) (r : β → γ) :
    ∀ (L : List α), (∀ a ∈ L, (f a).map r = f' a) →
      (L.mapM f).map (List.map r) = L.mapM f'
  | [], _ => rfl
  | a :: L, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := mapM_option_map f f' r L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.mapM_cons]
    cases hf : f a with
    | none => rw [hf] at ha; simp at ha; simp [← ha]
    | some b =>
      rw [hf] at ha
      simp at ha
      rw [← ha]
      cases hL : L.mapM f with
      | none => rw [hL] at ih; simp [← ih]
      | some bs => rw [hL] at ih; simp at ih; simp [← ih]

theorem filterMapM_option_map {α β γ : Type} (f : α → Option (Option β)) (f' : α → Option (Option γ))
    (r : β → γ) :
    ∀ (L : List α), (∀ a ∈ L, (f a).map (Option.map r) = f' a) →
      (L.filterMapM f).map (List.map r) = L.filterMapM f'
  | [], _ => by simp [List.filterMapM_nil]
  | a :: L, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := filterMapM_option_map f f' r L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.filterMapM_cons, List.filterMapM_cons]
    cases hf : f a with
    | none => rw [hf] at ha; simp at ha; simp [← ha]
    | some o =>
      rw [hf] at ha
      simp at ha
      rw [← ha]
      cases o with
      | none => simpa using ih
      | some b =>
        simp only [Option.map, Option.bind_some, bind, Option.bind, pure]
        cases hL : L.filterMapM f with
        | none => rw [hL] at ih; simp [← ih]
        | some bs => rw [hL] at ih; simp at ih; simp [← ih]

/-- The recursor lookup, renamed. -/
def mapRecOf (c : Name → Name) (recOf : Nat → Option Name) : Nat → Option Name :=
  fun t => (recOf t).map c

/-! ## The renamed generator -/

def renameClassKey (c u : Name → Name) (k : ClassKey) : ClassKey :=
  ⟨c k.ind, k.lvls.map (renameLevel u), k.ds.map (renameExpr c u)⟩

def renameClassSlot (c u : Name → Name) : ClassSlot → ClassSlot
  | .motive k => .motive (renameClassKey c u k)
  | .minor cls C ihs => .minor cls (c C) ihs

def renameNestCtorNf (c u : Name → Name) (e : NestCtorNf) : NestCtorNf :=
  ⟨c e.ctor, e.lvls.map (renameLevel u), e.ds.map (renameExpr c u), renameExpr c u e.ty⟩

def renameTargetMajor (c u : Name → Name) (M : TargetMajor) : TargetMajor :=
  { ind := c M.ind, lvls := M.lvls.map (renameLevel u), ds := M.ds.map (renameExpr c u),
    nPc := M.nPc, nIdx := M.nIdx,
    ctors := M.ctors.map fun x => (renameConstantVal c u x.1, x.2), member := M.member,
    nfs := M.nfs.map (renameNestCtorNf c u), pfvs := M.pfvs.map (renameExpr c u) }

def renameClassCtor (c u : Name → Name) (x : ClassCtor) : ClassCtor :=
  { cv := renameConstantVal c u x.cv, nF := x.nF, kinds := x.kinds, tyD := renameExpr c u x.tyD,
    tyN := renameExpr c u x.tyN }

def renameClassGen (c u : Name → Name) (g : ClassGen) : ClassGen :=
  { nP := g.nP, params := g.params.map (renameExpr c u), cls := g.cls.map (renameTargetMajor c u),
    formerTys := g.formerTys.map (renameExpr c u), slots := g.slots.map (renameClassSlot c u),
    ctors := g.ctors.map (·.map (renameClassCtor c u)), elim := renameLevel u g.elim,
    pre := g.pre.map (renameExpr c u) }

section Generator

variable (c u : Name → Name) (hanon : c .anonymous = .anonymous)
include hanon

theorem renameTargetMajor_default : renameTargetMajor c u default = default := by
  have h1 : (default : TargetMajor).ind = .anonymous := rfl
  have h2 : (default : TargetMajor).lvls = [] := rfl
  have h3 : (default : TargetMajor).ds = [] := rfl
  have h4 : (default : TargetMajor).ctors = [] := rfl
  have h5 : (default : TargetMajor).nfs = [] := rfl
  have h6 : (default : TargetMajor).pfvs = [] := rfl
  simp only [renameTargetMajor, h1, h2, h3, h4, h5, h6, hanon, List.map_nil]
  rfl

theorem renameClassSlot_default : renameClassSlot c u default = default := by
  show renameClassSlot c u (.motive default) = .motive default
  have h1 : (default : ClassKey).ind = .anonymous := rfl
  have h2 : (default : ClassKey).lvls = [] := rfl
  have h3 : (default : ClassKey).ds = [] := rfl
  simp only [renameClassSlot, renameClassKey, h1, h2, h3, hanon, List.map_nil]
  rfl

theorem renameClassCtor_default : renameClassCtor c u default = default := by
  have h1 : (default : ClassCtor).cv = default := rfl
  have h2 : (default : ClassCtor).tyD = default := rfl
  have h3 : (default : ClassCtor).tyN = default := rfl
  have h4 : (default : ConstantVal).name = .anonymous := rfl
  have h5 : (default : ConstantVal).levelParams = [] := rfl
  have h6 : (default : ConstantVal).type = default := rfl
  simp only [renameClassCtor, renameConstantVal, h1, h2, h3, h4, h5, h6, hanon, List.map_nil]
  rfl

omit hanon in
theorem binder_rename (g : ClassGen) (x : Expr) :
    (renameClassGen c u g).binder (renameExpr c u x) = renameExpr c u (g.binder x) := by
  simp [ClassGen.binder, renameExpr_fvarTypeD]

omit hanon in
theorem slotVar_rename (g : ClassGen) (s : Nat) :
    (renameClassGen c u g).slotVar s = renameExpr c u (g.slotVar s) := rfl

omit hanon in
theorem motiveSlot_rename (g : ClassGen) (k : Nat) :
    ClassRead.motiveSlot ⟨(renameClassGen c u g).slots, []⟩ k = ClassRead.motiveSlot ⟨g.slots, []⟩ k := by
  unfold ClassRead.motiveSlot
  simp only [renameClassGen, List.length_map]
  congr 1
  apply List.filter_congr
  intro s _
  simp only [List.getElem?_map]
  cases hs : g.slots[s]? with
  | none => rfl
  | some sl => cases sl <;> rfl

omit hanon in
theorem motVar_rename (g : ClassGen) (k : Nat) :
    (renameClassGen c u g).motVar k = renameExpr c u (g.motVar k) := by
  unfold ClassGen.motVar
  rw [motiveSlot_rename]
  rfl

theorem major_rename (g : ClassGen) (k d : Nat) :
    (g.major k d).map (fun p => (p.1.map (renameExpr c u), renameExpr c u p.2)) =
      (renameClassGen c u g).major k d := by
  have hcls : (renameClassGen c u g).cls.getD k default = renameTargetMajor c u (g.cls.getD k default) :=
    getD_map_default _ (renameTargetMajor_default c u hanon) _ _
  have hft : (renameClassGen c u g).formerTys.getD k default = renameExpr c u (g.formerTys.getD k default) :=
    getD_map_default (renameExpr c u) rfl _ _
  unfold ClassGen.major
  rw [hcls, hft]
  generalize g.cls.getD k default = ci
  generalize g.formerTys.getD k default = ft
  simp only [renameTargetMajor]
  rw [← renameExpr_instPisWith c u ci.ds ft]
  cases instPisWith ci.ds ft with
  | none => rfl
  | some ty =>
    dsimp only [bind, Option.bind, pure]
    simp only [Option.map_some]
    rw [← renameExpr_openPisAtFvars c u ci.nIdx ty d]
    cases openPisAtFvars ci.nIdx ty d with
    | none => rfl
    | some q =>
      simp [renameExpr_mkAppN, renameExpr, List.map_append]

omit hanon in
theorem map_binder_rename (ifs : List Expr) :
    (ifs.map classBinder).map (renameExpr c u) = (ifs.map (renameExpr c u)).map classBinder := by
  simp [List.map_map, Function.comp_def, classBinder, renameExpr_fvarTypeD]

omit hanon in
theorem map_gbinder_rename (g : ClassGen) (ifs : List Expr) :
    (ifs.map g.binder).map (renameExpr c u) =
      (ifs.map (renameExpr c u)).map (renameClassGen c u g).binder := by
  simp [List.map_map, Function.comp_def, ClassGen.binder, renameExpr_fvarTypeD]

theorem motiveTy_rename (g : ClassGen) (k d : Nat) :
    (g.motiveTy k d).map (renameExpr c u) = (renameClassGen c u g).motiveTy k d := by
  unfold ClassGen.motiveTy
  rw [← major_rename c u hanon g k d]
  cases g.major k d with
  | none => rfl
  | some q =>
    obtain ⟨ifs, maj⟩ := q
    have e := renameExpr_closeTelescope c u (ifs.map classBinder) d (.forallE maj (.sort g.elim))
    rw [map_binder_rename] at e
    dsimp only [bind, Option.bind, pure]
    simp only [Option.map_some]
    rw [e]
    rfl

/-- **The generated recursor type commutes with the renaming.** -/
theorem classGenRecTy_rename (g : ClassGen) (k : Nat) :
    (classGenRecTy g k).map (renameExpr c u) = classGenRecTy (renameClassGen c u g) k := by
  unfold classGenRecTy
  have hpre : (renameClassGen c u g).pre = g.pre.map (renameExpr c u) := rfl
  simp only [hpre, List.length_map]
  rw [← major_rename c u hanon g k g.pre.length]
  cases g.major k g.pre.length with
  | none => rfl
  | some q =>
    obtain ⟨ifs, maj⟩ := q
    have hm := motVar_rename c u g k
    have e := renameExpr_closeTelescope c u (g.pre ++ ifs.map g.binder ++ [maj]) 0
      (Expr.mkAppN (g.motVar k) (ifs ++ [.fvar (g.pre.length + ifs.length) maj]))
    dsimp only [bind, Option.bind, pure]
    simp only [Option.map_some]
    rw [e]
    simp only [List.map_append, List.map_cons, List.map_nil, map_gbinder_rename, renameExpr_mkAppN, hm,
      List.length_map, renameExpr]

theorem ihParts_rename (g : ClassGen) (t tele : Nat) (w : Expr) (d : Nat) :
    (g.ihParts t tele w d).map (fun p => (p.1.map (renameExpr c u), p.2.map (renameExpr c u))) =
      (renameClassGen c u g).ihParts t tele (renameExpr c u w) d := by
  have hcls : (renameClassGen c u g).cls.getD t default = renameTargetMajor c u (g.cls.getD t default) :=
    getD_map_default _ (renameTargetMajor_default c u hanon) _ _
  unfold ClassGen.ihParts
  rw [hcls]
  generalize g.cls.getD t default = ci
  have h := renameExpr_openPisAtFvars c u tele w d
  simp only [renameTargetMajor]
  rw [← h]
  cases openPisAtFvars tele w d with
  | none => rfl
  | some q =>
    obtain ⟨xs, leaf⟩ := q
    dsimp only [bind, Option.bind, pure]
    simp [renameExpr_getAppArgs, List.map_drop]

omit hanon in
theorem rcc_nF (x : ClassCtor) : (renameClassCtor c u x).nF = x.nF := rfl
omit hanon in
theorem rcc_tyD (x : ClassCtor) : (renameClassCtor c u x).tyD = renameExpr c u x.tyD := rfl
omit hanon in
theorem rcc_tyN (x : ClassCtor) : (renameClassCtor c u x).tyN = renameExpr c u x.tyN := rfl
omit hanon in
theorem rcc_kinds (x : ClassCtor) : (renameClassCtor c u x).kinds = x.kinds := rfl
omit hanon in
theorem rcc_cvname (x : ClassCtor) : (renameClassCtor c u x).cv.name = c x.cv.name := rfl

/-- One inductive hypothesis of a minor premise, as `minorTy` builds it. -/
def ihOf (g : ClassGen) (d : Nat) (x : ClassCtor) (fvs ws : List Expr)
    (recs : List (Nat × Nat × Nat)) (l : Nat) : Option Expr := do
  let (i, t, tele) := recs.getD l default
  let e := d + x.nF + l
  let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
  pure (closeTelescope (xs.map g.binder) e
    (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])))

theorem ihOf_rename (g : ClassGen) (d : Nat) (x : ClassCtor) (fvs ws : List Expr)
    (recs : List (Nat × Nat × Nat)) (l : Nat) :
    (ihOf g d x fvs ws recs l).map (renameExpr c u) =
      ihOf (renameClassGen c u g) d (renameClassCtor c u x) (fvs.map (renameExpr c u))
        (ws.map (renameExpr c u)) recs l := by
  unfold ihOf
  obtain ⟨i, t, tele⟩ := recs.getD l default
  simp only [renameClassCtor]
  have hw : (ws.map (renameExpr c u)).getD i default = renameExpr c u (ws.getD i default) :=
    getD_map_default (renameExpr c u) rfl _ _
  have hf : (fvs.map (renameExpr c u)).getD i default = renameExpr c u (fvs.getD i default) :=
    getD_map_default (renameExpr c u) rfl _ _
  rw [hw, hf, ← ihParts_rename c u hanon g t tele (ws.getD i default) (d + x.nF + l)]
  cases g.ihParts t tele (ws.getD i default) (d + x.nF + l) with
  | none => rfl
  | some q =>
    obtain ⟨xs, idx⟩ := q
    dsimp only [bind, Option.bind, pure]
    simp only [Option.map_some]
    have e := renameExpr_closeTelescope c u (xs.map g.binder) (d + x.nF + l)
      (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs]))
    have hm := motVar_rename c u g t
    simp only [renameExpr_mkAppN, hm, List.map_append, List.map_cons, List.map_nil] at e
    rw [e, map_gbinder_rename, hm]

omit hanon in
theorem minorTy_eq (g : ClassGen) (k : Nat) (x : ClassCtor) (d : Nat) :
    g.minorTy k x d = (do
      let ci := g.cls.getD k default
      let (fvs, res) ← openPisAtFvars x.nF x.tyD d
      let ws ← targetPiDomsWith fvs x.tyN
      let recs := (List.range x.nF).filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      let ihs ← (List.range recs.length).mapM (ihOf g d x fvs ws recs)
      let concl := Expr.mkAppN (g.motVar k)
        (res.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])
      pure (closeTelescope (fvs.map g.binder ++ ihs) d concl)) := rfl

theorem minorTy_rename (g : ClassGen) (k : Nat) (x : ClassCtor) (d : Nat) :
    (g.minorTy k x d).map (renameExpr c u) =
      (renameClassGen c u g).minorTy k (renameClassCtor c u x) d := by
  rw [minorTy_eq, minorTy_eq]
  have hcls : (renameClassGen c u g).cls.getD k default = renameTargetMajor c u (g.cls.getD k default) :=
    getD_map_default _ (renameTargetMajor_default c u hanon) _ _
  rw [hcls]
  generalize g.cls.getD k default = ci
  simp only [rcc_nF, rcc_tyD, rcc_tyN, rcc_kinds, rcc_cvname, renameTargetMajor]
  rw [← renameExpr_openPisAtFvars c u x.nF x.tyD d]
  cases openPisAtFvars x.nF x.tyD d with
  | none => rfl
  | some q =>
    obtain ⟨fvs, res⟩ := q
    dsimp only [bind, Option.bind, pure]
    simp only [Option.map_some]
    rw [← renameExpr_targetPiDomsWith c u fvs x.tyN]
    cases targetPiDomsWith fvs x.tyN with
    | none => rfl
    | some ws =>
      dsimp only [bind, Option.bind, pure, Option.map]
      have hI := mapM_option_map (ihOf g d x fvs ws
          ((List.range x.nF).filterMap fun i =>
            match x.kinds.getD i .ordinary with
            | .recursive t tele => some (i, t, tele)
            | .ordinary => none))
        (ihOf (renameClassGen c u g) d (renameClassCtor c u x) (fvs.map (renameExpr c u))
          (ws.map (renameExpr c u))
          ((List.range x.nF).filterMap fun i =>
            match x.kinds.getD i .ordinary with
            | .recursive t tele => some (i, t, tele)
            | .ordinary => none))
        (renameExpr c u)
        (List.range ((List.range x.nF).filterMap fun i =>
            match x.kinds.getD i .ordinary with
            | .recursive t tele => some (i, t, tele)
            | .ordinary => none).length)
        (fun l _ => ihOf_rename c u hanon g d x fvs ws _ l)
      rw [← hI]
      cases hm : List.mapM
          (ihOf g d x fvs ws
            ((List.range x.nF).filterMap fun i =>
              match x.kinds.getD i .ordinary with
              | .recursive t tele => some (i, t, tele)
              | .ordinary => none))
          (List.range ((List.range x.nF).filterMap fun i =>
              match x.kinds.getD i .ordinary with
              | .recursive t tele => some (i, t, tele)
              | .ordinary => none).length) with
      | none => rfl
      | some ihs =>
        have e := renameExpr_closeTelescope c u (fvs.map g.binder ++ ihs) d
          (Expr.mkAppN (g.motVar k)
            (res.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)]))
        have hmk := motVar_rename c u g k
        simp only [Option.map_some, List.map_append, map_gbinder_rename, renameExpr_mkAppN, hmk,
          renameExpr_getAppArgs, List.map_drop, renameExpr, List.map_cons, List.map_nil] at e ⊢
        rw [e]

/-- Renaming constants is injective where the generator compares them: a minor premise's slot names
the constructor it builds, and the constructors of its class are found by that name. -/
def GoodRename (g : ClassGen) : Prop :=
  ∀ (k : Nat) (cl : List ClassCtor) (x : ClassCtor) (s : Nat) (ihs : List (Nat × Nat)) (C : Name),
    g.ctors[k]? = some cl → x ∈ cl → g.slots[s]? = some (.minor k C ihs) →
      c x.cv.name = c C → x.cv.name = C

omit hanon in
theorem find?_map_congr {α β : Type} (f : α → β) (p : α → Bool) (p' : β → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p' (f x) = p x) → (l.map f).find? p' = (l.find? p).map f
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := find?_map_congr f p p' l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.find?_cons, ha]
    cases p a <;> simp [ih]

/-- One slot of the prefix, as `prefixBinders` builds it. -/
def slotBinder (g : ClassGen) (s : Nat) : Option Expr := do
  let d := g.nP + s
  match g.slots.getD s default with
  | .motive _ =>
    let c := ((List.range s).filter fun s' =>
      match g.slots.getD s' default with | .motive _ => true | _ => false).length
    g.motiveTy c d
  | .minor c C _ =>
    let x ← (g.ctors.getD c []).find? (·.cv.name == C)
    g.minorTy c x d

omit hanon in
theorem prefixBinders_eq (g : ClassGen) :
    g.prefixBinders = (do
      let slotBs ← (List.range g.slots.length).mapM (slotBinder g)
      pure (g.params.map g.binder ++ slotBs)) := rfl

theorem slotBinder_rename (g : ClassGen) (hg : GoodRename c g) (s : Nat) :
    (slotBinder g s).map (renameExpr c u) = slotBinder (renameClassGen c u g) s := by
  unfold slotBinder
  have hsl : (renameClassGen c u g).slots.getD s default = renameClassSlot c u (g.slots.getD s default) :=
    getD_map_default _ (renameClassSlot_default c u hanon) _ _
  have hnP : (renameClassGen c u g).nP = g.nP := rfl
  rw [hsl, hnP]
  generalize hslot : g.slots.getD s default = sl
  cases sl with
  | motive key =>
    simp only [renameClassSlot]
    have hcount : ((List.range s).filter fun s' =>
        match (renameClassGen c u g).slots.getD s' default with | .motive _ => true | _ => false).length =
        ((List.range s).filter fun s' =>
          match g.slots.getD s' default with | .motive _ => true | _ => false).length := by
      congr 1
      apply List.filter_congr
      intro s' _
      have hsl' : (renameClassGen c u g).slots.getD s' default = renameClassSlot c u (g.slots.getD s' default) :=
        getD_map_default _ (renameClassSlot_default c u hanon) _ _
      rw [hsl']
      cases g.slots.getD s' default <;> rfl
    rw [hcount]
    exact motiveTy_rename c u hanon g _ _
  | minor k C ihs =>
    simp only [renameClassSlot]
    have hctors : (renameClassGen c u g).ctors.getD k [] = (g.ctors.getD k []).map (renameClassCtor c u) := by
      simp only [List.getD_eq_getElem?_getD, renameClassGen, List.getElem?_map]
      cases g.ctors[k]? <;> rfl
    rw [hctors]
    have hs : g.slots[s]? = some (.minor k C ihs) := by
      have : g.slots.getD s default = .minor k C ihs := hslot
      rw [List.getD_eq_getElem?_getD] at this
      cases h : g.slots[s]? with
      | none =>
        rw [h] at this
        have hd : (default : ClassSlot) = .motive default := rfl
        simp only [Option.getD_none, hd] at this
        cases this
      | some sl => rw [h] at this; simp at this; rw [this]
    have hf : (g.ctors.getD k []).find? (·.cv.name == C) = (g.ctors.getD k []).find? (·.cv.name == C) := rfl
    rw [find?_map_congr (renameClassCtor c u) (·.cv.name == C) (·.cv.name == c C) (g.ctors.getD k [])]
    · cases hx : (g.ctors.getD k []).find? (·.cv.name == C) with
      | none => rfl
      | some x =>
        dsimp only [bind, Option.bind, pure, Option.map]
        exact minorTy_rename c u hanon g k x _
    · intro x hx
      cases hk : g.ctors[k]? with
      | none =>
        simp [List.getD_eq_getElem?_getD, hk] at hx
      | some cl =>
        have hcl : g.ctors.getD k [] = cl := by simp [List.getD_eq_getElem?_getD, hk]
        rw [hcl] at hx
        have hxe : (renameClassCtor c u x).cv.name = c x.cv.name := rfl
        rw [hxe]
        cases h : (x.cv.name == C) with
        | true =>
          have := beq_iff_eq.mp h
          simp [this]
        | false =>
          have hne : x.cv.name ≠ C := by simpa using h
          have : (c x.cv.name == c C) = false := by
            cases h2 : (c x.cv.name == c C)
            · rfl
            · exact absurd (hg k cl x s ihs C hk hx hs (beq_iff_eq.mp h2)) hne
          exact this

/-- **The generated prefix commutes with the renaming**, where the renaming is injective on the
constructor names the slots look up. -/
theorem prefixBinders_rename (g : ClassGen) (hg : GoodRename c g) :
    g.prefixBinders.map (List.map (renameExpr c u)) = (renameClassGen c u g).prefixBinders := by
  rw [prefixBinders_eq, prefixBinders_eq]
  have hlen : (renameClassGen c u g).slots.length = g.slots.length := List.length_map _
  rw [hlen]
  have hI := mapM_option_map (slotBinder g) (slotBinder (renameClassGen c u g)) (renameExpr c u)
    (List.range g.slots.length) (fun s _ => slotBinder_rename c u hanon g hg s)
  rw [← hI]
  cases (List.range g.slots.length).mapM (slotBinder g) with
  | none => rfl
  | some bs =>
    dsimp only [bind, Option.bind, pure, Option.map]
    have hp := map_gbinder_rename c u g g.params
    rw [List.map_append, hp]
    rfl

/-- The prefix variables a rule's recursive calls pass first. -/
def pvarsOf (g : ClassGen) (rP : Nat) : List Expr :=
  (List.range rP).map fun i => if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)

omit hanon in
theorem pvarsOf_rename (g : ClassGen) (rP : Nat) :
    pvarsOf (renameClassGen c u g) rP = (pvarsOf g rP).map (renameExpr c u) := by
  unfold pvarsOf
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, renameClassGen]
  by_cases h : i < g.nP
  · simp only [h, ite_true]
    exact getD_map_default (renameExpr c u) rfl _ _
  · simp only [h, ite_false]
    rfl

/-- One rule field's recursive call, as `classGenRule` builds it. -/
def ruleIh (g : ClassGen) (recOf : Nat → Option Name) (rlvls : List Level) (x : ClassCtor)
    (fvs ws : List Expr) (rP : Nat) (i : Nat) : Option (Option Expr) :=
  match x.kinds.getD i .ordinary with
  | .ordinary => some none
  | .recursive t tele => do
    let f := fvs.getD i default
    let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
    let r ← recOf t
    pure (some (closeLams (xs.map g.binder) (rP + x.nF)
      (Expr.mkAppN (.const r rlvls) (pvarsOf g rP ++ idx ++ [Expr.mkAppN f xs]))))

omit hanon in
theorem classGenRule_eq (g : ClassGen) (recOf : Nat → Option Name) (rlvls : List Level) (k : Nat)
    (x : ClassCtor) :
    classGenRule g recOf rlvls k x = (do
      let pre := g.pre
      let rP := pre.length
      let (s, _) ← (List.range g.slots.length).zip g.slots |>.find? fun (_, sl) =>
        match sl with | .minor c' C _ => c' == k && C == x.cv.name | _ => false
      let (fvs, _) ← openPisAtFvars x.nF x.tyD rP
      let ws ← targetPiDomsWith fvs x.tyN
      let ihs ← (List.range x.nF).filterMapM (ruleIh g recOf rlvls x fvs ws rP)
      pure (closeLams (pre ++ fvs.map g.binder) 0 (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)))) := rfl

theorem ruleIh_rename (g : ClassGen) (recOf : Nat → Option Name) (rlvls : List Level) (x : ClassCtor)
    (fvs ws : List Expr) (rP i : Nat) :
    (ruleIh g recOf rlvls x fvs ws rP i).map (Option.map (renameExpr c u)) =
      ruleIh (renameClassGen c u g) (mapRecOf c recOf) (rlvls.map (renameLevel u))
        (renameClassCtor c u x) (fvs.map (renameExpr c u)) (ws.map (renameExpr c u)) rP i := by
  unfold ruleIh
  simp only [rcc_kinds, rcc_nF]
  cases hk : x.kinds.getD i .ordinary with
  | ordinary => rfl
  | recursive t tele =>
    simp only
    have hw : (ws.map (renameExpr c u)).getD i default = renameExpr c u (ws.getD i default) :=
      getD_map_default (renameExpr c u) rfl _ _
    have hf : (fvs.map (renameExpr c u)).getD i default = renameExpr c u (fvs.getD i default) :=
      getD_map_default (renameExpr c u) rfl _ _
    rw [hw, hf, ← ihParts_rename c u hanon g t tele (ws.getD i default) (rP + x.nF)]
    cases g.ihParts t tele (ws.getD i default) (rP + x.nF) with
    | none => rfl
    | some q =>
      obtain ⟨xs, idx⟩ := q
      dsimp only [bind, Option.bind, pure, Option.map]
      cases hr : recOf t with
      | none => simp [mapRecOf, hr]
      | some r =>
        simp only [mapRecOf, hr, Option.map_some, Option.bind_some]
        have e := renameExpr_closeLams c u (xs.map g.binder) (rP + x.nF)
          (Expr.mkAppN (.const r rlvls) (pvarsOf g rP ++ idx ++ [Expr.mkAppN (fvs.getD i default) xs]))
        simp only [renameExpr_mkAppN, renameExpr, List.map_append, List.map_cons, List.map_nil] at e
        rw [pvarsOf_rename c u]
        simp only [map_gbinder_rename] at e
        rw [e]

/-- The renaming is injective between a constructor's name and the names its minor-premise slots
build. -/
def GoodRule (g : ClassGen) (x : ClassCtor) : Prop :=
  ∀ (k : Nat) (C : Name) (ihs : List (Nat × Nat)), .minor k C ihs ∈ g.slots →
    c C = c x.cv.name → C = x.cv.name

/-- **The generated rule commutes with the renaming**, where the renaming is injective on the
constructor names compared. -/
theorem classGenRule_rename (g : ClassGen) (recOf : Nat → Option Name) (rlvls : List Level)
    (k : Nat) (x : ClassCtor) (hg : GoodRule c g x) :
    (classGenRule g recOf rlvls k x).map (renameExpr c u) =
      classGenRule (renameClassGen c u g) (mapRecOf c recOf) (rlvls.map (renameLevel u)) k
        (renameClassCtor c u x) := by
  rw [classGenRule_eq, classGenRule_eq]
  simp only [rcc_nF, rcc_tyD, rcc_tyN, rcc_cvname]
  have hlen : (renameClassGen c u g).slots.length = g.slots.length := List.length_map _
  have hpre : (renameClassGen c u g).pre = g.pre.map (renameExpr c u) := rfl
  rw [hlen, hpre, List.length_map]
  -- the slot of the constructor
  have hz : (List.range g.slots.length).zip (renameClassGen c u g).slots =
      ((List.range g.slots.length).zip g.slots).map (Prod.map id (renameClassSlot c u)) := by
    simp only [renameClassGen]
    exact List.zip_map_right ..
  rw [hz]
  rw [find?_map_congr (Prod.map id (renameClassSlot c u))
    (fun q => match q.2 with | .minor c' C _ => c' == k && C == x.cv.name | _ => false)
    (fun q => match q.2 with | .minor c' C _ => c' == k && C == c x.cv.name | _ => false) _ ?_]
  · cases hs : ((List.range g.slots.length).zip g.slots).find?
      (fun q => match q.2 with | .minor c' C _ => c' == k && C == x.cv.name | _ => false) with
    | none => rfl
    | some q =>
      obtain ⟨s, sl⟩ := q
      dsimp only [bind, Option.bind, pure, Option.map, Prod.map, id]
      rw [← renameExpr_openPisAtFvars c u x.nF x.tyD g.pre.length]
      cases openPisAtFvars x.nF x.tyD g.pre.length with
      | none => rfl
      | some q =>
        obtain ⟨fvs, res⟩ := q
        dsimp only [bind, Option.bind, pure, Option.map]
        rw [← renameExpr_targetPiDomsWith c u fvs x.tyN]
        cases targetPiDomsWith fvs x.tyN with
        | none => rfl
        | some ws =>
          dsimp only [bind, Option.bind, pure, Option.map]
          have hI := filterMapM_option_map
            (ruleIh g recOf rlvls x fvs ws g.pre.length)
            (ruleIh (renameClassGen c u g) (mapRecOf c recOf)
              (rlvls.map (renameLevel u))
              (renameClassCtor c u x) (fvs.map (renameExpr c u)) (ws.map (renameExpr c u)) g.pre.length)
            (renameExpr c u) (List.range x.nF)
            (fun i _ => ruleIh_rename c u hanon g recOf rlvls x fvs ws g.pre.length i)
          rw [← hI]
          cases hm : (List.range x.nF).filterMapM (ruleIh g recOf rlvls x fvs ws g.pre.length) with
          | none => rfl
          | some ihs =>
            dsimp only [bind, Option.bind, pure, Option.map]
            have e := renameExpr_closeLams c u (g.pre ++ fvs.map g.binder) 0
              (Expr.mkAppN (g.slotVar s) (fvs ++ ihs))
            simp only [renameExpr_mkAppN, List.map_append, map_gbinder_rename] at e
            rw [e]
            rfl
  · intro q hq
    obtain ⟨s', sl⟩ := q
    have hsl : sl ∈ g.slots := (List.of_mem_zip hq).2
    cases sl with
    | motive key => rfl
    | minor k' C ihs =>
      simp only [Prod.map, renameClassSlot, id]
      cases hk : (k' == k)
      · rfl
      · cases hC : (C == x.cv.name)
        · have hne : C ≠ x.cv.name := by simpa using hC
          have : (c C == c x.cv.name) = false := by
            cases h2 : (c C == c x.cv.name)
            · rfl
            · exact absurd (hg k' C ihs hsl (beq_iff_eq.mp h2)) hne
          simp [this]
        · have := beq_iff_eq.mp hC
          simp [this]

end Generator

end VLean.FamilySoundness.NestedGeneratorRename
