/-
Renaming of con-leche's public reading.

Names of constants and names of universe parameters are mapped separately, structurally, on
`Level`, `Expr`, `ConstantVal`, `RecRule` and `ConstantInfo`.  The public `Expr.eval` commutes with
the map given a model reading the renamed constants as the originals and a level assignment reading
a renamed parameter as the original one; `iotaEqOf` commutes with it syntactically, whatever the
constant-name map is (non-injective included) as long as it fixes `Eq`.
-/
import ConLeche.IsModel

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission.PublicRename
open ConLeche

/-! ## The structural maps -/

/-- Rename the universe parameters of a level. -/
def renameLevel (u : Name → Name) : Level → Level
  | .zero => .zero
  | .succ l => .succ (renameLevel u l)
  | .max a b => .max (renameLevel u a) (renameLevel u b)
  | .imax a b => .imax (renameLevel u a) (renameLevel u b)
  | .param n => .param (u n)

/-- Rename the constants (`c`) and the universe parameters (`u`) of an expression. -/
def renameExpr (c u : Name → Name) : Expr → Expr
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (renameExpr c u ty)
  | .sort l => .sort (renameLevel u l)
  | .const n us => .const (c n) (us.map (renameLevel u))
  | .app f a => .app (renameExpr c u f) (renameExpr c u a)
  | .lam ty b => .lam (renameExpr c u ty) (renameExpr c u b)
  | .forallE ty b => .forallE (renameExpr c u ty) (renameExpr c u b)
  | .letE ty v b => .letE (renameExpr c u ty) (renameExpr c u v) (renameExpr c u b)
  | .lit l => .lit l
  | .proj s i e => .proj (c s) i (renameExpr c u e)

def renameRecRuleFire (c u : Name → Name) : RecRuleFire → RecRuleFire
  | .plain => .plain
  | .nested lvls pins => .nested (lvls.map (renameLevel u)) (pins.map (renameExpr c u))
  | .levels lvls => .levels (lvls.map (renameLevel u))

def renameRecRule (c u : Name → Name) (r : RecRule) : RecRule :=
  ⟨c r.ctor, r.nfields, renameRecRuleFire c u r.fire, renameExpr c u r.rhs⟩

def renameConstantVal (c u : Name → Name) (v : ConstantVal) : ConstantVal :=
  ⟨c v.name, v.levelParams.map u, renameExpr c u v.type⟩

/-- The capabilities of an inductive type former are not read by `ModelOf`; they are kept. -/
def renameConstantInfo (c u : Name → Name) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo (renameConstantVal c u v)
  | .defnInfo v e h => .defnInfo (renameConstantVal c u v) (renameExpr c u e) h
  | .thmInfo v => .thmInfo (renameConstantVal c u v)
  | .indInfo v caps => .indInfo (renameConstantVal c u v) caps
  | .ctorInfo v np nf ind => .ctorInfo (renameConstantVal c u v) np nf (c ind)
  | .recInfo v mI rP k rules =>
    .recInfo (renameConstantVal c u v) mI rP k (rules.map (renameRecRule c u))

/-! ## Structural lemmas -/

theorem renameExpr_liftLooseBVars (c u : Name → Name) (e : Expr) (a k : Nat) :
    renameExpr c u (e.liftLooseBVars a k) = (renameExpr c u e).liftLooseBVars a k := by
  induction e generalizing k with
  | bvar i => by_cases h : i ≥ k <;> simp [Expr.liftLooseBVars, renameExpr, h]
  | _ => simp_all [Expr.liftLooseBVars, renameExpr]

theorem renameExpr_instantiate1 (c u : Name → Name) (e v : Expr) (d : Nat) :
    renameExpr c u (e.instantiate1 v d) = (renameExpr c u e).instantiate1 (renameExpr c u v) d := by
  induction e generalizing d with
  | bvar i =>
    by_cases h : i = d
    · simp [Expr.instantiate1, renameExpr, h]
    · by_cases h' : i > d <;> simp [Expr.instantiate1, renameExpr, h, h']
  | _ => simp_all [Expr.instantiate1, renameExpr]

theorem renameExpr_instantiateLift (c u : Name → Name) (e : Expr) (vs : List Expr) (d : Nat) :
    renameExpr c u (e.instantiateLift vs d)
      = (renameExpr c u e).instantiateLift (vs.map (renameExpr c u)) d := by
  induction e generalizing d with
  | bvar j =>
    unfold Expr.instantiateLift
    by_cases h1 : j < d
    · simp [renameExpr, h1]
    · by_cases h2 : j - d < vs.length
      · simp [renameExpr, h1, h2, renameExpr_liftLooseBVars]
      · simp [renameExpr, h1, h2]
  | _ => simp_all [Expr.instantiateLift, renameExpr]

theorem renameExpr_dropVars (c u : Name → Name) (n : Nat) (e : Expr) :
    renameExpr c u (Expr.dropVars n e) = Expr.dropVars n (renameExpr c u e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [Expr.dropVars]
    rw [ih, renameExpr_instantiate1]; rfl

theorem renameExpr_getAppFn (c u : Name → Name) (e : Expr) :
    (renameExpr c u e).getAppFn = renameExpr c u e.getAppFn := by
  induction e with
  | app f a ihf _ => simpa [renameExpr, Expr.getAppFn] using ihf
  | _ => simp [renameExpr, Expr.getAppFn]

theorem renameExpr_getAppArgs (c u : Name → Name) (e : Expr) :
    (renameExpr c u e).getAppArgs = e.getAppArgs.map (renameExpr c u) := by
  induction e with
  | app f a ihf _ => simp [renameExpr, Expr.getAppArgs, ihf]
  | _ => simp [renameExpr, Expr.getAppArgs]

theorem renameExpr_mkAppN (c u : Name → Name) (f : Expr) (as : List Expr) :
    renameExpr c u (Expr.mkAppN f as) = Expr.mkAppN (renameExpr c u f) (as.map (renameExpr c u)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp [Expr.mkAppN, ih, renameExpr]

theorem renameExpr_eq_bvar (c u : Name → Name) (e : Expr) (k : Nat) :
    renameExpr c u e = .bvar k ↔ e = .bvar k := by
  cases e <;> simp [renameExpr]

theorem renameExpr_stripPis (c u : Name → Name) (n : Nat) (e : Expr) :
    (renameExpr c u e).stripPis n
      = (e.stripPis n).map fun p => (p.1.map (renameExpr c u), renameExpr c u p.2) := by
  induction n generalizing e with
  | zero => simp [Expr.stripPis]
  | succ n ih =>
    cases e <;> simp [Expr.stripPis, renameExpr, ih, Option.map_map, Function.comp_def]

theorem renameExpr_piResult (c u : Name → Name) (e : Expr) :
    (renameExpr c u e).piResult = renameExpr c u e.piResult := by
  induction e with
  | forallE t b _ ihb => simpa [renameExpr, Expr.piResult] using ihb
  | _ => simp [renameExpr, Expr.piResult]

theorem renameExpr_piTele (c u : Name → Name) (e : Expr) :
    (renameExpr c u e).piTele = ((e.piTele).1, renameExpr c u (e.piTele).2) := by
  induction e with
  | forallE t b _ ihb => simp [renameExpr, Expr.piTele, ihb]
  | _ => simp [renameExpr, Expr.piTele]


/-! ## `Expr.eval` commutes with the renaming -/

section Eval
open ConLeche.SetTheory ConLeche.SetModel

universe w
variable {V : Type w} [SetTheory V]

/-- The renaming fixes the names that literals read. -/
structure LitFixed (c : Name → Name) : Prop where
  zero : c natZeroName = natZeroName
  succ : c natSuccName = natSuccName
  ofList : c stringOfListName = stringOfListName
  nil : c listNilName = listNilName
  cons : c listConsName = listConsName
  char : c charName = charName
  charOfNat : c charOfNatName = charOfNatName

/-- The model `M'` reads a renamed constant as `M` reads the original. -/
def ReadsAs (c : Name → Name) (M M' : Name → List Nat → V) : Prop :=
  ∀ n us, M' (c n) us = M n us

theorem natLitVal_rename {c : Name → Name} (hl : LitFixed c) {M M' : Name → List Nat → V}
    (hM : ReadsAs c M M') (n : Nat) : natLitVal M' n = natLitVal M n := by
  induction n with
  | zero => simp only [natLitVal]; rw [← hl.zero, hM]; rw [hl.zero]
  | succ n ih => simp only [natLitVal]; rw [ih, ← hl.succ, hM, hl.succ]

theorem strLitVal_rename {c : Name → Name} (hl : LitFixed c) {M M' : Name → List Nat → V}
    (hM : ReadsAs c M M') (s : String) : strLitVal M' s = strLitVal M s := by
  have h1 : M' stringOfListName = M stringOfListName := by
    funext us; rw [← hl.ofList, hM, hl.ofList]
  have h2 : M' listNilName = M listNilName := by
    funext us; rw [← hl.nil, hM, hl.nil]
  have h3 : M' listConsName = M listConsName := by
    funext us; rw [← hl.cons, hM, hl.cons]
  have h4 : M' charName = M charName := by
    funext us; rw [← hl.char, hM, hl.char]
  have h5 : M' charOfNatName = M charOfNatName := by
    funext us; rw [← hl.charOfNat, hM, hl.charOfNat]
  simp only [strLitVal, h1, h2, h3, h4, h5, natLitVal_rename hl hM]

theorem Level.eval_rename (u : Name → Name) (φ φ' : Name → Nat) (ps : List Name)
    (h : ∀ p ∈ ps, φ' (u p) = φ p) :
    ∀ l : Level, l.allParamsDefined ps = true → Level.eval φ' (renameLevel u l) = Level.eval φ l
  | .zero, _ => rfl
  | .succ l, hd => by simp only [renameLevel, Level.eval]; rw [Level.eval_rename u φ φ' ps h l hd]
  | .max a b, hd => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at hd
    simp only [renameLevel, Level.eval]
    rw [Level.eval_rename u φ φ' ps h a hd.1, Level.eval_rename u φ φ' ps h b hd.2]
  | .imax a b, hd => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at hd
    simp only [renameLevel, Level.eval]
    rw [Level.eval_rename u φ φ' ps h a hd.1, Level.eval_rename u φ φ' ps h b hd.2]
  | .param n, hd => by
    simp only [Level.allParamsDefined, List.contains_iff_mem] at hd
    exact h n hd

theorem Expr.eval_rename {c : Name → Name} (u : Name → Name) (hl : LitFixed c)
    {M M' : Name → List Nat → V} (hM : ReadsAs c M M') (φ φ' : Name → Nat) (ps : List Name)
    (h : ∀ p ∈ ps, φ' (u p) = φ p) (σ : Nat → V) :
    ∀ (e : Expr) (ρ : Nat → V), e.allLevelParamsDefined ps = true →
      Expr.eval M' φ' σ ρ (renameExpr c u e) = Expr.eval M φ σ ρ e := by
  intro e
  induction e with
  | bvar i => intros; rfl
  | fvar i ty => intros; rfl
  | sort l =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined] at hd
    simp only [renameExpr, Expr.eval, Level.eval_rename u φ φ' ps h l hd]
  | const n us =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at hd
    simp only [renameExpr, Expr.eval, List.map_map]
    rw [hM]
    congr 1
    apply List.map_congr_left
    intro l hlm
    exact Level.eval_rename u φ φ' ps h l (hd l hlm)
  | app f a ihf iha =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hd
    simp only [renameExpr, Expr.eval, ihf ρ hd.1, iha ρ hd.2]
  | lam ty b iht ihb =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hd
    simp only [renameExpr, Expr.eval, iht ρ hd.1]
    congr 1; funext x; exact ihb _ hd.2
  | forallE ty b iht ihb =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hd
    simp only [renameExpr, Expr.eval, iht ρ hd.1]
    congr 1; funext x; exact ihb _ hd.2
  | letE ty v b iht ihv ihb =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hd
    simp only [renameExpr, Expr.eval, ihv ρ hd.1.2]
    exact ihb _ hd.2
  | lit l =>
    intro ρ _
    cases l with
    | natVal n => exact natLitVal_rename hl hM n
    | strVal s => exact strLitVal_rename hl hM s
  | proj s i e ih =>
    intro ρ hd
    simp only [Expr.allLevelParamsDefined] at hd
    simp only [renameExpr, Expr.eval, ih ρ hd]

end Eval


/-! ## `iotaEqOf` commutes with the renaming -/

theorem renameExpr_default (c u : Name → Name) : renameExpr c u (default : Expr) = default := by
  rfl

theorem getD_map_rename (c u : Name → Name) (l : List Expr) (q : Nat) :
    (l.map (renameExpr c u)).getD q default = renameExpr c u (l.getD q default) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[q]? <;> rfl

theorem motiveLevel_rename (c u : Name → Name) (pre : List Expr) (nIdx : Nat) (body : Expr) :
    motiveLevel? (pre.map (renameExpr c u)) nIdx (renameExpr c u body)
      = (motiveLevel? pre nIdx body).map (renameLevel u) := by
  unfold motiveLevel?
  rw [renameExpr_getAppFn]
  cases hf : body.getAppFn with
  | bvar k =>
    simp only [renameExpr]
    by_cases hk : nIdx + 1 ≤ k ∧ k < nIdx + 1 + pre.length
    · simp only [List.length_map, hk, and_self, ite_true]
      rw [getD_map_rename, renameExpr_piResult]
      cases (pre.getD (pre.length - 1 - (k - (nIdx + 1))) default).piResult <;> simp [renameExpr]
    · simp [hk]
  | _ => simp [renameExpr]

theorem iotaFrame_rename (c u : Name → Name) (cv : ConstantVal) (mI rP : Nat) :
    iotaFrame (renameConstantVal c u cv) mI rP
      = (iotaFrame cv mI rP).map fun x =>
          (x.1.map (renameExpr c u), x.2.1.map (renameExpr c u), renameExpr c u x.2.2.1,
            renameLevel u x.2.2.2) := by
  unfold iotaFrame
  simp only [renameConstantVal, renameExpr_stripPis]
  cases h1 : cv.type.stripPis rP with
  | none => rfl
  | some p =>
    obtain ⟨pre, rest⟩ := p
    simp only [Option.map_some, bind, Option.bind]
    rw [renameExpr_stripPis]
    cases h2 : rest.stripPis (mI - rP + 1) with
    | none => rfl
    | some q =>
      obtain ⟨doms, body⟩ := q
      simp only [Option.map_some, bind, Option.bind, pure]
      rw [motiveLevel_rename]
      cases motiveLevel? pre (mI - rP) body <;> rfl

theorem minorsOf_rename (c u : Name → Name) (pre : List Expr) (mot : Nat) :
    minorsOf (pre.map (renameExpr c u)) mot = minorsOf pre mot := by
  unfold minorsOf
  simp only [List.length_map]
  apply List.filter_congr
  intro q _
  rw [getD_map_rename, renameExpr_piTele, renameExpr_getAppFn]
  cases hf : ((pre.getD q default).piTele.2).getAppFn <;> simp [renameExpr]


theorem mapIdx_rename (c u : Name → Name) (a : Nat) (l : List Expr) :
    (l.map (renameExpr c u)).mapIdx (fun j d => Expr.liftLooseBVars a j d)
      = (l.mapIdx fun j d => Expr.liftLooseBVars a j d).map (renameExpr c u) := by
  apply List.ext_getElem <;> simp [renameExpr_liftLooseBVars]

def renameParts (c u : Name → Name) (p : IotaParts) : IotaParts :=
  ⟨p.fieldDoms.map (renameExpr c u), p.idx.map (renameExpr c u), p.us.map (renameLevel u),
    p.params.map (renameExpr c u)⟩

theorem iotaPartsOf_rename (c u : Name → Name) (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) :
    iotaPartsOf (renameConstantVal c u cv) mI rP i (renameRecRule c u rl)
      = (iotaPartsOf cv mI rP i rl).map (renameParts c u) := by
  unfold iotaPartsOf
  simp only [iotaFrame_rename]
  cases hfr : iotaFrame cv mI rP with
  | none => rfl
  | some fr =>
    obtain ⟨pre, doms, body, v⟩ := fr
    simp only [Option.map_some, bind, Option.bind, renameRecRule]
    rw [renameExpr_getAppFn]
    cases hf : body.getAppFn with
    | bvar k =>
      simp only [renameExpr, minorsOf_rename]
      cases hq : (minorsOf pre (rP + (mI - rP) - k))[i]? with
      | none => rfl
      | some q =>
        simp only [bind, Option.bind]
        rw [getD_map_rename, renameExpr_stripPis]
        cases hs : (pre.getD q default).stripPis rl.nfields with
        | none => rfl
        | some p =>
          obtain ⟨fd, inner⟩ := p
          simp only [Option.map_some, bind, Option.bind]
          rw [getD_map_rename, renameExpr_getAppFn]
          cases hg : (doms.getD (mI - rP) default).getAppFn with
          | const nm us =>
            simp only [renameExpr, renameParts, Option.map_some]
            rw [renameExpr_piTele, renameExpr_getAppArgs, renameExpr_getAppArgs]
            simp only [pure, Option.map_some, renameParts, IotaParts.mk.injEq, true_and,
              List.length_map, List.map_take, List.map_map, Function.comp_def,
              renameExpr_liftLooseBVars, renameExpr_dropVars, mapIdx_rename]
          | _ => simp [renameExpr]
    | _ => simp [renameExpr]


theorem renameExpr_foldr_forallE (c u : Name → Name) (l : List Expr) (b : Expr) :
    renameExpr c u (l.foldr Expr.forallE b) = (l.map (renameExpr c u)).foldr Expr.forallE (renameExpr c u b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [renameExpr, ih]

theorem iotaEqMk_rename (c u : Name → Name) (hEq : c eqName = eqName) (cv : ConstantVal)
    (rP nIdx : Nat) (pre : List Expr) (body : Expr) (v : Level) (rl : RecRule) (pt : IotaParts) :
    iotaEqMk (renameConstantVal c u cv) rP nIdx (pre.map (renameExpr c u)) (renameExpr c u body)
        (renameLevel u v) (renameRecRule c u rl) (renameParts c u pt)
      = renameExpr c u (iotaEqMk cv rP nIdx pre body v rl pt) := by
  simp only [iotaEqMk, renameRecRule, renameParts, renameConstantVal]
  rw [renameExpr_foldr_forallE]
  simp [renameExpr, renameLevel, renameExpr_mkAppN, renameExpr_instantiateLift, renameExpr_liftLooseBVars,
    hEq, List.map_append, List.map_map, Function.comp_def]

theorem iotaEqOf_rename (c u : Name → Name) (hEq : c eqName = eqName) (cv : ConstantVal)
    (mI rP i : Nat) (rl : RecRule) :
    iotaEqOf (renameConstantVal c u cv) mI rP i (renameRecRule c u rl)
      = (iotaEqOf cv mI rP i rl).map (renameExpr c u) := by
  unfold iotaEqOf
  simp only [iotaFrame_rename, iotaPartsOf_rename]
  cases hfr : iotaFrame cv mI rP with
  | none => rfl
  | some fr =>
    obtain ⟨pre, doms, body, v⟩ := fr
    simp only [Option.map_some, bind, Option.bind, pure]
    cases hp : iotaPartsOf cv mI rP i rl with
    | none => rfl
    | some pt =>
      simp only [Option.map_some, bind, Option.bind, pure]
      rw [iotaEqMk_rename c u hEq]

end VLean.TermAdmission.PublicRename
