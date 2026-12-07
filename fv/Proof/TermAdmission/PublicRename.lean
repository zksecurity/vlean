/-
Renaming of con-leche's public reading.

Names of constants and names of universe parameters are mapped separately, structurally, on
`Level`, `Expr`, `ConstantVal`, `RecRule` and `ConstantInfo`.  The public `Expr.eval` commutes with
the map given a model reading the renamed constants as the originals and a level assignment reading
a renamed parameter as the original one; `iotaEqOf` commutes with it syntactically, whatever the
constant-name map is (non-injective included) as long as it fixes `Eq`.  `ModelOf` and `IsModel`
transport across the renaming when the constant's terms mention only its own universe parameters
and the parameter map is injective on them.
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


/-! ## The equation of a rule only mentions the level parameters its recursor and rule mention -/

section Defined
variable (ps : List Name)

theorem defd_lift (e : Expr) (a k : Nat) :
    (e.liftLooseBVars a k).allLevelParamsDefined ps = e.allLevelParamsDefined ps := by
  induction e generalizing k with
  | bvar i => by_cases h : i ≥ k <;> simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined, h]
  | _ => simp_all [Expr.liftLooseBVars, Expr.allLevelParamsDefined]

theorem defd_instantiate1 (e v : Expr) (d : Nat) (he : e.allLevelParamsDefined ps = true)
    (hv : v.allLevelParamsDefined ps = true) : (e.instantiate1 v d).allLevelParamsDefined ps = true := by
  induction e generalizing d with
  | bvar i =>
    by_cases h : i = d
    · simp [Expr.instantiate1, h, hv]
    · by_cases h' : i > d <;> simp [Expr.instantiate1, h, h', Expr.allLevelParamsDefined]
  | _ => simp_all [Expr.instantiate1, Expr.allLevelParamsDefined]

theorem defd_dropVars (n : Nat) (e : Expr) (he : e.allLevelParamsDefined ps = true) :
    (Expr.dropVars n e).allLevelParamsDefined ps = true := by
  induction n generalizing e with
  | zero => exact he
  | succ n ih =>
    exact ih _ (defd_instantiate1 ps e _ 0 he (by simp [Expr.allLevelParamsDefined, Level.allParamsDefined]))

theorem defd_instantiateLift (e : Expr) (vs : List Expr) (d : Nat)
    (he : e.allLevelParamsDefined ps = true)
    (hvs : ∀ v ∈ vs, v.allLevelParamsDefined ps = true) :
    (e.instantiateLift vs d).allLevelParamsDefined ps = true := by
  induction e generalizing d with
  | bvar j =>
    unfold Expr.instantiateLift
    by_cases h1 : j < d
    · simp [h1, Expr.allLevelParamsDefined]
    · by_cases h2 : j - d < vs.length
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, defd_lift]
        exact hvs _ (List.getElem_mem _)
      · simp [h1, h2, Expr.allLevelParamsDefined]
  | _ => simp_all [Expr.instantiateLift, Expr.allLevelParamsDefined]

theorem defd_mkAppN (f : Expr) (as : List Expr) :
    (Expr.mkAppN f as).allLevelParamsDefined ps = true ↔
      f.allLevelParamsDefined ps = true ∧ ∀ a ∈ as, a.allLevelParamsDefined ps = true := by
  induction as generalizing f with
  | nil => simp [Expr.mkAppN]
  | cons a as ih =>
    simp only [Expr.mkAppN, ih, Expr.allLevelParamsDefined, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp, and_assoc]

theorem defd_getAppFn (e : Expr) (he : e.allLevelParamsDefined ps = true) :
    e.getAppFn.allLevelParamsDefined ps = true := by
  induction e with
  | app f a ihf _ =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simpa [Expr.getAppFn] using ihf he.1
  | _ => simpa [Expr.getAppFn] using he

theorem defd_getAppArgs (e : Expr) (he : e.allLevelParamsDefined ps = true) :
    ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined ps = true := by
  induction e with
  | app f a ihf _ =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf he.1 x hx
    · exact he.2
  | _ => simp [Expr.getAppArgs]

theorem defd_stripPis (n : Nat) (e : Expr) (he : e.allLevelParamsDefined ps = true)
    (bs : List Expr) (b : Expr) (h : e.stripPis n = some (bs, b)) :
    (∀ x ∈ bs, x.allLevelParamsDefined ps = true) ∧ b.allLevelParamsDefined ps = true := by
  induction n generalizing e bs b with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, he⟩
  | succ n ih =>
    cases e with
    | forallE t body =>
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
      simp only [Expr.stripPis] at h
      cases h' : body.stripPis n with
      | none => simp [h'] at h
      | some p =>
        obtain ⟨bs', b'⟩ := p
        simp only [h', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih body he.2 bs' b' h'
        refine ⟨fun x hx => ?_, h2⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact he.1
        · exact h1 x hx
    | _ => simp [Expr.stripPis] at h

theorem defd_piResult (e : Expr) (he : e.allLevelParamsDefined ps = true) :
    e.piResult.allLevelParamsDefined ps = true := by
  induction e with
  | forallE t b _ ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simpa [Expr.piResult] using ihb he.2
  | _ => simpa [Expr.piResult] using he

theorem defd_piTele (e : Expr) (he : e.allLevelParamsDefined ps = true) :
    e.piTele.2.allLevelParamsDefined ps = true := by
  induction e with
  | forallE t b _ ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simpa [Expr.piTele] using ihb he.2
  | _ => simpa [Expr.piTele] using he

theorem defd_getD (l : List Expr) (hl : ∀ x ∈ l, x.allLevelParamsDefined ps = true) (q : Nat) :
    (l.getD q default).allLevelParamsDefined ps = true := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : l[q]? with
  | none => rfl
  | some x => exact hl x (List.mem_of_getElem? h)

theorem defd_motiveLevel (pre : List Expr) (hp : ∀ x ∈ pre, x.allLevelParamsDefined ps = true)
    (nIdx : Nat) (body : Expr) (v : Level) (h : motiveLevel? pre nIdx body = some v) :
    v.allParamsDefined ps = true := by
  unfold motiveLevel? at h
  cases hf : body.getAppFn with
  | bvar k =>
    rw [hf] at h
    dsimp only at h
    by_cases hk : nIdx + 1 ≤ k ∧ k < nIdx + 1 + pre.length
    · simp only [hk, and_self, ↓reduceIte] at h
      have := defd_piResult ps _ (defd_getD ps pre hp (pre.length - 1 - (k - (nIdx + 1))))
      generalize (pre.getD (pre.length - 1 - (k - (nIdx + 1))) default).piResult = r at h this
      cases r <;> simp at h
      subst h
      simpa [Expr.allLevelParamsDefined] using this
    · simp only [hk, ↓reduceIte] at h; cases h
  | _ => rw [hf] at h; cases h


theorem defd_iotaFrame (cv : ConstantVal) (mI rP : Nat)
    (hty : cv.type.allLevelParamsDefined ps = true) (pre doms : List Expr) (body : Expr) (v : Level)
    (h : iotaFrame cv mI rP = some (pre, doms, body, v)) :
    (∀ x ∈ pre, x.allLevelParamsDefined ps = true) ∧ (∀ x ∈ doms, x.allLevelParamsDefined ps = true) ∧
      body.allLevelParamsDefined ps = true ∧ v.allParamsDefined ps = true := by
  unfold iotaFrame at h
  cases h1 : cv.type.stripPis rP with
  | none => simp [h1, bind, Option.bind] at h
  | some p =>
    obtain ⟨pre', rest⟩ := p
    obtain ⟨hp, hr⟩ := defd_stripPis ps rP _ hty _ _ h1
    simp only [h1, bind, Option.bind] at h
    cases h2 : rest.stripPis (mI - rP + 1) with
    | none => simp [h2] at h
    | some q =>
      obtain ⟨doms', body'⟩ := q
      obtain ⟨hd, hb⟩ := defd_stripPis ps _ _ hr _ _ h2
      simp only [h2, Option.bind] at h
      cases h3 : motiveLevel? pre' (mI - rP) body' with
      | none => simp [h3] at h
      | some v' =>
        simp only [h3, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hp, hd, hb, defd_motiveLevel ps _ hp _ _ _ h3⟩

theorem defd_iotaPartsOf (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule)
    (hty : cv.type.allLevelParamsDefined ps = true) (pt : IotaParts)
    (h : iotaPartsOf cv mI rP i rl = some pt) :
    (∀ x ∈ pt.fieldDoms, x.allLevelParamsDefined ps = true) ∧
    (∀ x ∈ pt.idx, x.allLevelParamsDefined ps = true) ∧
    (∀ l ∈ pt.us, l.allParamsDefined ps = true) ∧
    (∀ x ∈ pt.params, x.allLevelParamsDefined ps = true) := by
  unfold iotaPartsOf at h
  cases hfr : iotaFrame cv mI rP with
  | none => simp [hfr, bind, Option.bind] at h
  | some fr =>
    obtain ⟨pre, doms, body, v⟩ := fr
    obtain ⟨hpre, hdoms, hbody, -⟩ := defd_iotaFrame ps cv mI rP hty _ _ _ _ hfr
    simp only [hfr, bind, Option.bind] at h
    cases hf : body.getAppFn with
    | bvar k =>
      rw [hf] at h
      dsimp only at h
      cases hq : (minorsOf pre (rP + (mI - rP) - k))[i]? with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h
        dsimp only [bind, Option.bind] at h
        cases hs : (pre.getD q default).stripPis rl.nfields with
        | none => rw [hs] at h; cases h
        | some p =>
          obtain ⟨fd, inner⟩ := p
          obtain ⟨hfd, hin⟩ := defd_stripPis ps _ _ (defd_getD ps pre hpre q) _ _ hs
          rw [hs] at h
          dsimp only [Option.map_some, bind, Option.bind] at h
          have hdom := defd_getD ps doms hdoms (mI - rP)
          cases hg : (doms.getD (mI - rP) default).getAppFn with
          | const nm us =>
            rw [hg] at h
            dsimp only at h
            simp only [pure, Option.some.injEq] at h
            subst h
            have hc := defd_getAppFn ps _ hdom
            rw [hg] at hc
            simp only [Expr.allLevelParamsDefined, List.all_eq_true] at hc
            have hargs := defd_getAppArgs ps _ hdom
            refine ⟨?_, ?_, hc, ?_⟩
            · intro x hx
              simp only [List.mem_mapIdx] at hx
              obtain ⟨j, hj, rfl⟩ := hx
              rw [defd_lift]
              exact hfd _ (List.getElem_mem _)
            · intro x hx
              simp only [List.mem_map] at hx
              obtain ⟨a, ha, rfl⟩ := hx
              rw [defd_lift]
              apply defd_dropVars
              exact defd_getAppArgs ps _ (defd_piTele ps _ hin) a (List.mem_of_mem_take ha)
            · intro x hx
              simp only [List.mem_map] at hx
              obtain ⟨a, ha, rfl⟩ := hx
              apply defd_dropVars
              exact hargs a (List.mem_of_mem_take ha)
          | _ => rw [hg] at h; cases h
    | _ => rw [hf] at h; cases h


theorem defd_foldr_forallE (l : List Expr) (b : Expr) :
    (l.foldr Expr.forallE b).allLevelParamsDefined ps = true ↔
      (∀ x ∈ l, x.allLevelParamsDefined ps = true) ∧ b.allLevelParamsDefined ps = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Expr.allLevelParamsDefined, ih, and_assoc]

theorem defd_iotaEqOf (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule)
    (hty : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hrhs : rl.rhs.allLevelParamsDefined cv.levelParams = true) (e : Expr)
    (h : iotaEqOf cv mI rP i rl = some e) : e.allLevelParamsDefined cv.levelParams = true := by
  unfold iotaEqOf at h
  cases hfr : iotaFrame cv mI rP with
  | none => rw [hfr] at h; cases h
  | some fr =>
    obtain ⟨pre, doms, body, v⟩ := fr
    obtain ⟨hpre, -, hbody, hv⟩ := defd_iotaFrame cv.levelParams cv mI rP hty _ _ _ _ hfr
    rw [hfr] at h
    dsimp only [bind, Option.bind] at h
    cases hp : iotaPartsOf cv mI rP i rl with
    | none => rw [hp] at h; cases h
    | some pt =>
      obtain ⟨hfd, hidx, hus, hpar⟩ := defd_iotaPartsOf cv.levelParams cv mI rP i rl hty pt hp
      rw [hp] at h
      dsimp only [bind, Option.bind, pure] at h
      simp only [Option.some.injEq] at h
      subst h
      have hty' : ∀ q ∈ cv.levelParams, Level.allParamsDefined cv.levelParams (.param q) = true := by
        intro q hq; simpa [Level.allParamsDefined] using hq
      unfold iotaEqMk
      rw [defd_foldr_forallE]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hpre x hx
        · exact hfd x hx
      · have hmaj : (Expr.mkAppN (.const rl.ctor pt.us)
            (List.map (fun x => Expr.liftLooseBVars rl.nfields 0 x) pt.params ++
              List.map (fun j => Expr.bvar (rl.nfields - 1 - j)) (List.range rl.nfields))).allLevelParamsDefined
              cv.levelParams = true := by
          rw [defd_mkAppN]
          refine ⟨by simpa [Expr.allLevelParamsDefined] using hus, ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
            rw [defd_lift]; exact hpar x hx
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
            rfl
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simp [Expr.allLevelParamsDefined, Level.allParamsDefined, hv]
        · apply defd_instantiateLift
          · rw [defd_lift]; exact hbody
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hmaj
            · exact hidx x (List.mem_reverse.1 hx)
        · rw [defd_mkAppN]
          refine ⟨by simpa [Expr.allLevelParamsDefined] using hty', ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · rcases List.mem_append.1 ha with ha | ha
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
              rfl
            · exact hidx a ha
          · rw [List.mem_singleton] at ha; subst ha; exact hmaj
        · rw [defd_mkAppN]
          refine ⟨hrhs, ?_⟩
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
            rfl
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
            rfl

end Defined


/-! ## `ModelOf` transports across the renaming -/

section Transfer
open ConLeche.SetTheory ConLeche.SetModel

universe w
variable {V : Type w} [SetTheory V]

/-- Renaming universe parameters, injectively on `ps`, commutes with the positional assignment. -/
theorem assign_map (u : Name → Name) :
    ∀ (ps : List Name) (vals : List Nat), (∀ p ∈ ps, ∀ q ∈ ps, u p = u q → p = q) →
      ∀ p ∈ ps, Level.assign (ps.map u) vals (u p) = Level.assign ps vals p
  | [], _, _, p, hp => by simp at hp
  | q :: ps, [], _, p, _ => by simp [Level.assign]
  | q :: ps, v :: vs, hinj, p, hp => by
    by_cases hqp : q = p
    · subst hqp; simp [Level.assign]
    · have hne : u q ≠ u p := fun h =>
        hqp (hinj q (List.mem_cons_self ..) p hp h)
      have hp' : p ∈ ps := by
        rcases List.mem_cons.1 hp with h | h
        · exact absurd h.symm hqp
        · exact h
      simp only [List.map_cons, Level.assign, hne, hqp, ↓reduceIte]
      exact assign_map u ps vs (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) p hp'

theorem ruleHolds_rename {c : Name → Name} (u : Name → Name) (hEq : c eqName = eqName) (hl : LitFixed c)
    {M M' : Name → List Nat → V} (hM : ReadsAs c M M') (φ φ' : Name → Nat) (cv : ConstantVal)
    (mI rP i : Nat) (rl : RecRule)
    (hty : cv.type.allLevelParamsDefined cv.levelParams = true)
    (hrhs : rl.rhs.allLevelParamsDefined cv.levelParams = true)
    (h : ∀ p ∈ cv.levelParams, φ' (u p) = φ p) :
    RuleHolds V M' φ' (renameConstantVal c u cv) mI rP i (renameRecRule c u rl)
      ↔ RuleHolds V M φ cv mI rP i rl := by
  unfold RuleHolds
  rw [iotaEqOf_rename c u hEq]
  cases he : iotaEqOf cv mI rP i rl with
  | none => simp
  | some e =>
    have hd := defd_iotaEqOf cv mI rP i rl hty hrhs e he
    simp only [Option.map_some, Option.some.injEq, forall_eq']
    rw [Expr.eval_rename u hl hM φ φ' cv.levelParams h σ₀ e ρ₀ hd]

/-- The level parameters a constant's terms mention are its own. -/
def LevelsDefined : ConstantInfo → Prop
  | .defnInfo cv v _ => cv.type.allLevelParamsDefined cv.levelParams = true ∧
      v.allLevelParamsDefined cv.levelParams = true
  | .recInfo cv _ _ _ rules => cv.type.allLevelParamsDefined cv.levelParams = true ∧
      ∀ rl ∈ rules, rl.rhs.allLevelParamsDefined cv.levelParams = true
  | ci => ci.toConstantVal.type.allLevelParamsDefined ci.toConstantVal.levelParams = true

/-- **A constant holds in `M'` renamed exactly where it holds in `M`**, for `M'` reading the
renamed constants as `M` reads the originals, the renaming of universe parameters injective on the
constant's own parameters, `Eq` and the literals' names fixed, and the constant's terms mentioning
only its own parameters. -/
theorem modelOf_rename {c : Name → Name} (u : Name → Name) (hEq : c eqName = eqName) (hl : LitFixed c)
    {M M' : Name → List Nat → V} (hM : ReadsAs c M M') (ci : ConstantInfo)
    (hd : LevelsDefined ci)
    (hinj : ∀ p ∈ ci.toConstantVal.levelParams, ∀ q ∈ ci.toConstantVal.levelParams,
      u p = u q → p = q) :
    ModelOf M' (renameConstantInfo c u ci) ↔ ModelOf M ci := by
  have hlen : ∀ vals : List Nat,
      vals.length = (renameConstantInfo c u ci).toConstantVal.levelParams.length ↔
        vals.length = ci.toConstantVal.levelParams.length := by
    intro vals; cases ci <;> simp [renameConstantInfo, renameConstantVal, ConstantInfo.toConstantVal]
  have hφ : ∀ (cv : ConstantVal), cv = ci.toConstantVal → ∀ vals : List Nat,
      ∀ p ∈ cv.levelParams, Level.assign (renameConstantVal c u cv).levelParams vals (u p)
        = Level.assign cv.levelParams vals p := by
    intro cv hcv vals
    subst hcv
    exact assign_map u _ vals hinj
  have hmem : ∀ (cv : ConstantVal), cv = ci.toConstantVal →
      cv.type.allLevelParamsDefined cv.levelParams = true → ∀ vals : List Nat,
      (M' (c cv.name) vals ∈ˢ Expr.eval M' (Level.assign (renameConstantVal c u cv).levelParams vals)
          σ₀ ρ₀ (renameConstantVal c u cv).type
        ↔ M cv.name vals ∈ˢ Expr.eval M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type) := by
    intro cv hcv hty vals
    show M' (c cv.name) vals ∈ˢ Expr.eval M' _ σ₀ ρ₀ (renameExpr c u cv.type) ↔ _
    rw [hM, Expr.eval_rename u hl hM _ _ cv.levelParams (hφ cv hcv vals) σ₀ cv.type ρ₀ hty]
  have hval : ∀ (cv : ConstantVal), cv = ci.toConstantVal → ∀ v : Expr,
      v.allLevelParamsDefined cv.levelParams = true → ∀ vals : List Nat,
      (M' (c cv.name) vals = Expr.eval M' (Level.assign (renameConstantVal c u cv).levelParams vals)
          σ₀ ρ₀ (renameExpr c u v)
        ↔ M cv.name vals = Expr.eval M (Level.assign cv.levelParams vals) σ₀ ρ₀ v) := by
    intro cv hcv v hv vals
    rw [hM, Expr.eval_rename u hl hM _ _ cv.levelParams (hφ cv hcv vals) σ₀ v ρ₀ hv]
  unfold ModelOf
  apply forall_congr'
  intro vals
  rw [hlen vals]
  apply imp_congr_right
  intro _
  cases ci with
  | axiomInfo cv => exact and_congr (hmem cv rfl hd vals) Iff.rfl
  | thmInfo cv => exact and_congr (hmem cv rfl hd vals) Iff.rfl
  | indInfo cv caps => exact and_congr (hmem cv rfl hd vals) Iff.rfl
  | ctorInfo cv np nf ind => exact and_congr (hmem cv rfl hd vals) Iff.rfl
  | defnInfo cv v hint =>
    obtain ⟨hty, hv⟩ := hd
    exact and_congr (hmem cv rfl hty vals) (hval cv rfl v hv vals)
  | recInfo cv mI rP isK rules =>
    obtain ⟨hty, hrules⟩ := hd
    refine and_congr (hmem cv rfl hty vals) ?_
    show (∀ i rl, (rules.map (renameRecRule c u))[i]? = some rl →
        RuleHolds V M' _ (renameConstantVal c u cv) mI rP i rl) ↔ _
    constructor
    · intro H i rl hrl
      have := H i (renameRecRule c u rl) (by simp [hrl])
      exact (ruleHolds_rename u hEq hl hM _ _ cv mI rP i rl hty
        (hrules rl (List.mem_of_getElem? hrl)) (hφ cv rfl vals)).1 this
    · intro H i rl' hrl'
      obtain ⟨rl, hrl, rfl⟩ : ∃ rl, rules[i]? = some rl ∧ renameRecRule c u rl = rl' := by
        simpa [List.getElem?_map] using hrl'
      exact (ruleHolds_rename u hEq hl hM _ _ cv mI rP i rl hty
        (hrules rl (List.mem_of_getElem? hrl)) (hφ cv rfl vals)).2 (H i rl hrl)

/-- A constant's own universe parameters are renamed injectively. -/
def ParamsInj (u : Name → Name) (ci : ConstantInfo) : Prop :=
  ∀ p ∈ ci.toConstantVal.levelParams, ∀ q ∈ ci.toConstantVal.levelParams, u p = u q → p = q

/-- **The renamed constants hold in `M'` exactly where the originals hold in `M`** (the public
`IsModel`): `C'` is the renamed image of `C`. -/
theorem isModel_rename {c : Name → Name} (u : Name → Name) (hEq : c eqName = eqName) (hl : LitFixed c)
    {M M' : Name → List Nat → V} (hM : ReadsAs c M M') {C C' : ConstantInfo → Prop}
    (hC : ∀ ci, C ci → LevelsDefined ci ∧ ParamsInj u ci)
    (himg : ∀ c', C' c' ↔ ∃ ci, C ci ∧ c' = renameConstantInfo c u ci) :
    IsModel V M' C' ↔ IsModel V M C := by
  constructor
  · intro H ci hci
    exact (modelOf_rename u hEq hl hM ci (hC ci hci).1 (hC ci hci).2).1
      (H _ ((himg _).2 ⟨ci, hci, rfl⟩))
  · intro H c' hc'
    obtain ⟨ci, hci, rfl⟩ := (himg c').1 hc'
    exact (modelOf_rename u hEq hl hM ci (hC ci hci).1 (hC ci hci).2).2 (H ci hci)

omit [SetTheory V] in
/-- The model of the actual names, read through the renaming, reads the renamed constants as
the originals. -/
theorem readsAs_comp (c : Name → Name) (M' : Name → List Nat → V) :
    ReadsAs c (fun n => M' (c n)) M' := fun _ _ => rfl

/-- A model of the internal names that does not tell apart names the renaming identifies has an
actual-name model reading the renamed constants as the originals. -/
theorem exists_readsAs (c : Name → Name) (M : Name → List Nat → V)
    (hfib : ∀ n n', c n = c n' → M n = M n') : ∃ M', ReadsAs c M M' := by
  classical
  refine ⟨fun n' us => if h : ∃ n, c n = n' then M h.choose us else ConLeche.SetTheory.empty,
    fun n us => ?_⟩
  have h : ∃ m, c m = c n := ⟨n, rfl⟩
  simp only [h, dite_true]
  rw [hfib _ _ h.choose_spec]

end Transfer

end VLean.TermAdmission.PublicRename
