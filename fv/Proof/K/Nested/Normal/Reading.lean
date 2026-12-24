import Proof.K.Nested.Occur.LevelRange
import Proof.K.Nested.Substitution.Translation
import Spec.Rules.Families.NestedPublicNormalization
import Spec.Rules.Families.NestedPublicLayout

/-! The reading of stored terms in the level representation of the nested
public certificate (`docs/nested-public/contract.md`, section 0), and the
facts that relate it to the encoded terms of
`Spec/Rules/Families/NestedPublic*.lean`.

A stored term names the elimination universe of a large block by the index
0 and the block's universe `j` by `j + L`, with `L` one for a large block and
zero otherwise. The con-leche names of these indices are `repFormals`. A
stage bundle whose `ps` code is zero uses only the block's own universes;
its raw term is the stored term with every index lowered by `L`.

None of the statements here mentions a circuit. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open CoreSoundness (Names term level declarationNames)
open VLean.Core (Spine exprLpb lpb)
open VLean.Core.Families.Nested.PublicCheck
open Substitution (substExpr substLevel positionalLookup)
open Occur (paramNames)

/-! ## Names -/

/-- The universe names of the level representation: the elimination
universe first when the block is large. -/
def repFormals (nu : Nat) (large : Bool) : List ConLeche.Name :=
  if large then motiveName :: formals nu else formals nu

theorem recursorFormals_eq (b : Core.Families.Block) :
    recursorFormals b = repFormals b.numUniverses b.large := rfl

/-- The formal universe names of a stage bundle: `ps` code zero is the
block's own names, any other code the recursors'. -/
def formalsAt (nu : Nat) (large : Bool) (ps : Swirl.F) : List ConLeche.Name :=
  if ps = 0 then formals nu else repFormals nu large

/-- A name assignment reads the level representation of a block with `nu`
universes: constants are named by their slot index, and the indices below
`nu + L` by `repFormals`. -/
structure Represents (names : Names) (nu : Nat) (large : Bool) : Prop where
  constant : ∀ c, names.constant c = indexNames.constant c
  levelParam : ∀ i, i < nu + large.toNat →
    names.levelParam i = (repFormals nu large)[i]?.getD .anonymous

/-- The reading whose every index is named by `repFormals`. -/
def repNames (nu : Nat) (large : Bool) : Names :=
  declarationNames indexNames (repFormals nu large)

theorem represents_repNames (nu : Nat) (large : Bool) : Represents (repNames nu large) nu large :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- At `ps` code one the reading of a stored term is its encoding. -/
theorem readTerm_repNames (nu : Nat) (large : Bool) (e : VLean.Expr) :
    term (repNames nu large) id e = encode (repFormals nu large) e := rfl

/-- The universe names of a stage bundle of a block, by its `ps` code. -/
theorem formalsAt_block (b : Core.Families.Block) (ps : Swirl.F) :
    formalsAt b.numUniverses b.large ps =
      if ps = 0 then formals b.numUniverses else recursorFormals b := rfl

/-- The level representation as one name assignment for every number of
universes: index zero is the elimination universe of a large block, and
the index `j + L` is the universe `j` of the block. -/
def commonNames (large : Bool) : Names :=
  { indexNames with
    levelParam := fun i =>
      if large && i == 0 then motiveName else indexNames.levelParam (i - large.toNat) }

theorem represents_commonNames (nu : Nat) (large : Bool) :
    Represents (commonNames large) nu large := by
  refine ⟨fun _ => rfl, fun i below => ?_⟩
  cases large with
  | false =>
    have inside : i < nu := by simpa using below
    simp [commonNames, repFormals, formals, indexNames, inside]
  | true =>
    cases i with
    | zero => rfl
    | succ j =>
      have inside : j < nu := by simpa using below
      simp [commonNames, repFormals, formals, indexNames, inside]

/-! ## Raw preimages -/

/-- The stored term with every universe index lowered by `lo`. -/
def lower (lo : Nat) : VLean.Expr → VLean.Expr :=
  substExpr fun i => some (.param (i - lo))

theorem index_range {lo hi i : Nat}
    (h : (paramNames indexNames lo hi).contains (indexNames.levelParam i) = true) :
    lo ≤ i ∧ i < hi := by
  obtain ⟨j, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  have same : j = i := by simpa [indexNames] using eq
  subst same
  have := List.mem_range'_1.mp mem
  omega

/-- A bundle's `ps` code and the lower bound of the stored indices. -/
def Code (large : Bool) (ps : Swirl.F) (lo : Nat) : Prop :=
  (ps = 0 ∧ lo = large.toNat) ∨ (ps ≠ 0 ∧ lo = 0)

theorem formalsAt_get (nu : Nat) {large : Bool} {ps : Swirl.F} {lo i : Nat}
    (code : Code large ps lo) (lower : lo ≤ i) :
    (formalsAt nu large ps)[i - lo]?.getD .anonymous =
      (repFormals nu large)[i]?.getD .anonymous := by
  rcases code with ⟨rfl, rfl⟩ | ⟨ne, rfl⟩
  · cases large
    · simp [formalsAt, repFormals]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at lower; omega⟩
      simp [formalsAt, repFormals]
  · simp [formalsAt, ne]

variable {names : Names} {nu : Nat} {large : Bool} {ps : Swirl.F} {lo : Nat}

theorem level_lower (rep : Represents names nu large) (code : Code large ps lo) (u : VLean.Level)
    (range : (level indexNames u).allParamsDefined
      (paramNames indexNames lo (nu + large.toNat)) = true) :
    level (declarationNames indexNames (formalsAt nu large ps))
      (substLevel (fun i => some (.param (i - lo))) u) = level names u := by
  induction u with
  | zero => rfl
  | param i =>
    obtain ⟨lower, upper⟩ := index_range range
    simp only [substLevel, Option.getD_some, level, declarationNames]
    rw [formalsAt_get nu code lower, rep.levelParam i upper]
  | succ u ih =>
    simp only [substLevel, level]
    rw [ih range]
  | max u v ihU ihV | imax u v ihU ihV =>
    simp only [level, ConLeche.Level.allParamsDefined, Bool.and_eq_true] at range
    simp only [substLevel, level, ihU range.1, ihV range.2]

/-- Lowering the indices of a term whose indices lie in `[lo, nu + L)` gives
a raw term of the bundle that encodes to the reading. -/
theorem encode_lower (rep : Represents names nu large) (code : Code large ps lo) (e : VLean.Expr)
    (range : (term indexNames id e).allLevelParamsDefined
      (paramNames indexNames lo (nu + large.toNat)) = true) :
    encode (formalsAt nu large ps) (lower lo e) = term names id e := by
  unfold encode lower
  induction e with
  | bvar i => rfl
  | fvar i t ih =>
    simp only [substExpr, term]
    rw [ih range]
  | sort u =>
    simp only [substExpr, term]
    rw [level_lower rep code u range]
  | const s us =>
    simp only [term, ConLeche.Expr.allLevelParamsDefined, List.all_map, List.all_eq_true,
      Function.comp_apply] at range
    simp only [substExpr, term, List.map_map]
    have levels : us.map (level (declarationNames indexNames (formalsAt nu large ps)) ∘
        substLevel fun i => some (.param (i - lo))) = us.map (level names) :=
      List.map_congr_left fun u mem => level_lower rep code u (range u mem)
    rw [levels]
    exact congrArg (ConLeche.Expr.const · _) (rep.constant s).symm
  | app a b ihA ihB | lam a b ihA ihB | pi a b ihA ihB =>
    simp only [term, ConLeche.Expr.allLevelParamsDefined, Bool.and_eq_true] at range
    simp only [substExpr, term, ihA range.1, ihB range.2]
  | letE t v b ihT ihV ihB =>
    simp only [term, ConLeche.Expr.allLevelParamsDefined, Bool.and_eq_true] at range
    simp only [substExpr, term, ihT range.1.1, ihV range.1.2, ihB range.2]
  | proj s i t ih =>
    simp only [substExpr, term]
    rw [ih range]
    exact congrArg (ConLeche.Expr.proj · _ _) (rep.constant s).symm
  | natLit n => rfl
  | strLit s => rfl

theorem spine_subst (f : Nat → Option VLean.Level) {e h : VLean.Expr} {args : List VLean.Expr}
    (spine : Spine e h args) :
    Spine (substExpr f e) (substExpr f h) (args.map (substExpr f)) := by
  induction spine with
  | spine_head e head =>
    refine .spine_head _ fun g a eq => ?_
    cases e <;> simp [substExpr] at eq
    exact head _ _ rfl
  | spine_app g a h args _ ih =>
    simpa [substExpr] using Spine.spine_app _ (substExpr f a) _ _ ih

theorem inert_subst {stage : Core.Families.Context} {e : VLean.Expr} (f : Nat → Option VLean.Level)
    (inert : Inert stage e) : Inert stage (substExpr f e) := by
  cases inert with
  | sort u => exact .sort _
  | pi a b => exact .pi _ _
  | lam a b => exact .lam _ _
  | fvar _ i ty args spine => exact .fvar _ i _ _ (spine_subst f spine)
  | family _ i arity provider us args template spine typed inductiveSlot =>
    exact .family _ i arity provider _ _ template (spine_subst f spine) typed inductiveSlot
  | constant _ i arity provider us args template spine typed stuck noEliminator noNatOp =>
    exact .constant _ i arity provider _ _ template (spine_subst f spine) typed stuck noEliminator
      noNatOp

theorem rigid_subst {stage : Core.Families.Context} {e : VLean.Expr}
    (f : Nat → Option VLean.Level) (rigid : RigidTerm stage e) : RigidTerm stage (substExpr f e) := by
  cases rigid with
  | pi a b => exact .pi _ _
  | fvar _ i ty args spine => exact .fvar _ i _ _ (spine_subst f spine)
  | family _ i arity provider us args template spine typed inductiveSlot =>
    exact .family _ i arity provider _ _ template (spine_subst f spine) typed inductiveSlot

/-- The parameter range that the preimage guard of a row establishes for a
stored term at a `ps` code. -/
def Guarded (nu : Nat) (large : Bool) (ps : Swirl.F) (e : VLean.Expr) : Prop :=
  ∃ lo, Code large ps lo ∧
    (term indexNames id e).allLevelParamsDefined
      (paramNames indexNames lo (nu + large.toNat)) = true

theorem rawInert_of_guard {stage : Core.Families.Context} {e : VLean.Expr}
    (rep : Represents names nu large) (guard : Guarded nu large ps e) (inert : Inert stage e) :
    RawInert stage (formalsAt nu large ps) (term names id e) := by
  obtain ⟨lo, code, range⟩ := guard
  exact ⟨lower lo e, encode_lower rep code e range, inert_subst _ inert⟩

theorem encodedRigid_of_guard {stage : Core.Families.Context} {e : VLean.Expr}
    (rep : Represents names nu large) (guard : Guarded nu large ps e) (rigid : RigidTerm stage e)
    (closed : (term names id e).looseBVarsBounded 0 = true) :
    EncodedRigid stage (formalsAt nu large ps) (term names id e) := by
  obtain ⟨lo, code, range⟩ := guard
  exact ⟨closed, lower lo e, encode_lower rep code e range, rigid_subst _ rigid⟩

/-! ## Stored definitions -/

theorem substGo_at {ps : List ConLeche.Name} (nodup : ps.Nodup) {vs : List ConLeche.Level}
    {i : Nat} {n : ConLeche.Name} {v : ConLeche.Level}
    (name : ps[i]? = some n) (value : vs[i]? = some v) :
    ConLeche.Level.subst.go ps vs n = v := by
  induction ps generalizing vs i with
  | nil => simp at name
  | cons p ps ih =>
    cases vs with
    | nil => simp at value
    | cons w vs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at name value
        subst name value
        simp [ConLeche.Level.subst.go]
      | succ j =>
        simp only [List.getElem?_cons_succ] at name value
        have ne : p ≠ n := by
          intro eq
          subst eq
          exact (List.nodup_cons.mp nodup).1 (List.mem_of_getElem? name)
        simp only [ConLeche.Level.subst.go, ne, ↓reduceIte]
        exact ih (List.nodup_cons.mp nodup).2 name value

theorem level_instantiate (names : Names) {ps : List ConLeche.Name} (nodup : ps.Nodup)
    {us : List VLean.Level} (len : us.length = ps.length) (u : VLean.Level)
    (bound : lpb u ≤ ps.length) :
    ConLeche.Level.subst ps (us.map (level names)) (level (declarationNames indexNames ps) u) =
      level names (substLevel (positionalLookup us) u) := by
  induction u with
  | zero => rfl
  | param i =>
    have hi : i < ps.length := by simp only [lpb] at bound; omega
    have hu : i < us.length := len ▸ hi
    simp only [level, declarationNames, ConLeche.Level.subst, substLevel, positionalLookup,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hu, Option.getD_some]
    exact substGo_at nodup (List.getElem?_eq_getElem hi) (by simp [hu])
  | succ u ih =>
    simp only [level, ConLeche.Level.subst, substLevel]
    rw [ih bound]
  | max u v ihU ihV | imax u v ihU ihV =>
    obtain ⟨bu, bv⟩ := Nat.max_le.mp bound
    simp only [level, ConLeche.Level.subst, substLevel, ihU bu, ihV bv]

theorem lpb_le_of_mem {us : List VLean.Level} {n : Nat}
    (bound : us.foldr (fun u b => max (lpb u) b) 0 ≤ n) {u : VLean.Level} (mem : u ∈ us) :
    lpb u ≤ n := by
  induction us with
  | nil => simp at mem
  | cons v us ih =>
    obtain ⟨head, tail⟩ := Nat.max_le.mp bound
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head
    · exact ih tail mem

/-- Instantiating the encoding of a stored body at the level arguments of
a constant is the positional substitution of the stored levels. The universe
names of the entry are distinct, the argument list covers them, and the
body's indices are below their number. -/
theorem instantiate_encode {names : Names} (constant : ∀ c, names.constant c = indexNames.constant c)
    {ps : List ConLeche.Name} (nodup : ps.Nodup) {us : List VLean.Level}
    (len : us.length = ps.length) (e : VLean.Expr) (bound : exprLpb e ≤ ps.length) :
    (encode ps e).instantiateLevelParams ps (us.map (level names)) =
      term names id (substExpr (positionalLookup us) e) := by
  unfold encode
  induction e with
  | bvar i => rfl
  | fvar i t ih =>
    simp only [substExpr, term, ConLeche.Expr.instantiateLevelParams]
    rw [ih bound]
  | sort u =>
    simp only [substExpr, term, ConLeche.Expr.instantiateLevelParams]
    rw [level_instantiate names nodup len u bound]
  | const s vs =>
    simp only [substExpr, term, ConLeche.Expr.instantiateLevelParams, List.map_map]
    have levels : vs.map (ConLeche.Level.subst ps (us.map (level names)) ∘
        level (declarationNames indexNames ps)) =
        vs.map (level names ∘ substLevel (positionalLookup us)) :=
      List.map_congr_left fun u mem =>
        level_instantiate names nodup len u (lpb_le_of_mem bound mem)
    rw [levels]
    exact congrArg (ConLeche.Expr.const · _) (constant s).symm
  | app a b ihA ihB | lam a b ihA ihB | pi a b ihA ihB =>
    obtain ⟨ba, bb⟩ := Nat.max_le.mp bound
    simp only [substExpr, term, ConLeche.Expr.instantiateLevelParams, ihA ba, ihB bb]
  | letE t v b ihT ihV ihB =>
    obtain ⟨bt, rest⟩ := Nat.max_le.mp bound
    obtain ⟨bv, bb⟩ := Nat.max_le.mp rest
    simp only [substExpr, term, ConLeche.Expr.instantiateLevelParams, ihT bt, ihV bv, ihB bb]
  | proj s i t ih =>
    simp only [substExpr, term, ConLeche.Expr.instantiateLevelParams]
    rw [ih bound]
    exact congrArg (ConLeche.Expr.proj · _ _) (constant s).symm
  | natLit n => rfl
  | strLit s => rfl

theorem term_apps (names : Names) (index : Nat → Nat) (xs : List VLean.Expr) (f : VLean.Expr) :
    term names index (xs.foldl VLean.Expr.app f) =
      ConLeche.Expr.mkAppN (term names index f) (xs.map (term names index)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simpa [ConLeche.Expr.mkAppN, term] using ih (.app f x)

/-! ## Sort telescopes -/

/-- Ending in a sort does not depend on the names. -/
theorem endsInSort_term (n1 n2 : Names) (i1 i2 : Nat → Nat) (e : VLean.Expr) :
    endsInSort (term n1 i1 e) = endsInSort (term n2 i2 e) := by
  induction e with
  | pi a b _ ih => simpa only [term, endsInSort] using ih
  | _ => simp [term, endsInSort]

end VLean.K.Nested.Normal
