import Proof.K.Nested.Tables.Reads
import Proof.K.Nested.Compare.LevelNames
import Proof.K.Nested.Apart.LevelNames
import Proof.K.Nested.Typing.Encoding
import Proof.TermAdmission.PublicRename
import Proof.Families.NestedSourceView
import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-! Changes of universe names between the interpretations of the shared buses.

`NpMap` and `NpLvlEq` are interpreted at `positionalNames`. The certificate
reads the same terms at the names of its block. Lifting and dropping of bound
variables commute with a change of names, and the comparison up to equivalent
levels does not depend on the names when they are distinct. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open CoreSoundness (Names term level declarationNames)
open TermAdmission.PublicRename (renameExpr renameLevel)
open Substitution (positionalNames namedLevel substLevel substExpr positionalLookup)
open Core.Families.Nested.PublicCheck (indexNames)

/-- The names of the level representation of a block, with distinct levels. -/
structure Named (names : Names) : Prop where
  constant : names.constant = indexNames.constant
  distinct : Function.Injective names.levelParam

theorem named_block (large : Bool) : Named (Tables.blockNames large) :=
  ⟨rfl, Compare.bundleNames_injective large⟩

/-- The change of names from `positionalNames`. -/
def onLevels (names : Names) : ConLeche.Name → ConLeche.Name
  | .num _ i => names.levelParam i
  | n => n

theorem level_onLevels (names : Names) (constant : Nat → ConLeche.Name) (u : Level) :
    renameLevel (onLevels names) (level (positionalNames constant) u) = level names u := by
  induction u <;> simp_all [level, renameLevel, positionalNames, onLevels]

theorem term_onLevels (names : Names) (e : VLean.Expr) :
    renameExpr id (onLevels names) (term (positionalNames names.constant) id e) = term names id e := by
  have levels : renameLevel (onLevels names) ∘ level (positionalNames names.constant) = level names :=
    funext fun u => level_onLevels names _ u
  induction e with
  | sort u => simp only [term, renameExpr, level_onLevels]
  | const c us => simp only [term, renameExpr, List.map_map, levels]; rfl
  | proj c i e ih => simp only [term, renameExpr, ih]; rfl
  | _ => simp_all [term, renameExpr]

private theorem named_level (constant : Nat → ConLeche.Name) :
    level (positionalNames constant) = namedLevel := by
  funext u
  induction u <;> simp_all [level, namedLevel, positionalNames]

/-- Equality up to equivalent levels at positional names holds at every
naming with distinct level names. -/
theorem lvlEq_names {names : Names} (distinct : Function.Injective names.levelParam)
    (a b : VLean.Expr)
    (same : (term (positionalNames names.constant) id a).lvlEq
      (term (positionalNames names.constant) id b) = true) :
    (term names id a).lvlEq (term names id b) = true := by
  have direct {a b : VLean.Expr} (h : term (positionalNames names.constant) id a =
      term (positionalNames names.constant) id b) : (term names id a).lvlEq (term names id b) = true := by
    have eq := congrArg (renameExpr id (onLevels names)) h
    rw [term_onLevels, term_onLevels] at eq
    rw [eq, ConLeche.Expr.lvlEq.eq_def]
    simp
  induction a generalizing b with
  | bvar i | fvar i t | natLit n | strLit s =>
    rw [ConLeche.Expr.lvlEq.eq_def] at same
    exact direct (by simpa [term] using same)
  | sort u =>
    rw [ConLeche.Expr.lvlEq.eq_def] at same
    rcases Bool.or_eq_true_iff.mp same with h | h
    · exact direct (by simpa using h)
    · cases b <;> simp only [term, Bool.false_eq_true] at h
      rw [named_level, Apart.isEquiv_names distinct] at h
      rw [ConLeche.Expr.lvlEq.eq_def]
      simp [term, h]
  | const n us =>
    rw [ConLeche.Expr.lvlEq.eq_def] at same
    rcases Bool.or_eq_true_iff.mp same with h | h
    · exact direct (by simpa using h)
    · cases b <;> simp only [term, Bool.false_eq_true] at h
      rw [named_level, Apart.isEquivList_names distinct] at h
      rw [ConLeche.Expr.lvlEq.eq_def]
      simpa [term, positionalNames] using Or.inr h
  | app f a hf ha | lam f a hf ha | pi f a hf ha =>
    rw [ConLeche.Expr.lvlEq.eq_def] at same
    rcases Bool.or_eq_true_iff.mp same with h | h
    · exact direct (by simpa using h)
    · cases b <;> simp only [term, Bool.false_eq_true, Bool.and_eq_true] at h
      rw [ConLeche.Expr.lvlEq.eq_def]
      simp [term, hf _ h.1, ha _ h.2]
  | letE t v e ht hv he =>
    rw [ConLeche.Expr.lvlEq.eq_def] at same
    rcases Bool.or_eq_true_iff.mp same with h | h
    · exact direct (by simpa using h)
    · cases b <;> simp only [term, Bool.false_eq_true, Bool.and_eq_true] at h
      rw [ConLeche.Expr.lvlEq.eq_def]
      simp [term, ht _ h.1.1, hv _ h.1.2, he _ h.2]
  | proj s i e he =>
    rw [ConLeche.Expr.lvlEq.eq_def] at same
    rcases Bool.or_eq_true_iff.mp same with h | h
    · exact direct (by simpa using h)
    · cases b with
      | proj s' i' e' =>
        simp only [term, Bool.and_eq_true] at h
        have parts : names.constant s = names.constant s' ∧ i = i' := by
          simpa [positionalNames] using h.1
        rw [ConLeche.Expr.lvlEq.eq_def]
        simp [term, he _ h.2, parts]
      | _ => simp only [term, Bool.false_eq_true] at h

/-! ### Level instantiation -/

private theorem level_instantiate {names : Names} {us : List Level} {u : Level}
    (bound : Core.lpb u ≤ us.length) : level names (substLevel (positionalLookup us) u) =
      FamilySoundness.NestedSourceView.lvInst (us.map (level names)) u := by
  induction u with
  | param i =>
    have inside : i < us.length := by simpa [Core.lpb] using bound
    simp [substLevel, positionalLookup, FamilySoundness.NestedSourceView.lvInst,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside]
  | _ => simp_all [substLevel, Core.lpb, level, FamilySoundness.NestedSourceView.lvInst, Nat.max_le]

/-- The type of a stored constant at given levels is con-leche's instantiation
of its encoded type. -/
theorem term_instantiate {names : Names} (named : Named names) {ps : List ConLeche.Name}
    (nodup : ps.Nodup) {us : List Level} (len : us.length = ps.length) {e : VLean.Expr}
    (bound : Core.exprLpb e ≤ ps.length) :
    term names id (substExpr (positionalLookup us) e) =
      (Core.Families.Nested.PublicCheck.encode ps e).instantiateLevelParams ps
        (us.map (level names)) := by
  rw [Core.Families.Nested.PublicCheck.encode, FamilySoundness.NestedSourceView.instantiate_term
    indexNames ps _ nodup (by rw [List.length_map]; exact len) e bound]
  rw [← len] at bound
  clear len nodup
  induction e with
  | const slot levels =>
    have every := FamilySoundness.NestedSourceView.foldr_lpb_le (by simpa [Core.exprLpb] using bound)
    simp only [substExpr, term, FamilySoundness.NestedSourceView.termI, List.map_map, named.constant]
    congr 1
    exact List.map_congr_left fun u hu => level_instantiate (every u hu)
  | _ => simp_all [substExpr, Core.exprLpb, term, FamilySoundness.NestedSourceView.termI,
      level_instantiate, Nat.max_le, named.constant]

end VLean.K.Nested.Iota
