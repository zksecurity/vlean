import Proof.Families.NestedValueAliasComparison
import Proof.Families.NestedWalkContexts

/-!
# Rigid types and value aliases under a constant renaming

A finite source rigid type (`rigidB env T`) renames to a target rigid type (`TRigid env' d`), and a
finite source value alias pair (`valueAliasSideB`) to a target `valueAliasCmp`, under only finite
lookup relations:

* `FamilyLookups r env.find? env'.find?`: a source inductive family is stored at its renaming;
* the head-safety condition `HeadSafe`: for every source inductive family `C`, `r C` is not a `Nat`
  operation and not `Nat.zero` (consulted heads only; no global fixed `Nat` names);
* `MonomorphicAliasLookups`: a source definition without universe parameters is stored at its
  renaming, with the renamed value and type;
* `ValueHeadSafe`: the renaming of a stored definition's name is not `Nat.zero`.

These are proof-side facts to be derived from the source table and the history, not premises of
acceptance.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRigidRename
open ConLeche VLean.TermAdmission.PublicRename VLean.FamilySoundness.NestedWalkContexts
  VLean.FamilySoundness.NestedTermCertificate VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedValueAliasComparison VLean.Families.NestedLiteralWhnf
  VLean.Families.NestedLiteralWalk VLean.FamilySoundness.NestedRigidHeads
  VLean.FamilySoundness.NestedRigidCertificate

/-! ## Loose bound variables -/

theorem rename_looseBVarsBounded (c u : Name → Name) :
    ∀ (e : ConLeche.Expr) (k : Nat), (renameExpr c u e).looseBVarsBounded k = e.looseBVarsBounded k
  | .bvar _, _ => rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .app f a, k => by simp [renameExpr, ConLeche.Expr.looseBVarsBounded, rename_looseBVarsBounded c u f,
      rename_looseBVarsBounded c u a]
  | .lam t b, k => by simp [renameExpr, ConLeche.Expr.looseBVarsBounded, rename_looseBVarsBounded c u t,
      rename_looseBVarsBounded c u b]
  | .forallE t b, k => by simp [renameExpr, ConLeche.Expr.looseBVarsBounded, rename_looseBVarsBounded c u t,
      rename_looseBVarsBounded c u b]
  | .letE t v b, k => by simp [renameExpr, ConLeche.Expr.looseBVarsBounded, rename_looseBVarsBounded c u t,
      rename_looseBVarsBounded c u v, rename_looseBVarsBounded c u b]
  | .proj _ _ e, k => by simp [renameExpr, ConLeche.Expr.looseBVarsBounded, rename_looseBVarsBounded c u e]

/-! ## The lookup conditions -/

/-- **Head safety**: the renaming of a stored source family is not a `Nat` operation nor `Nat.zero`. -/
def HeadSafe (c : Name → Name) (env : Env) : Prop :=
  ∀ C cv caps, env.find? C = some (.indInfo cv caps) → ¬ NatOpName (c C) ∧ c C ≠ natZeroName

/-- **Monomorphic definition lookups**: a source definition with no universe parameters is stored at
its renaming, with the renamed value and the renamed type, and no universe parameters. -/
structure MonomorphicAliasLookups (c : Name → Name) (env env' : Env) : Prop where
  defn : ∀ N cv v hint, env.find? N = some (.defnInfo cv v hint) → cv.levelParams = [] →
    ∃ cv' hint', env'.find? (c N) = some (.defnInfo cv' (renameExpr c id v) hint') ∧
      cv'.levelParams = [] ∧ cv'.type = renameExpr c id cv.type

/-- The renaming of a stored definition's name is not `Nat.zero`. -/
def ValueHeadSafe (c : Name → Name) (env : Env) : Prop :=
  ∀ N cv v hint, env.find? N = some (.defnInfo cv v hint) → c N ≠ natZeroName

/-! ## Rigid types -/

theorem rename_fvarSpine (c : Name → Name) {e : ConLeche.Expr} (h : FvarSpine e) :
    FvarSpine (renameExpr c id e) := by
  induction h with
  | fvar i t => exact .fvar i _
  | app _ a ih => exact .app ih _

theorem rename_inertSpine {c : Name → Name} {env env' : Env}
    (hF : FamilyLookups c env.find? env'.find?) (hHead : HeadSafe c env) :
    ∀ {C : Name} {us : List ConLeche.Level} {e : ConLeche.Expr}, InertSpine env C us e →
      (∃ cv caps, env.find? C = some (.indInfo cv caps)) →
      InertSpine env' (c C) (us.map (renameLevel id)) (renameExpr c id e) := by
  intro C us e h
  induction h with
  | const ci found kind notNat =>
    intro ⟨cv, caps, hC⟩
    obtain ⟨caps', hit, -, -, -⟩ := hF.former C cv caps hC
    exact .const (c C) _ _ hit trivial (hHead C cv caps hC).1
  | app _ a ih => exact fun hC => .app (ih hC) _

/-- **A finite source rigid type renames to a target rigid type.** -/
theorem rigidB_rename {c : Name → Name} {env env' : Env} (hF : FamilyLookups c env.find? env'.find?)
    (hHead : HeadSafe c env) {T : ConLeche.Expr} (h : rigidB env T = true) (d : Nat) :
    TRigid env' d (renameExpr c id T) := by
  unfold rigidB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hs⟩ := h
  have hc' : (renameExpr c id T).looseBVarsBounded 0 = true := by
    rw [rename_looseBVarsBounded]; exact hc
  have viaInert : ∀ {e : ConLeche.Expr}, inertB env e = true →
      (renameExpr c id e).looseBVarsBounded 0 = true → TRigid env' d (renameExpr c id e) := by
    intro e hi hce
    rcases inert_cases (inertB_sound hi) with hf | ⟨C, us, cv, caps, hs', hC, hn⟩
    · exact TRigid.fvarSpine env' d (rename_fvarSpine c hf) hce
    · obtain ⟨caps', hit, -, -, -⟩ := hF.former C cv caps hC
      exact TRigid.ind env' d (rename_inertSpine hF hHead hs' ⟨cv, caps, hC⟩) hit
        (hHead C cv caps hC).2 hce
  cases T with
  | forallE a b => exact TRigid.pi env' d _ _ hc'
  | fvar i t => exact TRigid.fvarSpine env' d (rename_fvarSpine c (.fvar i t)) hc'
  | app f a => exact viaInert (by simpa using hs) hc'
  | const n us => exact viaInert (by simpa using hs) hc'
  | bvar _ | sort _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ => simp at hs

/-! ## Value aliases -/

theorem valueAliasDefB_rename {c : Name → Name} {env env' : Env}
    (hA : MonomorphicAliasLookups c env env') (hV : ValueHeadSafe c env) {N : Name}
    {T : ConLeche.Expr} (h : valueAliasDefB env N T = true) :
    ValueAliasDef env' (c N) (renameExpr c id T) := by
  have vd := valueAliasDefB_sound h
  obtain ⟨cv, hint, s, hN, hl, ht⟩ := vd.stored
  obtain ⟨cv', hint', hit, hl', hty⟩ := hA.defn N cv T hint hN hl
  refine ⟨⟨cv', hint', renameLevel id s, hit, hl', ?_⟩, hV N cv T hint hN⟩
  rw [hty, ht]
  rfl

/-- **A source value-alias pair renames to a target `valueAliasCmp`.** -/
theorem valueAliasSideB_rename {c : Name → Name} {env env' : Env}
    (hF : FamilyLookups c env.find? env'.find?) (hHead : HeadSafe c env)
    (hA : MonomorphicAliasLookups c env env') (hV : ValueHeadSafe c env) {a b : ConLeche.Expr}
    (h : valueAliasSideB env a b = true) (d : Nat) :
    valueAliasCmp env' d (renameExpr c id a) (renameExpr c id b) := by
  unfold valueAliasSideB at h
  split at h
  · rename_i N
    simp only [Bool.and_eq_true] at h
    refine ⟨c N, renameExpr c id b, valueAliasDefB_rename hA hV h.1, rigidB_rename hF hHead h.2 d,
      Or.inl ⟨?_, rfl⟩⟩
    simp [renameExpr]
  · contradiction

end VLean.FamilySoundness.NestedRigidRename
