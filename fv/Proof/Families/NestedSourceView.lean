import Proof.Families.NestedLiteralRename
import Proof.CoreSoundness.Agreements.Environment

/-!
# From the agreed environment to the renamed lookups

An old environment `E0` read as translated raw types (`SourceView`) and the target environment `E`
agreeing with the same source (`EnvironmentAgreement`) have pointwise renamed lookups, at the
specialized types, whatever the two level-parameter lists are: specializing a translated template
at levels `us` depends only on `us`, the template and the constant names, not on the formal names
(they are distinct and the template's parameters are within the arity).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedSourceView
open VLean.Core VLean.CoreSoundness
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id)

/-! ## The specialized template -/

/-- A template level at the levels `us`, whatever the formals are called. -/
def lvInst (us : List ConLeche.Level) : Level → ConLeche.Level
  | .zero => .zero
  | .succ u => .succ (lvInst us u)
  | .max a b => .max (lvInst us a) (lvInst us b)
  | .imax a b => .imax (lvInst us a) (lvInst us b)
  | .param i => us.getD i .zero

/-- A template expression at the levels `us`, its constants named by `N`. -/
def termI (N : Names) (us : List ConLeche.Level) : Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar i t => .fvar i (termI N us t)
  | .sort u => .sort (lvInst us u)
  | .const c vs => .const (N.constant c) (vs.map (lvInst us))
  | .app f a => .app (termI N us f) (termI N us a)
  | .lam a b => .lam (termI N us a) (termI N us b)
  | .pi a b => .forallE (termI N us a) (termI N us b)
  | .letE t v b => .letE (termI N us t) (termI N us v) (termI N us b)
  | .natLit n => .lit (.natVal n)
  | .strLit s => .lit (.strVal s)
  | .proj c i t => .proj (N.constant c) i (termI N us t)

theorem subst_go_getElem {ps : List ConLeche.Name} {us : List ConLeche.Level} (nd : ps.Nodup)
    (len : us.length = ps.length) {i : Nat} (hi : i < ps.length) :
    ConLeche.Level.subst.go ps us ps[i] = us[i]'(by omega) := by
  induction ps generalizing us i with
  | nil => exact absurd hi (by simp)
  | cons p ps ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      cases i with
      | zero => simp [ConLeche.Level.subst.go]
      | succ i =>
        have hne : p ≠ ps[i]'(by simpa using hi) := by
          intro e
          exact (List.nodup_cons.mp nd).1 (e ▸ List.getElem_mem _)
        simp only [ConLeche.Level.subst.go, List.getElem_cons_succ, hne, ite_false]
        exact ih (List.nodup_cons.mp nd).2 len _

theorem level_subst_decl (N : Names) (ps : List ConLeche.Name) (us : List ConLeche.Level)
    (nd : ps.Nodup) (len : us.length = ps.length) :
    ∀ l : Level, lpb l ≤ ps.length →
      ConLeche.Level.subst ps us (level (declarationNames N ps) l) = lvInst us l
  | .zero, _ => rfl
  | .succ u, h => by simp [level, lvInst, ConLeche.Level.subst, level_subst_decl N ps us nd len u (by simpa [lpb] using h)]
  | .max a b, h => by
    simp only [lpb, Nat.max_le] at h
    simp [level, lvInst, ConLeche.Level.subst, level_subst_decl N ps us nd len a h.1,
      level_subst_decl N ps us nd len b h.2]
  | .imax a b, h => by
    simp only [lpb, Nat.max_le] at h
    simp [level, lvInst, ConLeche.Level.subst, level_subst_decl N ps us nd len a h.1,
      level_subst_decl N ps us nd len b h.2]
  | .param i, h => by
    have hi : i < ps.length := by simp only [lpb] at h; omega
    simp only [level, declarationNames, lvInst, ConLeche.Level.subst]
    rw [List.getElem?_eq_getElem hi, Option.getD_some, subst_go_getElem nd len hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < us.length)]

theorem foldr_lpb_le {vs : List Level} {n : Nat} (h : vs.foldr (fun u b => max (lpb u) b) 0 ≤ n) :
    ∀ u ∈ vs, lpb u ≤ n := by
  induction vs with
  | nil => intro u hu; exact absurd hu (by simp)
  | cons v vs ih =>
    simp only [List.foldr_cons, Nat.max_le] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact ih h.2 u hu

/-- **Specializing a translated template depends only on the levels**, not on the formals' names. -/
theorem declNames_constant (N : Names) (ps : List ConLeche.Name) :
    (declarationNames N ps).constant = N.constant := rfl

theorem instantiate_term (N : Names) (ps : List ConLeche.Name) (us : List ConLeche.Level)
    (nd : ps.Nodup) (len : us.length = ps.length) :
    ∀ t : Expr, exprLpb t ≤ ps.length →
      (term (declarationNames N ps) id t).instantiateLevelParams ps us = termI N us t
  | .bvar i, _ => rfl
  | .fvar i t, h => by
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, instantiate_term N ps us nd len t (by simpa [exprLpb] using h)]
  | .sort u, h => by
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, level_subst_decl N ps us nd len u (by simpa [exprLpb] using h)]
  | .const c vs, h => by
    have hb := foldr_lpb_le (by simpa [exprLpb] using h)
    simp only [term, termI, ConLeche.Expr.instantiateLevelParams, declarationNames, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact level_subst_decl N ps us nd len u (hb u hu)
  | .app f a, h => by
    simp only [exprLpb, Nat.max_le] at h
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, instantiate_term N ps us nd len f h.1,
      instantiate_term N ps us nd len a h.2]
  | .lam a b, h => by
    simp only [exprLpb, Nat.max_le] at h
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, instantiate_term N ps us nd len a h.1,
      instantiate_term N ps us nd len b h.2]
  | .pi a b, h => by
    simp only [exprLpb, Nat.max_le] at h
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, instantiate_term N ps us nd len a h.1,
      instantiate_term N ps us nd len b h.2]
  | .letE t v b, h => by
    simp only [exprLpb, Nat.max_le] at h
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, instantiate_term N ps us nd len t h.1,
      instantiate_term N ps us nd len v h.2.1, instantiate_term N ps us nd len b h.2.2]
  | .natLit n, _ => rfl
  | .strLit s, _ => rfl
  | .proj c i t, h => by
    simp [term, termI, ConLeche.Expr.instantiateLevelParams, declNames_constant,
      instantiate_term N ps us nd len t (by simpa [exprLpb] using h)]

/-- Renaming the constants of a specialized template renames the names that name them. -/
theorem rename_termI (r : ConLeche.Name → ConLeche.Name) (N N' : Names) (hr : ∀ c, r (N.constant c) = N'.constant c)
    (us : List ConLeche.Level) :
    ∀ t : Expr, VLean.TermAdmission.PublicRename.renameExpr r id (termI N us t) = termI N' us t
  | .bvar i => rfl
  | .fvar i t => by simp [termI, VLean.TermAdmission.PublicRename.renameExpr, rename_termI r N N' hr us t]
  | .sort u => by simp [termI, VLean.TermAdmission.PublicRename.renameExpr, renameLevel_id]
  | .const c vs => by
    simp [termI, VLean.TermAdmission.PublicRename.renameExpr, hr, List.map_map, Function.comp_def, renameLevel_id]
  | .app f a => by simp [termI, VLean.TermAdmission.PublicRename.renameExpr, rename_termI r N N' hr us f, rename_termI r N N' hr us a]
  | .lam a b => by simp [termI, VLean.TermAdmission.PublicRename.renameExpr, rename_termI r N N' hr us a, rename_termI r N N' hr us b]
  | .pi a b => by simp [termI, VLean.TermAdmission.PublicRename.renameExpr, rename_termI r N N' hr us a, rename_termI r N N' hr us b]
  | .letE t v b => by
    simp [termI, VLean.TermAdmission.PublicRename.renameExpr, rename_termI r N N' hr us t,
      rename_termI r N N' hr us v, rename_termI r N N' hr us b]
  | .natLit n => rfl
  | .strLit s => rfl
  | .proj c i t => by simp [termI, VLean.TermAdmission.PublicRename.renameExpr, hr, rename_termI r N N' hr us t]

/-! ## The source view of an old environment -/

/-- **An old environment read as translated raw types**: each stored constant is a raw slot with its
arity and template, published as a source type, stored with distinct formals of that arity and the
translated template as its type, the template within the arity. -/
def SourceView (source : Environment) (n0 : Names) (E0 : ConLeche.Env) : Prop :=
  ∀ (key : ConLeche.Name) (ci : ConLeche.ConstantInfo), E0.find? key = some ci →
    ∃ (c arity q : Nat) (t : Expr), key = n0.constant c ∧ source.constType c arity t q ∧
      ci.toConstantVal.levelParams.Nodup ∧ ci.toConstantVal.levelParams.length = arity ∧
      ci.toConstantVal.type = term (declarationNames n0 ci.toConstantVal.levelParams) id t ∧
      exprLpb t ≤ arity ∧ t.fvb = 0

/-- **The old environment's lookups are the target's, renamed**, at the specialized types:
the two environments read the same raw types, and a renaming of constants maps the old names to the
target's. -/
theorem instRenamedLookups_of_typeLookup {source : Environment} {n0 n : Names}
    {E0 E : ConLeche.Env} (view : SourceView source n0 E0)
    (lookup : ∀ c arity q t, source.constType c arity t q →
      ∃ ci, E.find? (n.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = arity ∧
        ci.toConstantVal.levelParams.Nodup ∧
        ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id t)
    (r : ConLeche.Name → ConLeche.Name) (hr : ∀ c, r (n0.constant c) = n.constant c) :
    InstRenamedLookups r E0 E := by
  intro key ci hfind
  obtain ⟨c, arity, q, t, hkey, hct, nd0, len0, ty0, hlpb, -⟩ := view key ci hfind
  obtain ⟨ci', hfind', len', nd', ty'⟩ := lookup c arity q t hct
  subst hkey
  rw [hr c]
  refine ⟨ci', hfind', by rw [len', len0], ?_⟩
  intro us hus
  have hl0 : us.length = ci.toConstantVal.levelParams.length := hus
  have hl' : us.length = ci'.toConstantVal.levelParams.length := by rw [len', ← len0]; exact hus
  have e0 : ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us =
      termI n0 us t := by
    rw [ty0]
    exact instantiate_term n0 _ us nd0 hl0 t (by rw [len0]; exact hlpb)
  have e' : ci'.toConstantVal.type.instantiateLevelParams ci'.toConstantVal.levelParams us =
      termI n us t := by
    rw [ty']
    exact instantiate_term n _ us nd' hl' t (by rw [len']; exact hlpb)
  rw [e0, e', rename_termI r n0 n hr us t]

theorem instRenamedLookups_of_agreement {source : Environment} {n0 n : Names}
    {E0 E : ConLeche.Env} (view : SourceView source n0 E0) (agree : EnvironmentAgreement source n E)
    (r : ConLeche.Name → ConLeche.Name) (hr : ∀ c, r (n0.constant c) = n.constant c) :
    InstRenamedLookups r E0 E :=
  instRenamedLookups_of_typeLookup view agree.typeLookup r hr

end VLean.FamilySoundness.NestedSourceView
