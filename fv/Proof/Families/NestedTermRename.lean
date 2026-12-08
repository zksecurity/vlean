import Proof.Families.NestedTermInference
import Proof.Families.NestedRelaxedRename

/-!
# Renaming a finite inference derivation

`termInfer_rename` carries a `TermInfer` derivation along a constant renaming `c` between two
environments, given

* the renamed lookups (`InstRenamedLookups c env env'`);
* the comparison transport (`CmpRenamed`);
* the target's normalization certificate for each normalization the derivation uses (`hn`, a
  conditional premise: for every source normalization, its renamed form is a normalization at the
  target; `headNormal_rename` proves it from renamed kinds and no `Nat` operation);
* for the literal leaves, the positive target basis, only when used: `Nat` (resp. `String`) literal
  support at the target and the renaming fixing `Nat` (resp. `String`).

For a canonical raw source, whose slots are positional indices, the literal leaves do not occur: the
final bridge builds the target's literal leaves directly. The literal premises here serve sources
that already name the basis.

`crAll` is the constant resolution of a `TermInfer` term, including `let` and the literal basis
support (the old `crNf` rejects literals and `let`).
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTermRename
open VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTermInference
open VLean.FamilySoundness.NestedHeadReduction (HeadNormal HeadSteps)
open VLean.TermAdmission.PublicRename (renameExpr renameExpr_instantiate1)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id
  KindRenamedLookups AvoidsNatOps walkWhnfK_rename)
open VLean.FamilySoundness.NestedGeneratorRename (renameExpr_abstract1)
open VLean.FamilySoundness.NestedRelaxedRename (CmpRenamed)
open ConLeche

/-! ## Normalizations rename -/

/-- A normalization is carried by a renaming that keeps inert kinds and avoids the `Nat`
operations. -/
theorem headNormal_rename {c : ConLeche.Name → ConLeche.Name} {env env' : Env}
    (hk : KindRenamedLookups c env env') (ha : AvoidsNatOps c env) {e nf : ConLeche.Expr}
    (h : HeadNormal env e nf) : HeadNormal env' (renameExpr c id e) (renameExpr c id nf) :=
  ⟨h.1.renamed c, walkWhnfK_rename hk ha h.2⟩

/-- The conditional interface `termInfer_rename` consumes: every source normalization is a target
one. -/
def NormRenamed (c : ConLeche.Name → ConLeche.Name) (env env' : Env) : Prop :=
  ∀ e nf, HeadNormal env e nf → HeadNormal env' (renameExpr c id e) (renameExpr c id nf)

theorem normRenamed_of_kinds {c : ConLeche.Name → ConLeche.Name} {env env' : Env}
    (hk : KindRenamedLookups c env env') (ha : AvoidsNatOps c env) : NormRenamed c env env' :=
  fun _ _ h => headNormal_rename hk ha h

/-- The positive literal basis, when used. -/
structure LiteralBasis (c : ConLeche.Name → ConLeche.Name) (env env' : Env) : Prop where
  nat : natLitStored env = true → natLitStored env' = true ∧ c natName = natName
  str : strLitStored env = true → strLitStored env' = true ∧ c stringName = stringName

/-! ## The derivation renames -/

theorem termInfer_rename {c : ConLeche.Name → ConLeche.Name} {cmp cmp' : Cmp} {env env' : Env}
    (hl : InstRenamedLookups c env env') (hc : CmpRenamed c cmp env cmp' env')
    (hn : NormRenamed c env env') (lit : LiteralBasis c env env')
    {d : Nat} {e ty : ConLeche.Expr} (h : TermInfer cmp env d e ty) :
    TermInfer cmp' env' d (renameExpr c id e) (renameExpr c id ty) := by
  induction h with
  | sort d u =>
    simpa [renameExpr, renameLevel_id] using TermInfer.sort (cmp := cmp') (env := env') d u
  | fvar d i ty scope => exact TermInfer.fvar d i (renameExpr c id ty) scope
  | const d n us ci stored arity =>
    obtain ⟨ci', found', hlen, hinst⟩ := hl n ci stored
    have := TermInfer.const (cmp := cmp') (env := env') d (c n) us ci' found' (by rw [hlen]; exact arity)
    rw [hinst us arity] at this
    simpa [renameExpr, renameLevels_id] using this
  | natLit d n stored =>
    obtain ⟨st', cn⟩ := lit.nat stored
    have := TermInfer.natLit (cmp := cmp') (env := env') d n st'
    simpa [renameExpr, cn] using this
  | strLit d s stored =>
    obtain ⟨st', cs⟩ := lit.str stored
    have := TermInfer.strLit (cmp := cmp') (env := env') d s st'
    simpa [renameExpr, cs] using this
  | app d f a tf dom body ta fn norm arg agree ihf iha =>
    have norm' : HeadNormal env' (renameExpr c id tf)
        (.forallE (renameExpr c id dom) (renameExpr c id body)) := by
      simpa [renameExpr] using hn _ _ norm
    have := TermInfer.app (cmp := cmp') (env := env') d _ _ _ _ _ _ ihf norm' iha (hc d ta dom agree)
    simpa [renameExpr, renameExpr_instantiate1] using this
  | pi d dom body td tr u v domain dn range rn ihd ihr =>
    have dn' : HeadNormal env' (renameExpr c id td) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using hn _ _ dn
    have rn' : HeadNormal env' (renameExpr c id tr) (.sort v) := by
      simpa [renameExpr, renameLevel_id] using hn _ _ rn
    have ihr' : TermInfer cmp' env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (renameExpr c id tr) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := TermInfer.pi (cmp := cmp') (env := env') d _ _ _ _ u v ihd dn' ihr' rn'
    simpa [renameExpr, renameLevel_id] using this
  | lam d dom body td ty u domain dn range ihd ihr =>
    have dn' : HeadNormal env' (renameExpr c id td) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using hn _ _ dn
    have ihr' : TermInfer cmp' env' (d + 1)
        ((renameExpr c id body).instantiate1 (.fvar d (renameExpr c id dom))) (renameExpr c id ty) := by
      simpa [renameExpr, renameExpr_instantiate1] using ihr
    have := TermInfer.lam (cmp := cmp') (env := env') d _ _ _ _ u ihd dn' ihr'
    simpa [renameExpr, renameExpr_abstract1] using this
  | letE d ty v b tty tv bty u annot tn value agree body iha ihv ihb =>
    have tn' : HeadNormal env' (renameExpr c id tty) (.sort u) := by
      simpa [renameExpr, renameLevel_id] using hn _ _ tn
    have ihb' : TermInfer cmp' env' d ((renameExpr c id b).instantiate1 (renameExpr c id v))
        (renameExpr c id bty) := by
      simpa [renameExpr_instantiate1] using ihb
    have := TermInfer.letE (cmp := cmp') (env := env') d _ _ _ _ _ _ u iha tn' ihv
      (hc d tv ty agree) ihb'
    simpa [renameExpr] using this

/-! ## Constant resolution of a finite derivation -/

/-- Resolution of the constants of a `TermInfer` term: free-variable annotations ignored, `let`
allowed, a literal needing its basis support. -/
def crAll (env : Env) : ConLeche.Expr → Bool
  | .bvar _ | .sort _ | .fvar _ _ => true
  | .const n _ => (env.find? n).isSome
  | .lit (.natVal _) => natLitStored env
  | .lit (.strVal _) => strLitStored env
  | .app f a => crAll env f && crAll env a
  | .lam ty b | .forallE ty b => crAll env ty && crAll env b
  | .letE ty v b => crAll env ty && crAll env v && crAll env b
  | .proj .. => false

theorem crAll_of_instantiate1 {env : Env} {v : ConLeche.Expr} :
    ∀ (e : ConLeche.Expr) (k : Nat), crAll env (e.instantiate1 v k) = true → crAll env e = true := by
  intro e
  induction e with
  | bvar i => intro k h; rfl
  | sort u => intro k h; rfl
  | fvar i t => intro k h; rfl
  | const c us => intro k h; simpa [ConLeche.Expr.instantiate1, crAll] using h
  | lit l => intro k h; simpa [ConLeche.Expr.instantiate1] using h
  | app f a ihf iha =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crAll, Bool.and_eq_true] at h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crAll, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crAll, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v' b iht ihv ihb =>
    intro k h
    simp only [ConLeche.Expr.instantiate1, crAll, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s i e ih =>
    intro k h
    simp [ConLeche.Expr.instantiate1, crAll] at h

theorem termInfer_crAll {cmp : Cmp} {env : Env} {d : Nat} {e ty : ConLeche.Expr}
    (h : TermInfer cmp env d e ty) : crAll env e = true := by
  induction h with
  | sort d u => rfl
  | fvar d i ty scope => rfl
  | const d n us ci stored arity => simp [crAll, stored]
  | natLit d n stored => simpa [crAll] using stored
  | strLit d s stored => simpa [crAll] using stored
  | app d f a tf dom body ta _ _ _ _ ihf iha => simp [crAll, ihf, iha]
  | pi d dom body td tr u v _ _ _ _ ihd ihr =>
    simp [crAll, ihd, crAll_of_instantiate1 _ _ ihr]
  | lam d dom body td ty u _ _ _ ihd ihr =>
    simp [crAll, ihd, crAll_of_instantiate1 _ _ ihr]
  | letE d ty v b tty tv bty u _ _ _ _ _ iha ihv ihb =>
    simp [crAll, iha, ihv, crAll_of_instantiate1 _ _ ihb]

theorem constsResolve_of_crAll {env : Env} :
    ∀ (e : ConLeche.Expr), crAll env e = true → e.hasFvar = false → e.constsResolve env = true := by
  intro e
  induction e <;> intro h hf
  case lit l =>
    cases l with
    | natVal n => simpa [crAll, ConLeche.Expr.constsResolve, natLitStored] using h
    | strVal s => simpa [crAll, ConLeche.Expr.constsResolve, strLitStored, natLitStored] using h
  all_goals simp_all [crAll, ConLeche.Expr.hasFvar, ConLeche.Expr.constsResolve]

/-- **A closed finite derivation's term has all its constants resolved**, literals and `let`
included. -/
theorem constsResolve_of_termInfer {cmp : Cmp} {env : Env} {e ty : ConLeche.Expr}
    (h : TermInfer cmp env 0 e ty) (hf : e.hasFvar = false) : e.constsResolve env = true :=
  constsResolve_of_crAll e (termInfer_crAll h) hf

end VLean.FamilySoundness.NestedTermRename
