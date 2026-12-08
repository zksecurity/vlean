import Proof.Families.NestedDatumIndependence
import Proof.Families.NestedPublicGenerator
import Proof.Families.NestedLiteralMatching
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Inductives.NestCallSyn
import Proof.Families.NestedLiteralRules

/-!
# Public rows and the datum agreement they give

A ROW of the positivity table is a recorded constructor normal form
(`NestCtorNf`) at a class's key whose telescope is, after erasing
free-variable annotations, the class's literal specialization (`RowOf`).
Rows are a finite public condition; this module does not derive them from
the walk (that is the walk's provenance, supplied separately).

`familyRelB` is a finite gate on the public generator input: for two classes
of one outside family (or one class with itself), each constructor's two
literal specializations agree, unopened and erased, at every recursive field
on the field's telescope, its leaf head, its argument count and the leaf
arguments past the CALLEE class's parameters (`teleRelB`). Ordinary fields
are unconstrained.

`datumAgree_of_row`: at a certified generator (`tyN = tyD`), ANY row of ANY
class of the family, used as the datum, is related to the class's own
constructor (`DatumAgree`), at every opening depth and for every annotation
of the opened variables. Depth and annotation independence are proved, not
assumed: the relation is stated on unopened erased terms and is preserved by
instantiation with free variables.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicRows
open ConLeche
open VLean.Families.NestedGeneratedRule (ER er_mkAppN er_abstract1 er_closeLams er_of_closed)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicGenerator

/-! ## Erasure and instantiation -/

theorem er_instantiate1 (v : ConLeche.Expr) :
    ∀ (e : ConLeche.Expr) (d : Nat), ER (e.instantiate1 v d) = (ER e).instantiate1 (ER v) d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    by_cases h1 : i = d
    · simp [ER, h1, ConLeche.Expr.instantiate1, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars]
    · by_cases h2 : i > d <;>
        simp [ER, h1, h2, ConLeche.Expr.instantiate1, ConLeche.Expr.eraseFVarTys,
          ConLeche.Expr.replaceFVars]
  | fvar i t => intro d; simp [ER, ConLeche.Expr.instantiate1, ConLeche.Expr.eraseFVarTys,
      ConLeche.Expr.replaceFVars]
  | sort u => intro d; rfl
  | const m us => intro d; rfl
  | lit l => intro d; rfl
  | app f a ihf iha =>
    intro d
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.instantiate1] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    intro d
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.instantiate1] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    intro d
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.instantiate1] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v' b iht ihv ihb =>
    intro d
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.instantiate1] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj sn i e ih =>
    intro d
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.instantiate1] at ih ⊢
    rw [ih]

theorem er_fvar (i : Nat) (A : ConLeche.Expr) : ER (.fvar i A) = .fvar i (.sort .zero) := by
  simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars]

theorem er_forallE (A B : ConLeche.Expr) : ER (.forallE A B) = .forallE (ER A) (ER B) := by
  simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars]

theorem er_app (f a : ConLeche.Expr) : ER (.app f a) = .app (ER f) (ER a) := by
  simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars]

/-- Not an application. -/
def NotApp : ConLeche.Expr → Prop
  | .app _ _ => False
  | _ => True

theorem er_notApp : ∀ {e : ConLeche.Expr}, NotApp e → NotApp (ER e)
  | .app _ _, h => h.elim
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, _ => by simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, NotApp]
  | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ => by
    simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, NotApp]

theorem er_getAppFn : ∀ (e : ConLeche.Expr), ER e.getAppFn = (ER e).getAppFn
  | .app f a => by rw [er_app]; simp only [ConLeche.Expr.getAppFn]; exact er_getAppFn f
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ => by
    simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.getAppFn]

theorem er_getAppArgs : ∀ (e : ConLeche.Expr), (ER e).getAppArgs = e.getAppArgs.map ER
  | .app f a => by
    rw [er_app]; simp only [ConLeche.Expr.getAppArgs, List.map_append, List.map_cons, List.map_nil]
    rw [er_getAppArgs f]
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ => by
    simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars, ConLeche.Expr.getAppArgs]

theorem notApp_instantiate1 {v : ConLeche.Expr} (hv : NotApp v) :
    ∀ {e : ConLeche.Expr} (d : Nat), NotApp e → NotApp (e.instantiate1 v d)
  | .app _ _, _, h => h.elim
  | .bvar i, d, _ => by
    simp only [ConLeche.Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .fvar _ _, _, _ => trivial
  | .lam _ _, _, _ | .forallE _ _, _, _ | .letE _ _ _, _, _ | .proj _ _ _, _, _ => trivial

theorem getAppFn_instantiate1 {v : ConLeche.Expr} (hv : NotApp v) :
    ∀ (e : ConLeche.Expr) (d : Nat), (e.instantiate1 v d).getAppFn = e.getAppFn.instantiate1 v d
  | .app f a, d => by
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.getAppFn]
    exact getAppFn_instantiate1 hv f d
  | .bvar i, d => by
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.getAppFn]
    split
    · cases v <;> simp_all [NotApp, ConLeche.Expr.getAppFn]
    · split <;> rfl
  | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ => rfl

theorem getAppArgs_instantiate1 {v : ConLeche.Expr} (hv : NotApp v) :
    ∀ (e : ConLeche.Expr) (d : Nat),
      (e.instantiate1 v d).getAppArgs = e.getAppArgs.map (·.instantiate1 v d)
  | .app f a, d => by
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.getAppArgs, List.map_append,
      List.map_cons, List.map_nil]
    rw [getAppArgs_instantiate1 hv f d]
  | .bvar i, d => by
    simp only [ConLeche.Expr.instantiate1, ConLeche.Expr.getAppArgs, List.map_nil]
    split
    · cases v <;> simp_all [NotApp, ConLeche.Expr.getAppArgs]
    · split <;> rfl
  | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ => rfl

/-! ## The relation on unopened, erased telescopes -/

/-- A recursive field's type against another: the first `k` binders' domains
equal, then leaves with the same head, the same argument count, and the same
arguments past the callee class's `n` parameters. -/
def fieldRelB (n : Nat) : Nat → ConLeche.Expr → ConLeche.Expr → Bool
  | 0, a, b => a.getAppFn == b.getAppFn && a.getAppArgs.length == b.getAppArgs.length &&
      a.getAppArgs.drop n == b.getAppArgs.drop n
  | k + 1, .forallE A B, .forallE A' B' => A == A' && fieldRelB n k B B'
  | _ + 1, _, _ => false

/-- A constructor telescope against another, field by field: an ordinary
field (`none`) unconstrained, a recursive field `some (n, k)` by `fieldRelB`. -/
def teleRelB : List (Option (Nat × Nat)) → ConLeche.Expr → ConLeche.Expr → Bool
  | [], _, _ => true
  | s :: ss, .forallE A B, .forallE A' B' =>
    (match s with
     | none => true
     | some (n, k) => fieldRelB n k A A') && teleRelB ss B B'
  | _ :: _, _, _ => false

theorem fieldRelB_instantiate1 {v : ConLeche.Expr} (hv : NotApp v) (n : Nat) :
    ∀ (k : Nat) (a b : ConLeche.Expr) (d : Nat), fieldRelB n k a b = true →
      fieldRelB n k (a.instantiate1 v d) (b.instantiate1 v d) = true
  | 0, a, b, d, h => by
    simp only [fieldRelB, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [getAppFn_instantiate1 hv, getAppFn_instantiate1 hv, getAppArgs_instantiate1 hv,
      getAppArgs_instantiate1 hv, h1]
    simp only [List.length_map, h2, ← List.map_drop, h3, and_self]
  | k + 1, .forallE A B, .forallE A' B', d, h => by
    simp only [fieldRelB, Bool.and_eq_true, beq_iff_eq] at h
    simp only [ConLeche.Expr.instantiate1, fieldRelB, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [h.1], fieldRelB_instantiate1 hv n k B B' (d + 1) h.2⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [fieldRelB] at h
  | _ + 1, .forallE _ _, .bvar _, _, h | _ + 1, .forallE _ _, .fvar _ _, _, h
  | _ + 1, .forallE _ _, .sort _, _, h | _ + 1, .forallE _ _, .const _ _, _, h
  | _ + 1, .forallE _ _, .app _ _, _, h | _ + 1, .forallE _ _, .lam _ _, _, h
  | _ + 1, .forallE _ _, .letE _ _ _, _, h | _ + 1, .forallE _ _, .lit _, _, h
  | _ + 1, .forallE _ _, .proj _ _ _, _, h => by simp [fieldRelB] at h

theorem teleRelB_instantiate1 {v : ConLeche.Expr} (hv : NotApp v) :
    ∀ (ss : List (Option (Nat × Nat))) (a b : ConLeche.Expr) (d : Nat), teleRelB ss a b = true →
      teleRelB ss (a.instantiate1 v d) (b.instantiate1 v d) = true
  | [], _, _, _, _ => rfl
  | s :: ss, .forallE A B, .forallE A' B', d, h => by
    simp only [teleRelB, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.instantiate1, teleRelB, Bool.and_eq_true]
    refine ⟨?_, teleRelB_instantiate1 hv ss B B' (d + 1) h.2⟩
    cases s with
    | none => rfl
    | some nk => exact fieldRelB_instantiate1 hv nk.1 nk.2 A A' d h.1
  | _ :: _, .bvar _, _, _, h | _ :: _, .fvar _ _, _, _, h | _ :: _, .sort _, _, _, h
  | _ :: _, .const _ _, _, _, h | _ :: _, .app _ _, _, _, h | _ :: _, .lam _ _, _, _, h
  | _ :: _, .letE _ _ _, _, _, h | _ :: _, .lit _, _, _, h | _ :: _, .proj _ _ _, _, _, h => by
    simp [teleRelB] at h
  | _ :: _, .forallE _ _, .bvar _, _, h | _ :: _, .forallE _ _, .fvar _ _, _, h
  | _ :: _, .forallE _ _, .sort _, _, h | _ :: _, .forallE _ _, .const _ _, _, h
  | _ :: _, .forallE _ _, .app _ _, _, h | _ :: _, .forallE _ _, .lam _ _, _, h
  | _ :: _, .forallE _ _, .letE _ _ _, _, h | _ :: _, .forallE _ _, .lit _, _, h
  | _ :: _, .forallE _ _, .proj _ _ _, _, h => by simp [teleRelB] at h

/-! ## Openings related up to erasure, at any depth -/

/-- An opened telescope with its leaf's arguments past `n`, up to erasure. -/
def erOpen (n : Nat) (q : List ConLeche.Expr × ConLeche.Expr) :
    List ConLeche.Expr × List ConLeche.Expr × List ConLeche.Expr :=
  (q.1.map ER, q.1.map fun v => ER v.fvarTypeD, (q.2.getAppArgs.drop n).map ER)

theorem notApp_fvar (i : Nat) (A : ConLeche.Expr) : NotApp (.fvar i A) := trivial

theorem openPis_rel (n : Nat) : ∀ (k : Nat) (w w' : ConLeche.Expr) (e : Nat),
    fieldRelB n k (ER w) (ER w') = true →
    (openPisAtFvars k w e).map (erOpen n) = (openPisAtFvars k w' e).map (erOpen n)
  | 0, w, w', e, h => by
    simp only [fieldRelB, Bool.and_eq_true, beq_iff_eq] at h
    simp only [openPisAtFvars, Option.map_some, erOpen, List.map_nil, Option.some.injEq,
      Prod.mk.injEq, true_and]
    have h2 := h.2
    rw [er_getAppArgs, er_getAppArgs] at h2
    simpa [List.map_drop] using h2
  | k + 1, w, w', e, h => by
    cases w <;> cases w' <;> simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      fieldRelB] at h
    rename_i A B A' B'
    have hA : ER A = ER A' := h.1
    have hB : fieldRelB n k (ER B) (ER B') = true := h.2
    have hi : fieldRelB n k (ER (B.instantiate1 (.fvar e A))) (ER (B'.instantiate1 (.fvar e A'))) =
        true := by
      rw [er_instantiate1, er_instantiate1, er_fvar, er_fvar]
      exact fieldRelB_instantiate1 (notApp_fvar _ _) n k _ _ 0 hB
    have ih := openPis_rel n k _ _ (e + 1) hi
    simp only [openPisAtFvars]
    cases h1 : openPisAtFvars k (B.instantiate1 (.fvar e A)) (e + 1) <;>
      cases h2 : openPisAtFvars k (B'.instantiate1 (.fvar e A')) (e + 1) <;>
      rw [h1, h2] at ih <;> simp at ih
    all_goals first
      | rfl
      | (simp only [Option.map_some, erOpen, List.map_cons, Option.some.injEq,
          Prod.mk.injEq] at ih ⊢
         rw [er_fvar, er_fvar]
         exact ⟨by rw [ih.1], congr (congrArg List.cons hA) ih.2.1, ih.2.2⟩)

theorem ihParts_map (g : ClassGen) (t tele : Nat) (w : ConLeche.Expr) (e : Nat) :
    (g.ihParts t tele w e).map erIh =
      (openPisAtFvars tele w e).map (erOpen (g.cls.getD t default).nPc) := by
  unfold ClassGen.ihParts
  cases openPisAtFvars tele w e <;> rfl

theorem targetPiDomsWith_length : ∀ (fvs : List ConLeche.Expr) (T : ConLeche.Expr) (ws : List ConLeche.Expr),
    targetPiDomsWith fvs T = some ws → ws.length = fvs.length
  | [], _, ws, h => by simp [targetPiDomsWith] at h; simp [← h]
  | x :: xs, .forallE d b, ws, h => by
    simp only [targetPiDomsWith] at h
    cases h1 : targetPiDomsWith xs (b.instantiate1 x) <;> rw [h1] at h <;> simp at h
    rw [← h]; simp [targetPiDomsWith_length xs _ _ h1]
  | _ :: _, .bvar _, _, h | _ :: _, .fvar _ _, _, h | _ :: _, .sort _, _, h
  | _ :: _, .const _ _, _, h | _ :: _, .app _ _, _, h | _ :: _, .lam _ _, _, h
  | _ :: _, .letE _ _ _, _, h | _ :: _, .lit _, _, h | _ :: _, .proj _ _ _, _, h => by
    simp [targetPiDomsWith] at h

theorem openPis_fvars : ∀ (k : Nat) (T : ConLeche.Expr) (d : Nat) (fvs : List ConLeche.Expr) (r : ConLeche.Expr),
    openPisAtFvars k T d = some (fvs, r) → fvs.length = k ∧ ∀ v ∈ fvs, ∃ i A, v = .fvar i A
  | 0, T, d, fvs, r, h => by
    simp [openPisAtFvars] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | k + 1, .forallE A B, d, fvs, r, h => by
    simp only [openPisAtFvars] at h
    cases h1 : openPisAtFvars k (B.instantiate1 (.fvar d A)) (d + 1) <;> rw [h1] at h <;>
      simp at h
    rename_i q
    obtain ⟨hl, hv⟩ := openPis_fvars k _ _ q.1 q.2 h1
    rw [← h.1]
    refine ⟨by simp [hl], fun v hv' => ?_⟩
    simp only [List.mem_cons] at hv'
    rcases hv' with rfl | hv'
    · exact ⟨d, A, rfl⟩
    · exact hv v hv'
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

/-- Related telescopes read related fields at any free variables. -/
theorem piDoms_rel : ∀ (ss : List (Option (Nat × Nat))) (fvs : List ConLeche.Expr) (T T' : ConLeche.Expr),
    (∀ v ∈ fvs, ∃ i A, v = .fvar i A) → fvs.length = ss.length →
    teleRelB ss (ER T) (ER T') = true →
    (targetPiDomsWith fvs T).isSome = (targetPiDomsWith fvs T').isSome ∧
    ∀ ws ws', targetPiDomsWith fvs T = some ws → targetPiDomsWith fvs T' = some ws' →
      ∀ (i n k : Nat), ss[i]? = some (some (n, k)) →
        fieldRelB n k (ER (ws.getD i default)) (ER (ws'.getD i default)) = true
  | [], [], _, _, _, _, _ => by simp [targetPiDomsWith]
  | s :: ss, x :: xs, T, T', hv, hl, h => by
    cases T <;> cases T' <;> simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      teleRelB] at h
    rename_i A B A' B'
    obtain ⟨i0, A0, rfl⟩ := hv x List.mem_cons_self
    have hB : teleRelB ss (ER B) (ER B') = true := h.2
    have hi : teleRelB ss (ER (B.instantiate1 (.fvar i0 A0))) (ER (B'.instantiate1 (.fvar i0 A0))) =
        true := by
      rw [er_instantiate1, er_instantiate1, er_fvar]
      exact teleRelB_instantiate1 (notApp_fvar _ _) ss _ _ 0 hB
    obtain ⟨ihs, ihw⟩ := piDoms_rel ss xs _ _ (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
      (by simpa using hl) hi
    simp only [targetPiDomsWith]
    refine ⟨by cases h1 : targetPiDomsWith xs (B.instantiate1 (.fvar i0 A0)) <;>
      cases h2 : targetPiDomsWith xs (B'.instantiate1 (.fvar i0 A0)) <;>
      rw [h1, h2] at ihs <;> simp_all, ?_⟩
    intro ws ws' hw hw' i n k hs
    cases h1 : targetPiDomsWith xs (B.instantiate1 (.fvar i0 A0)) <;>
      cases h2 : targetPiDomsWith xs (B'.instantiate1 (.fvar i0 A0)) <;>
      rw [h1] at hw <;> rw [h2] at hw' <;> simp at hw hw'
    rename_i q q'
    subst hw; subst hw'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      have := h.1
      simpa [ER, ConLeche.Expr.eraseFVarTys] using this
    | succ i =>
      simpa using ihw q q' h1 h2 i n k (by simpa using hs)
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-! ## Rows and the datum agreement -/

/-- The recursive fields' readings a constructor's telescope is compared at:
per field, nothing for an ordinary field, the callee class's parameter count and
the field's telescope length for a recursive one. -/
def specsOf (g : ClassGen) (x : ClassCtor) : List (Option (Nat × Nat)) :=
  (List.range x.nF).map fun i => match x.kinds.getD i .ordinary with
    | .ordinary => none
    | .recursive t tele => some ((g.cls.getD t default).nPc, tele)

/-- **The datum agreement from the unopened, erased relation**: any walked
telescope related to the constructor's own is an equivalent datum, at every
opening depth and every annotation of the opened variables. -/
theorem datumAgree_of_teleRel {g : ClassGen} {x : ClassCtor} {N : ConLeche.Expr}
    (h : teleRelB (specsOf g x) (ER x.tyN) (ER N) = true) :
    DatumAgree g x { x with tyN := N } := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro d fvs res hop
  obtain ⟨hlen, hfv⟩ := openPis_fvars _ _ _ _ _ hop
  have hss : fvs.length = (specsOf g x).length := by simp [specsOf, hlen]
  obtain ⟨hsome, hrel⟩ := piDoms_rel (specsOf g x) fvs _ _ hfv hss h
  refine ⟨hsome, ?_⟩
  intro ws ws' hw hw' i t tele hk e
  rw [ihParts_map, ihParts_map]
  by_cases hi : i < x.nF
  · have hs : (specsOf g x)[i]? = some (some ((g.cls.getD t default).nPc, tele)) := by
      simp only [specsOf, List.getElem?_map, List.getElem?_range hi, Option.map_some, hk]
    exact openPis_rel _ _ _ _ e (hrel ws ws' hw hw' i _ _ hs)
  · have h1 := targetPiDomsWith_length _ _ _ hw
    have h2 := targetPiDomsWith_length _ _ _ hw'
    have e1 : ws.getD i default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have e2 : ws'.getD i default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [e1, e2]

/-! ## The node agreement runs, from syntax and named match results -/

/-- `targetK53` accepts from its syntactic comparisons and the class match. -/
theorem targetK53_ok {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {Mc : TargetMajor}
    {tele : List ConLeche.Expr} {leaf f : ConLeche.Expr} {teleW : List ConLeche.Expr} {leafW : ConLeche.Expr}
    {I : Name} {us' us : List ConLeche.Level}
    (hstrip : f.stripPis tele.length = some (teleW, leafW))
    (htele : teleW.map ConLeche.Expr.eraseFVarTys = tele.map ConLeche.Expr.eraseFVarTys)
    (hheadW : leafW.getAppFn = .const I us') (hhead : leaf.getAppFn = .const I us)
    (hlen : leafW.getAppArgs.length = leaf.getAppArgs.length)
    (hidx : (leafW.getAppArgs.drop Mc.nPc).map ConLeche.Expr.eraseFVarTys =
      (leaf.getAppArgs.drop Mc.nPc).map ConLeche.Expr.eraseFVarTys)
    (hocc : (ConLeche.Expr.mkAppN (.const I us') (leafW.getAppArgs.take Mc.nPc)).nestOcc
      p.memberNames 0 0 = true)
    (hmatch : targetClassMatch (pureOps .verified) env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
      (leafW.getAppArgs.take Mc.nPc) = .ok true) :
    targetK53 (pureOps .verified) env p formerTys Mc tele leaf f = .ok true := by
  unfold targetK53
  simp only [hstrip, htele, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hheadW, hhead,
    beq_self_eq_true, hlen, hidx, hocc, Bool.and_true]
  exact hmatch

theorem classNodesAgree_ok {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {Mc : TargetMajor} {tele : List ConLeche.Expr} {leaf : ConLeche.Expr} {fvs : List ConLeche.Expr}
    {i : Nat} {ctor : Name} :
    ∀ (E : List NestCtorNf), (∀ e ∈ E, ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
      targetK53 (pureOps .verified) env p formerTys Mc tele leaf f = .ok true) →
    classNodesAgree (pureOps .verified) env p formerTys Mc tele leaf fvs i ctor E = .ok ()
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨f, hf, hk⟩ := h e List.mem_cons_self
    have ih := classNodesAgree_ok (ctor := ctor) es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    simp only [classNodesAgree, hf, hk]
    simpa [bind, Except.bind, pure, Except.pure] using ih

theorem classFieldsAgree_ok {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {Ms : List TargetMajor} {fvs : List ConLeche.Expr} {ctor : Name} {E : List NestCtorNf} :
    ∀ (ks : List ClassField) (i : Nat),
    (∀ (j t tele : Nat), ks[j]? = some (.recursive t tele) → ∃ teleB leaf,
      (fvs.getD (i + j) default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
      classLeafAt (Ms.getD t default) leaf = true ∧
      classNodesAgree (pureOps .verified) env p formerTys (Ms.getD t default) teleB leaf fvs (i + j)
        ctor E = .ok ()) →
    classFieldsAgree (pureOps .verified) env p formerTys Ms fvs ctor E i ks = .ok ()
  | [], _, _ => rfl
  | .ordinary :: ks, i, h => by
    simp only [classFieldsAgree]
    exact classFieldsAgree_ok ks (i + 1) (fun j t tele hj => by
      obtain ⟨a, b, h1, h2, h3⟩ := h (j + 1) t tele (by simpa using hj)
      exact ⟨a, b, by rw [show i + 1 + j = i + (j + 1) by omega]; exact h1, h2,
        by rw [show i + 1 + j = i + (j + 1) by omega]; exact h3⟩)
  | .recursive t tele :: ks, i, h => by
    obtain ⟨teleB, leaf, h1, h2, h3⟩ := h 0 t tele rfl
    have ih := classFieldsAgree_ok ks (i + 1) (fun j t' tele' hj => by
      obtain ⟨a, b, h1, h2, h3⟩ := h (j + 1) t' tele' (by simpa using hj)
      exact ⟨a, b, by rw [show i + 1 + j = i + (j + 1) by omega]; exact h1, h2,
        by rw [show i + 1 + j = i + (j + 1) by omega]; exact h3⟩)
    simp only [Nat.add_zero] at h1 h3
    simp only [classFieldsAgree, h1, unwrapOr, h2, h3, ih, bind, Except.bind, pure, Except.pure,
      ite_true]

/-! ## Openings, erased and canonical -/

/-- The canonical erased variables an opening at depth `d` of `k` binders erases to. -/
def cfvs (d k : Nat) : List ConLeche.Expr := (List.range k).map fun j => .fvar (d + j) (.sort .zero)

theorem cfvs_succ (d k : Nat) : cfvs d (k + 1) = .fvar d (.sort .zero) :: cfvs (d + 1) k := by
  simp only [cfvs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem open_piDoms : ∀ (k : Nat) (T : ConLeche.Expr) (d : Nat) (fvs : List ConLeche.Expr) (r : ConLeche.Expr),
    openPisAtFvars k T d = some (fvs, r) →
    targetPiDomsWith fvs T = some (fvs.map ConLeche.Expr.fvarTypeD) ∧ fvs.map ER = cfvs d k
  | 0, T, d, fvs, r, h => by
    simp [openPisAtFvars] at h
    obtain ⟨rfl, -⟩ := h
    simp [targetPiDomsWith, cfvs]
  | k + 1, .forallE A B, d, fvs, r, h => by
    simp only [openPisAtFvars] at h
    cases h1 : openPisAtFvars k (B.instantiate1 (.fvar d A)) (d + 1) <;> rw [h1] at h <;>
      simp at h
    rename_i q
    obtain ⟨hq, hc⟩ := open_piDoms k _ _ q.1 q.2 h1
    rw [← h.1]
    simp only [targetPiDomsWith, hq, Option.map_eq_map, Option.map_some, List.map_cons,
      ConLeche.Expr.fvarTypeD, er_fvar, hc, cfvs_succ, and_self]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by simp [openPisAtFvars] at h

theorem er_targetPiDomsWith : ∀ (fvs : List ConLeche.Expr) (T : ConLeche.Expr),
    (targetPiDomsWith fvs T).map (List.map ER) = targetPiDomsWith (fvs.map ER) (ER T)
  | [], T => by simp [targetPiDomsWith]
  | x :: xs, T => by
    cases T <;> simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      targetPiDomsWith]
    rename_i A B
    have ih := er_targetPiDomsWith xs (B.instantiate1 x)
    rw [er_instantiate1] at ih
    simp only [ER, ConLeche.Expr.eraseFVarTys] at ih
    rw [← ih]
    cases targetPiDomsWith xs (B.instantiate1 x) <;> simp <;> rfl

theorem er_stripPis : ∀ (k : Nat) (a : ConLeche.Expr),
    (a.stripPis k).map (fun q => (q.1.map ER, ER q.2)) = (ER a).stripPis k
  | 0, a => by simp [ConLeche.Expr.stripPis]
  | k + 1, a => by
    cases a <;> simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.stripPis]
    rename_i A B
    have ih := er_stripPis k B
    simp only [ER, ConLeche.Expr.eraseFVarTys] at ih
    rw [← ih]
    cases B.stripPis k <;> simp <;> rfl

theorem er_eq_const {e : ConLeche.Expr} {n : Name} {us : List ConLeche.Level}
    (h : ER e = .const n us) : e = .const n us := by
  cases e <;> simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at h ⊢
  exact h

theorem nestOcc_er (names : List Name) : ∀ (e : ConLeche.Expr),
    (ER e).nestOcc names 0 0 = e.nestOcc names 0 0 := by
  intro e
  induction e with
  | bvar i => rfl
  | fvar i t => simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.nestOcc]
  | sort u => rfl
  | const m us => rfl
  | lit l => rfl
  | app f a ihf iha =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.nestOcc] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.nestOcc] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.nestOcc] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v b iht ihv ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.nestOcc] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj sn i e ih =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars,
      ConLeche.Expr.nestOcc] at ih ⊢
    rw [ih]

/-- The facts a field relation gives about the two fields' telescopes and leaves. -/
theorem fieldRelB_strip (n : Nat) : ∀ (k : Nat) (a b : ConLeche.Expr), fieldRelB n k a b = true →
    ∃ bs l bs' l', a.stripPis k = some (bs, l) ∧ b.stripPis k = some (bs', l') ∧ bs = bs' ∧
      l.getAppFn = l'.getAppFn ∧ l.getAppArgs.length = l'.getAppArgs.length ∧
      l.getAppArgs.drop n = l'.getAppArgs.drop n
  | 0, a, b, h => by
    simp only [fieldRelB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨[], a, [], b, rfl, rfl, rfl, h.1.1, h.1.2, h.2⟩
  | k + 1, .forallE A B, .forallE A' B', h => by
    simp only [fieldRelB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨bs, l, bs', l', h1, h2, h3, h4, h5, h6⟩ := fieldRelB_strip n k B B' h.2
    exact ⟨A :: bs, l, A' :: bs', l', by simp [ConLeche.Expr.stripPis, h1],
      by simp [ConLeche.Expr.stripPis, h2], by rw [h.1, h3], h4, h5, h6⟩
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [fieldRelB] at h
  | _ + 1, .forallE _ _, .bvar _, h | _ + 1, .forallE _ _, .fvar _ _, h
  | _ + 1, .forallE _ _, .sort _, h | _ + 1, .forallE _ _, .const _ _, h
  | _ + 1, .forallE _ _, .app _ _, h | _ + 1, .forallE _ _, .lam _ _, h
  | _ + 1, .forallE _ _, .letE _ _ _, h | _ + 1, .forallE _ _, .lit _, h
  | _ + 1, .forallE _ _, .proj _ _ _, h => by simp [fieldRelB] at h

theorem stripPis_length : ∀ (k : Nat) (a : ConLeche.Expr) (bs : List ConLeche.Expr) (l : ConLeche.Expr),
    a.stripPis k = some (bs, l) → bs.length = k
  | 0, a, bs, l, h => by simp [ConLeche.Expr.stripPis] at h; simp [← h.1]
  | k + 1, a, bs, l, h => by
    cases a <;> simp [ConLeche.Expr.stripPis] at h
    rename_i A B
    obtain ⟨q, hq, rfl, rfl⟩ := h
    simp [stripPis_length k B q _ hq]

/-! ## Rows -/

/-- A field's leaf at the canonical erased opening of a constructor telescope `T`. -/
def canonLeaf (d nF : Nat) (T : ConLeche.Expr) (i tele : Nat) :
    Option (List ConLeche.Expr × ConLeche.Expr) := do
  let ws ← targetPiDomsWith (cfvs d nF) (ER T)
  (ws.getD i default).stripPis tele

/-- **A public row** of the table for class `c`'s constructor `x` (the public
generator's, `tyN = tyD`): a recorded normal form `e` of that constructor with
finite syntactic readings against `x`. The telescope relation is on unopened
erased terms; the kinds reading is `classFieldsOf` at the row's own opening; the
leaf reading is at the canonical erased opening. None of them runs the checker. -/
structure RowP (p : BlockShape) (g : ClassGen) (rd : ClassRead) (c : Nat) (x : ClassCtor)
    (e : NestCtorNf) : Prop where
  ctor : e.ctor = x.cv.name
  tele : teleRelB (specsOf g x) (ER x.tyD) (ER e.ty) = true
  kinds : ∀ s ihs, classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs) →
    ∃ fvs r, openPisAtFvars x.nF e.ty (p.nP + p.k) = some (fvs, r) ∧
      classFieldsOf (m := CheckM) p x.cv.name ihs 0 fvs = .ok x.kinds
  leaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true

/-- **Any row is an equivalent datum** of the public constructor. -/
theorem datumAgree_of_row {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat}
    {x : ClassCtor} {e : NestCtorNf} (hpub : x.tyN = x.tyD) (row : RowP p g rd c x e) :
    DatumAgree g x { x with tyN := e.ty } :=
  datumAgree_of_teleRel (by rw [hpub]; exact row.tele)

/-- The named class-match results K.53′ needs at the actual datum's opening:
each row's recursive field leaf, at its read levels and parameters, matches the
field's inductive-hypothesis class. A proof-side input, to be discharged by the
literal parameter comparison; not a checker-acceptance premise. -/
def MatchInput (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (Ms : List TargetMajor)
    (g : ClassGen) (x : ClassCtor) (fvs : List ConLeche.Expr) (E : List NestCtorNf) : Prop :=
  ∀ e ∈ E, ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∀ f teleW leafW us', ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f →
      f.stripPis tele = some (teleW, leafW) →
      leafW.getAppFn = .const (g.cls.getD t default).ind us' →
      targetClassMatch (pureOps .verified) env p formerTys (Ms.getD t default).pfvs
        (Ms.getD t default).lvls (Ms.getD t default).ds us'
        (leafW.getAppArgs.take (Ms.getD t default).nPc) = .ok true

theorem getD_map_er {L : List ConLeche.Expr} {j : Nat} (h : j < L.length) :
    (L.map ER).getD j default = ER (L.getD j default) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

/-- One row's recursive field at the datum's variables, read against the
public constructor: its telescope and leaf, erased, and its leaf head. -/
theorem row_field {p : BlockShape} {g : ClassGen} {rd : ClassRead} {c : Nat} {x : ClassCtor}
    {e : NestCtorNf} (row : RowP p g rd c x e) {fvs : List ConLeche.Expr}
    (hfv : ∀ v ∈ fvs, ∃ i A, v = .fvar i A) (hcan : fvs.map ER = cfvs (p.nP + p.k) x.nF)
    (hlen : fvs.length = x.nF) {wsD : List ConLeche.Expr} (hD : targetPiDomsWith fvs x.tyD = some wsD)
    {j t tele : Nat} (hj : j < x.nF)
    (hk : x.kinds.getD j .ordinary = .recursive t tele) :
    ∃ f teleW leafW us bsD lD, ((targetPiDomsWith fvs e.ty).getD [])[j]? = some f ∧
      f.stripPis tele = some (teleW, leafW) ∧
      leafW.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ER (wsD.getD j default)).stripPis tele = some (bsD, lD) ∧
      teleW.map ER = bsD ∧ (ER leafW).getAppFn = lD.getAppFn ∧
      leafW.getAppArgs.length = lD.getAppArgs.length ∧
      (leafW.getAppArgs.drop (g.cls.getD t default).nPc).map ER =
        lD.getAppArgs.drop (g.cls.getD t default).nPc ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (leafW.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true := by
  have hss : fvs.length = (specsOf g x).length := by simp [specsOf, hlen]
  obtain ⟨hsome, hrel⟩ := piDoms_rel (specsOf g x) fvs _ _ hfv hss row.tele
  rw [hD] at hsome
  obtain ⟨wse, hwe⟩ : ∃ wse, targetPiDomsWith fvs e.ty = some wse := by
    cases h : targetPiDomsWith fvs e.ty <;> rw [h] at hsome <;> simp at hsome ⊢
  have hlD := targetPiDomsWith_length _ _ _ hD
  have hle := targetPiDomsWith_length _ _ _ hwe
  have hs : (specsOf g x)[j]? = some (some ((g.cls.getD t default).nPc, tele)) := by
    simp only [specsOf, List.getElem?_map, List.getElem?_range hj, Option.map_some, hk]
  have hfr := hrel wsD wse hD hwe j _ _ hs
  obtain ⟨bsD, lD, bsE, lE, h1, h2, h3, h4, h5, h6⟩ := fieldRelB_strip _ _ _ _ hfr
  -- the row's actual field and its erased strip
  have hfe : ((targetPiDomsWith fvs e.ty).getD [])[j]? = some (wse.getD j default) := by
    rw [hwe, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hstr := er_stripPis tele (wse.getD j default)
  rw [h2] at hstr
  obtain ⟨⟨teleW, leafW⟩, hsW, hq⟩ : ∃ q, (wse.getD j default).stripPis tele = some q ∧
      (q.1.map ER, ER q.2) = (bsE, lE) := by
    cases h : (wse.getD j default).stripPis tele <;> rw [h] at hstr <;> simp at hstr
    exact ⟨_, rfl, by rw [hstr.1, hstr.2]⟩
  simp only [Prod.mk.injEq] at hq
  obtain ⟨hq1, hq2⟩ := hq
  -- the row's leaf reading at the canonical opening is this strip
  obtain ⟨bs, l, us, hcl, hhead, hocc⟩ := row.leaf j t tele hk
  have hcan' : canonLeaf (p.nP + p.k) x.nF e.ty j tele = some (bsE, lE) := by
    have := er_targetPiDomsWith fvs e.ty
    rw [hwe, hcan] at this
    simp only [canonLeaf, ← this, Option.map_some, bind, Option.bind]
    rw [getD_map_er (by omega), h2]
  rw [hcan'] at hcl
  simp only [Option.some.injEq, Prod.mk.injEq] at hcl
  obtain ⟨-, rfl⟩ := hcl
  have hheadW : leafW.getAppFn = .const (g.cls.getD t default).ind us := by
    apply er_eq_const
    rw [er_getAppFn, hq2, hhead]
  refine ⟨_, teleW, leafW, us, bsD, lD, hfe, hsW, hheadW, h1, by rw [hq1, h3], ?_, ?_, ?_, ?_⟩
  · rw [hq2, h4]
  · rw [← List.length_map (f := ER), ← er_getAppArgs, hq2, h5]
  · rw [List.map_drop, ← er_getAppArgs, hq2, h6]
  · rw [← nestOcc_er, er_mkAppN, List.map_take, ← er_getAppArgs, hq2]
    exact hocc


/-! ## Class matches from literal row readings -/

/-- A class major without its recorded rows: what the generator reads of it. -/
def stripM (M : TargetMajor) : TargetMajor := { M with nfs := [] }

/-- The actual classes agree with the public ones except in their recorded rows. -/
def MajorsAgree (Ms : List TargetMajor) (g : ClassGen) : Prop :=
  ∀ t, stripM (Ms.getD t default) = stripM (g.cls.getD t default)

theorem er_er : ∀ (e : ConLeche.Expr), ER (ER e) = ER e := by
  intro e
  induction e with
  | bvar i => rfl
  | fvar i t => simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars]
  | sort u => rfl
  | const m us => rfl
  | lit l => rfl
  | app f a ihf iha =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v b iht ihv ihb =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj sn i e ih =>
    simp only [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at ih ⊢
    rw [ih]

theorem erasedEqs_map_er : ∀ (as : List ConLeche.Expr), ErasedEqs (as.map ER) as
  | [] => trivial
  | a :: as => ⟨Expr.eraseFVarTys_eq_iff.mp (er_er a), erasedEqs_map_er as⟩

theorem majorsAgree_fields {Ms : List TargetMajor} {g : ClassGen} (h : MajorsAgree Ms g) (t : Nat) :
    (Ms.getD t default).ind = (g.cls.getD t default).ind ∧
    (Ms.getD t default).lvls = (g.cls.getD t default).lvls ∧
    (Ms.getD t default).ds = (g.cls.getD t default).ds ∧
    (Ms.getD t default).nPc = (g.cls.getD t default).nPc ∧
    (Ms.getD t default).nIdx = (g.cls.getD t default).nIdx ∧
    (Ms.getD t default).ctors = (g.cls.getD t default).ctors ∧
    (Ms.getD t default).member = (g.cls.getD t default).member ∧
    (Ms.getD t default).pfvs = (g.cls.getD t default).pfvs := by
  have h1 := h t
  generalize Ms.getD t default = A at h1 ⊢
  generalize g.cls.getD t default = B at h1 ⊢
  cases A; cases B
  simp only [stripM, TargetMajor.mk.injEq] at h1
  simp_all

/-- **A literal class-match reading** of a row: at the canonical erased opening, each
recursive field's leaf is headed by its callee class's inductive and its leaf parameters
match that class literally (`KeyMatchLiteral`: positive level equivalence and literal
parameter pairs). A finite syntax and lookup reading, not a run of the checker. -/
def RowMatchLiteral (env : Env) (p : BlockShape) (formerTys : List ConLeche.Expr) (g : ClassGen)
    (x : ClassCtor) (e : NestCtorNf) : Prop :=
  ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      NestedLiteralMatching.KeyMatchLiteral env p formerTys (g.cls.getD t default) us
        (l.getAppArgs.take (g.cls.getD t default).nPc)

/-- A row's field at the actual datum's variables reads, erased, as its canonical leaf. -/
theorem canonLeaf_of_actual {d nF : Nat} {fvs : List ConLeche.Expr} (hcan : fvs.map ER = cfvs d nF)
    {e : NestCtorNf} {j tele : Nat} {f : ConLeche.Expr} {teleW : List ConLeche.Expr} {leafW : ConLeche.Expr}
    (hf : ((targetPiDomsWith fvs e.ty).getD [])[j]? = some f)
    (hsW : f.stripPis tele = some (teleW, leafW)) :
    canonLeaf d nF e.ty j tele = some (teleW.map ER, ER leafW) := by
  obtain ⟨wse, hwe⟩ : ∃ wse, targetPiDomsWith fvs e.ty = some wse := by
    cases h : targetPiDomsWith fvs e.ty <;> rw [h] at hf <;> simp at hf ⊢
  rw [hwe, Option.getD_some] at hf
  have hj : j < wse.length := (List.getElem?_eq_some_iff.mp hf).1
  have hfj : wse.getD j default = f := by
    rw [List.getD_eq_getElem?_getD, hf]; rfl
  have := er_targetPiDomsWith fvs e.ty
  rw [hwe, hcan] at this
  have hstr := er_stripPis tele f
  rw [hsW] at hstr
  simp only [canonLeaf, ← this, Option.map_some, bind, Option.bind]
  rw [getD_map_er hj, hfj, ← hstr]
  rfl

/-- **The named class matches, derived** from literal row readings. -/
theorem matchInput_of_literal {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {Ms : List TargetMajor} {g : ClassGen} {x : ClassCtor} {fvs : List ConLeche.Expr}
    {E : List NestCtorNf} (hcan : fvs.map ER = cfvs (p.nP + p.k) x.nF) (hMs : MajorsAgree Ms g)
    (rm : ∀ e ∈ E, RowMatchLiteral env p formerTys g x e) :
    MatchInput env p formerTys Ms g x fvs E := by
  intro e he i t tele hk f teleW leafW us' hf hsW hhW
  obtain ⟨bs, l, us, hcl, hhead, hkm⟩ := rm e he i t tele hk
  rw [canonLeaf_of_actual hcan hf hsW] at hcl
  simp only [Option.some.injEq, Prod.mk.injEq] at hcl
  obtain ⟨-, rfl⟩ := hcl
  have hus : us = us' := by
    rw [← er_getAppFn, hhW] at hhead
    simp [ER, ConLeche.Expr.eraseFVarTys, ConLeche.Expr.replaceFVars] at hhead
    exact hhead.symm
  subst hus
  have hrun := hkm.run
  have hlv : (Ms.getD t default).lvls = (g.cls.getD t default).lvls :=
    (majorsAgree_fields hMs t).2.1
  have hds : (Ms.getD t default).ds = (g.cls.getD t default).ds :=
    (majorsAgree_fields hMs t).2.2.1
  have hnPc : (Ms.getD t default).nPc = (g.cls.getD t default).nPc :=
    (majorsAgree_fields hMs t).2.2.2.1
  have hpfvs : (Ms.getD t default).pfvs = (g.cls.getD t default).pfvs :=
    (majorsAgree_fields hMs t).2.2.2.2.2.2.2
  rw [hpfvs, hlv, hds, hnPc]
  rw [er_getAppArgs, ← List.map_take] at hrun
  rw [← targetClassMatch_congr (erasedEqs_map_er _)]
  exact hrun

/-- **The constructor stage at one class and constructor, from public rows.**
Every recorded normal form the class's selection keeps is a public row;
the minor premise's slot is read; the class majors agree with the public
classes on heads and parameter counts; the declared specialization is the
public one; the class matches are named inputs. Then `classCtorOf` accepts and
returns the public constructor with the FIRST row as its datum, and that datum
is equivalent to the public one. -/
theorem classCtorOf_ok {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {c : Nat} {x : ClassCtor} {e0 : NestCtorNf}
    {es : List NestCtorNf} {s : Nat} {ihs : List (Nat × Nat)}
    (hE : (Ms.getD c default).nfs.filter (·.ctor == x.cv.name) = e0 :: es)
    (rows : ∀ e ∈ e0 :: es, RowP p g rd c x e)
    (hslot : classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : x.kinds.length = x.nF)
    (hMs : MajorsAgree Ms g)
    (htyD : instPisWith (g.cls.getD c default).ds (targetCtorAt (g.cls.getD c default) x.cv) =
      some x.tyD)
    (rm : ∀ e ∈ e0 :: es, RowMatchLiteral env p formerTys g x e) :
    classCtorOf (pureOps .verified) env p formerTys rd Ms c (x.cv, x.nF) =
      .ok { x with tyN := e0.ty } := by
  have r0 := rows e0 List.mem_cons_self
  obtain ⟨fvs, r, hop, hks⟩ := r0.kinds s ihs hslot
  obtain ⟨hpd, hcan⟩ := open_piDoms _ _ _ _ _ hop
  obtain ⟨hlen, hfv⟩ := openPis_fvars _ _ _ _ _ hop
  have hm := matchInput_of_literal (Ms := Ms) hcan hMs rm
  have htyD' : instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) x.cv) =
      some x.tyD := by
    obtain ⟨-, hl, hd, -, -, -, hmem, -⟩ := majorsAgree_fields hMs c
    simp only [targetCtorAt, hl, hd, hmem]
    exact htyD
  -- the public telescope at the datum's variables
  have hss : fvs.length = (specsOf g x).length := by simp [specsOf, hlen]
  obtain ⟨hsome0, -⟩ := piDoms_rel (specsOf g x) fvs _ _ hfv hss r0.tele
  rw [hpd] at hsome0
  obtain ⟨wsD, hD⟩ : ∃ wsD, targetPiDomsWith fvs x.tyD = some wsD := by
    cases h : targetPiDomsWith fvs x.tyD <;> rw [h] at hsome0 <;> simp at hsome0 ⊢
  have hfields : classFieldsAgree (pureOps .verified) env p formerTys Ms fvs x.cv.name (e0 :: es) 0
      x.kinds = .ok () := by
    apply classFieldsAgree_ok
    intro j t tele hj
    have hk : x.kinds.getD j .ordinary = .recursive t tele := by
      rw [List.getD_eq_getElem?_getD, hj]; rfl
    have hjn : j < x.nF := by
      rw [← hkl]; exact (List.getElem?_eq_some_iff.mp hj).1
    simp only [Nat.zero_add]
    -- the datum's field
    obtain ⟨f0, teleB, leaf, us0, bsD, lD, hf0, hs0, hh0, hD0, ht0, hhe0, hl0, hi0, -⟩ :=
      row_field r0 hfv hcan hlen hD hjn hk
    have hf0' : (fvs.getD j default).fvarTypeD = f0 := by
      rw [hpd] at hf0
      simp only [Option.getD_some, List.getElem?_map] at hf0
      rw [List.getD_eq_getElem?_getD]
      cases h : fvs[j]? <;> rw [h] at hf0 <;> simp at hf0
      rw [← hf0]; rfl
    refine ⟨teleB, leaf, by rw [hf0']; exact hs0, ?_, ?_⟩
    · simp only [classLeafAt, hh0, (majorsAgree_fields hMs t).1, beq_self_eq_true]
    · apply classNodesAgree_ok
      intro e he
      obtain ⟨f, teleW, leafW, us, bsD', lD', hf, hsW, hhW, hD', htW, hheW, hlW, hiW, hoW⟩ :=
        row_field (rows e he) hfv hcan hlen hD hjn hk
      rw [hD0] at hD'
      simp only [Option.some.injEq, Prod.mk.injEq] at hD'
      obtain ⟨rfl, rfl⟩ := hD'
      refine ⟨f, hf, ?_⟩
      have hnPc := (majorsAgree_fields hMs t).2.2.2.1
      apply targetK53_ok (teleW := teleW) (leafW := leafW) (I := (g.cls.getD t default).ind)
        (us' := us) (us := us0)
      · rw [stripPis_length _ _ _ _ hs0]; exact hsW
      · exact htW.trans ht0.symm
      · exact hhW
      · exact hh0
      · rw [hlW, hl0]
      · rw [hnPc]; exact hiW.trans hi0.symm
      · rw [hnPc]; exact hoW
      · exact hm e he j t tele hk f teleW leafW us hf hsW hhW
  unfold classCtorOf
  simp only [hE, List.head?_cons, unwrapOr, hslot, hop, hks, hfields, htyD', bind, Except.bind,
    pure, Except.pure]

/-! ## Every class's constructors -/

theorem classCtorsOf_ok {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen} {c : Nat} :
    ∀ (xs : List ClassCtor), (∀ x ∈ xs, ∃ y, classCtorOf (pureOps .verified) env p formerTys rd Ms c
      (x.cv, x.nF) = .ok y ∧ DatumAgree g x y) →
    ∃ ys, classCtorsOf (pureOps .verified) env p formerTys rd Ms c (xs.map fun x => (x.cv, x.nF)) =
      .ok ys ∧ Agree g xs ys
  | [], _ => ⟨[], rfl, .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy, ha⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, has⟩ := classCtorsOf_ok xs (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))
    refine ⟨y :: ys, ?_, .cons ha has⟩
    simp only [List.map_cons, classCtorsOf, hy, hys, bind, Except.bind, pure, Except.pure]

theorem classesCtors_ok {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} {g : ClassGen} :
    ∀ (L : List TargetMajor) (c : Nat),
    (∀ j, j < L.length →
      (L.getD j default).ctors = (g.ctors.getD (c + j) []).map (fun x => (x.cv, x.nF)) ∧
      ∀ x ∈ g.ctors.getD (c + j) [], ∃ y, classCtorOf (pureOps .verified) env p formerTys rd Ms
        (c + j) (x.cv, x.nF) = .ok y ∧ DatumAgree g x y) →
    ∃ yss, classesCtors (pureOps .verified) env p formerTys rd Ms c L = .ok yss ∧
      yss.length = L.length ∧ ∀ j, j < L.length → Agree g (g.ctors.getD (c + j) []) (yss.getD j [])
  | [], _, _ => ⟨[], rfl, rfl, fun _ hj => by simp at hj⟩
  | M :: L, c, h => by
    obtain ⟨hct, hx⟩ := h 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hct hx
    obtain ⟨ys, hys, has⟩ := classCtorsOf_ok (g.ctors.getD c []) hx
    obtain ⟨yss, hyss, hlen, hall⟩ := classesCtors_ok L (c + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      rw [show c + 1 + j = c + (j + 1) by omega]
      exact this)
    refine ⟨ys :: yss, ?_, by simp [hlen], ?_⟩
    · simp only [classesCtors, hct, hys, hyss, bind, Except.bind, pure, Except.pure]
    · intro j hj
      cases j with
      | zero => simpa using has
      | succ j =>
        have := hall j (by simp at hj; omega)
        rw [show c + 1 + j = c + (j + 1) by omega] at this
        simpa using this

/-- The constructor stage at one class and constructor with its datum agreement. -/
theorem classCtorOf_agree {env : Env} {p : BlockShape} {formerTys : List ConLeche.Expr} {rd : ClassRead}
    {Ms : List TargetMajor} {g : ClassGen} {c : Nat} {x : ClassCtor} {e0 : NestCtorNf}
    {es : List NestCtorNf} {s : Nat} {ihs : List (Nat × Nat)}
    (hpub : x.tyN = x.tyD)
    (hE : (Ms.getD c default).nfs.filter (·.ctor == x.cv.name) = e0 :: es)
    (rows : ∀ e ∈ e0 :: es, RowP p g rd c x e)
    (hslot : classMinorSlot (m := CheckM) rd c x.cv.name = .ok (s, ihs))
    (hkl : x.kinds.length = x.nF) (hMs : MajorsAgree Ms g)
    (htyD : instPisWith (g.cls.getD c default).ds (targetCtorAt (g.cls.getD c default) x.cv) =
      some x.tyD)
    (rm : ∀ e ∈ e0 :: es, RowMatchLiteral env p formerTys g x e) :
    ∃ y, classCtorOf (pureOps .verified) env p formerTys rd Ms c (x.cv, x.nF) = .ok y ∧
      DatumAgree g x y :=
  ⟨_, classCtorOf_ok hE rows hslot hkl hMs htyD rm,
    datumAgree_of_row hpub (rows e0 List.mem_cons_self)⟩

end VLean.FamilySoundness.NestedPublicRows
