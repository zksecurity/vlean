import Proof.Families.NestedDatumIndependence
import Proof.Families.NestedPublicGenerator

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

end VLean.FamilySoundness.NestedPublicRows
