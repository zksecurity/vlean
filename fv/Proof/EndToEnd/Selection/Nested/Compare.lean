import Proof.EndToEnd.Selection.Nested.Context

/-! Transport of the comparison and normalization judgments of a public
nested certificate. Opening, reduction and definition unfolding preserve
`Fits`, so every lookup of a derivation is one that the moves preserve. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {v v' : ConLeche.Env}
  {ps : List ConLeche.Name} {d : Nat} {e t x : ConLeche.Expr}

/-! ## Substitution -/

/-- Opening one variable at a term that fits. -/
theorem Fits.inst {k : Nat} (h : Fits Q e) (a : Fits Q x) : Fits Q (e.instantiate1 x k) := by
  induction e generalizing k <;> simp only [ConLeche.Expr.instantiate1]
  case bvar => split; exact a; split <;> trivial
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ih h
  all_goals exact h

/-- Universe instantiation keeps every name. -/
theorem Fits.levels {ns : List ConLeche.Name} {us : List ConLeche.Level} (h : Fits Q e) :
    Fits Q (e.instantiateLevelParams ns us) := by
  induction e <;> simp only [ConLeche.Expr.instantiateLevelParams]
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ih h
  case fvar ih => exact ih h
  all_goals exact h

private theorem bulk_at (xs : List ConLeche.Expr) (e : ConLeche.Expr) (k : Nat) (h : Fits Q e)
    (all : ∀ x ∈ xs, Fits Q x) : Fits Q (e.instantiateList xs k) := by
  match e with
  | .bvar j =>
    rw [ConLeche.Expr.instantiateList]
    split
    · trivial
    · split
      · exact bulk_at _ _ _ (all _ (List.getElem_mem _)) fun x hx => all x (List.mem_of_mem_take hx)
      · trivial
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rw [ConLeche.Expr.instantiateList]; exact h
  | .app _ _ | .lam _ _ | .forallE _ _ =>
    rw [ConLeche.Expr.instantiateList]; exact ⟨bulk_at _ _ _ h.1 all, bulk_at _ _ _ h.2 all⟩
  | .letE _ _ _ =>
    rw [ConLeche.Expr.instantiateList]
    exact ⟨bulk_at _ _ _ h.1 all, bulk_at _ _ _ h.2.1 all, bulk_at _ _ _ h.2.2 all⟩
  | .proj _ _ b =>
    rw [ConLeche.Expr.instantiateList]; exact bulk_at xs b k h all
termination_by (xs.length, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp [List.length_take]; omega)
    | (apply Prod.Lex.right; simp; omega)

/-- Opening several variables at terms that fit. -/
theorem Fits.bulk {xs : List ConLeche.Expr} (h : Fits Q e) (all : ∀ x ∈ xs, Fits Q x) :
    Fits Q (e.instantiateList xs) := bulk_at xs e 0 h all

private theorem fits_apps {xs : List ConLeche.Expr} :
    Fits Q (ConLeche.Expr.mkAppN e xs) ↔ Fits Q e ∧ ∀ x ∈ xs, Fits Q x := by
  induction xs generalizing e with
  | nil => simp [ConLeche.Expr.mkAppN]
  | cons x xs ih => simp [ConLeche.Expr.mkAppN, ih, Fits, and_assoc]

/-! ## Heads -/

private theorem fits_head (h : HeadReduction e t) (fit : Fits Q e) : Fits Q t := by
  induction h with
  | refl => exact fit
  | beta => exact Fits.inst fit.1.2 fit.2
  | zeta => exact Fits.inst fit.2.2 fit.2.1
  | app _ _ ih => exact ⟨ih fit.1, fit.2⟩
  | trans _ _ first rest => exact rest (first fit)

/-- The constant at the head of a spine is a selected slot. -/
private theorem spine_head {r : VLean.Expr} {i : Nat} {us : List Level} {args : List VLean.Expr}
    (spine : Spine r (.const i us) args) (fit : Fits Q (encode ps r)) : Q (indexNames.constant i) := by
  generalize eq : VLean.Expr.const i us = h at spine
  induction spine with
  | spine_head => subst eq; exact fit
  | spine_app _ _ _ _ _ ih => exact ih fit.1 eq

private theorem inert_move (stage : StageMoves Q Γ Δ) {r : VLean.Expr} (h : Inert Γ r)
    (fit : Fits Q (encode ps r)) : Inert Δ r := by
  cases h with
  | sort => exact .sort _
  | pi => exact .pi _ _
  | lam => exact .lam _ _
  | fvar _ i ty args spine => exact .fvar _ i ty args spine
  | family _ i u q us args t spine typed ind =>
    have use := spine_head spine fit
    exact .family _ i u q us args t spine (stage.type _ _ _ _ use typed)
      ((stage.columns _ _ _ _ use typed).1.trans ind)
  | constant _ i u q us args t spine typed stuck elim op =>
    have use := spine_head spine fit
    obtain ⟨_, kind, elim', op'⟩ := stage.columns _ _ _ _ use typed
    exact .constant _ i u q us args t spine (stage.type _ _ _ _ use typed)
      (kind ▸ stuck) (elim'.trans elim) (op'.trans op)

private theorem rigid_move (stage : StageMoves Q Γ Δ) (h : EncodedRigid Γ ps e)
    (fit : Fits Q e) : EncodedRigid Δ ps e := by
  obtain ⟨closed, r, rfl, rigid⟩ := h
  refine ⟨closed, r, rfl, ?_⟩
  cases rigid with
  | pi => exact .pi _ _
  | fvar _ i ty args spine => exact .fvar _ i ty args spine
  | family _ i u q us args t spine typed ind =>
    have use := spine_head spine fit
    exact .family _ i u q us args t spine (stage.type _ _ _ _ use typed)
      ((stage.columns _ _ _ _ use typed).1.trans ind)

/-- Head normalization at the selected stage, with a target that fits. -/
theorem head_move (stage : StageMoves Q Γ Δ) (read : HeadNormalAt Γ ps e t) (left : Fits Q e) :
    HeadNormalAt Δ ps e t ∧ Fits Q t := by
  obtain ⟨steps, r, rfl, inert⟩ := read
  have fit := fits_head steps left
  exact ⟨⟨steps, r, rfl, inert_move stage inert fit⟩, fit⟩

private theorem path_move (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v') {n : Nat}
    (path : DefinitionPath Γ ps v n e t) (left : Fits Q e) :
    DefinitionPath Δ ps v' n e t ∧ Fits Q t := by
  induction path with
  | stop steps rigid =>
    have fit := fits_head steps left
    exact ⟨.stop steps (rigid_move stage rigid fit), fit⟩
  | delta steps c us args cv value hint head stored arity _ ih =>
    have fit := fits_head steps left
    rw [head] at fit
    obtain ⟨use, rest⟩ := fits_apps.mp fit
    obtain ⟨path, target⟩ := ih (fits_apps.mpr ⟨(view.value _ _ _ _ use stored).levels, rest⟩)
    exact ⟨.delta steps c us args cv value hint head ((view.find _ use).trans stored) arity path,
      target⟩

/-- Normalization at the selected stage and view, with a target that fits. -/
theorem normal_move (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (read : NormalAt Γ ps v e t) (left : Fits Q e) : NormalAt Δ ps v' e t ∧ Fits Q t := by
  rcases read with read | ⟨n, bound, path⟩
  · exact (head_move stage read left).imp .inl id
  · exact (path_move stage view path left).imp (fun path => .inr ⟨n, bound, path⟩) id

/-! ## Comparison -/

private theorem nonProof_move (view : ViewMoves Q v v') (fit : Fits Q e) :
    nonProofHead v' e = nonProofHead v e := by
  induction e <;> simp only [nonProofHead]
  case const => rw [view.find _ fit]
  case app ih _ => exact ih fit.1
  case lam ih => exact ih fit.2
  case letE ih => exact ih fit.2.2

private theorem wrapper_move (view : ViewMoves Q v v') {c u : ConLeche.Name}
    {second : ConLeche.Expr} (h : WrapperAt v c u second) (use : Q c) : WrapperAt v' c u second := by
  obtain ⟨cv, hint, a, b, l, stored, rest⟩ := h
  exact ⟨cv, hint, a, b, l, (view.find _ use).trans stored, rest⟩

private theorem alias_move (view : ViewMoves Q v v') {c : ConLeche.Name}
    (h : ValueAliasAt v c t) (use : Q c) : ValueAliasAt v' c t ∧ Fits Q t := by
  obtain ⟨cv, hint, u, stored, rest⟩ := h
  exact ⟨⟨cv, hint, u, (view.find _ use).trans stored, rest⟩, view.value _ _ _ _ use stored⟩

private theorem scalar_move (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (read : ScalarCompare Γ ps v e t) (left : Fits Q e) (right : Fits Q t) :
    ScalarCompare Δ ps v' e t := by
  cases read with
  | levels shape => exact .levels shape
  | wrapper c u second level type value stored rigid =>
    exact .wrapper c u second level _ value (wrapper_move view stored right.1.1)
      (rigid_move stage rigid left)
  | wrapperRev c u second level type value stored rigid =>
    exact .wrapperRev c u second level _ value (wrapper_move view stored left.1.1)
      (rigid_move stage rigid right)
  | wrapperAlias c u second level C T value stored «alias» rigid =>
    obtain ⟨there, fit⟩ := alias_move view «alias» left
    exact .wrapperAlias c u second level C T value (wrapper_move view stored right.1.1) there
      (rigid_move stage rigid fit)
  | wrapperAliasRev c u second level C T value stored «alias» rigid =>
    obtain ⟨there, fit⟩ := alias_move view «alias» right
    exact .wrapperAliasRev c u second level C T value (wrapper_move view stored left.1.1) there
      (rigid_move stage rigid fit)
  | «alias» c type stored rigid =>
    exact .alias c _ (alias_move view stored left).1 (rigid_move stage rigid right)
  | aliasRev c type stored rigid =>
    exact .aliasRev c _ (alias_move view stored right).1 (rigid_move stage rigid left)
  | head rigid first second nonProof =>
    refine .head (rigid_move stage rigid (fits_head first left)) first second ?_
    rwa [nonProof_move view left, nonProof_move view right]

/-- The opened variables of a telescope are part of the motive, because each
domain adds one whose type is the opened domain. -/
private theorem derivation_move (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v') {fuel : Nat}
    (read : CompareDerivation Γ ps v fuel d e t) (left : Fits Q e) (right : Fits Q t) :
    CompareDerivation Δ ps v' fuel d e t := by
  refine CompareDerivation.rec
    (motive_1 := fun fuel d e t _ => Fits Q e → Fits Q t → CompareDerivation Δ ps v' fuel d e t)
    (motive_2 := fun fuel d fvs a b a' b' _ => (∀ x ∈ fvs, Fits Q x) → Fits Q a → Fits Q b →
      Fits Q a' → Fits Q b' → TelescopeComparison Δ ps v' fuel d fvs a b a' b')
    ?_ ?_ ?_ ?_ read left right
  · exact fun _ _ _ _ leaf left right => .scalar _ _ (scalar_move stage view leaf left right)
  · exact fun _ ih left right => .pi (ih (by simp) left.1 left.2 right.1 right.2)
  · exact fun _ _ domain rest opened dom body dom' body' =>
      .next (domain (dom.bulk opened) (dom'.bulk opened))
        (rest (List.forall_mem_cons.mpr ⟨dom'.bulk opened, opened⟩) body.1 body.2 body'.1 body'.2)
  · exact fun _ terminal _ domain inner opened dom body dom' body' =>
      have more : ∀ x ∈ ConLeche.Expr.fvar _ _ :: _, Fits Q x :=
        List.forall_mem_cons.mpr ⟨dom'.bulk opened, opened⟩
      .last (domain (dom.bulk opened) (dom'.bulk opened)) terminal
        (inner (body.bulk more) (body'.bulk more))

/-- Comparison of two terms that fit, at the selected stage and view. -/
theorem compare_move (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (read : CompareAt Γ ps v d e t) (left : Fits Q e) (right : Fits Q t) :
    CompareAt Δ ps v' d e t := by
  obtain ⟨fuel, bound, read⟩ := read
  exact ⟨fuel, bound, derivation_move stage view read left right⟩

end VLean.EndToEnd.Selection.Nested
