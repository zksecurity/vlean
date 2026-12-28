import Proof.EndToEnd.Selection.Nested.Compare

/-! Replay nested typing derivations at a smaller view. The induction
also bounds the inferred type. This lets the application and let cases
replay their comparisons without additional hypotheses on intermediates. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {Γ Δ : Context} {v v' : ConLeche.Env}
  {ps : List ConLeche.Name} {d : Nat} {e t : ConLeche.Expr} {s s' : Environment}

theorem Fits.abs {k : Nat} (h : Fits Q e) : Fits Q (e.abstract1 d k) := by
  induction e generalizing k <;> simp only [ConLeche.Expr.abstract1]
  case fvar => split <;> first | trivial | exact h
  case app hf ha => exact ⟨hf h.1, ha h.2⟩
  case lam ha hb => exact ⟨ha h.1, hb h.2⟩
  case forallE ha hb => exact ⟨ha h.1, hb h.2⟩
  case letE ht hx hb => exact ⟨ht h.1, hx h.2.1, hb h.2.2⟩
  case proj ih => exact ih h
  all_goals exact h

theorem infer_move (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ)
    (view : ViewMoves Q v v') (read : InferAt s Γ ps v d e t) (fits : Fits Q e) :
    InferAt s' Δ ps v' d e t ∧ Fits Q t := by
  induction read with
  | sort => exact ⟨.sort .., trivial⟩
  | fvar d i ty scope => exact ⟨.fvar _ _ _ scope, fits⟩
  | const d c us ci stored arity =>
    exact ⟨.const _ c us ci ((view.find c fits).trans stored) arity, (view.type c ci fits stored).levels⟩
  | app d f a tf dom body ta _ norm _ compare fn arg =>
    obtain ⟨fn, ft⟩ := fn fits.1
    obtain ⟨arg, at_⟩ := arg fits.2
    obtain ⟨nf, pi⟩ := head_move stage norm ft
    exact ⟨.app d f a tf dom body ta fn nf arg (compare_move stage view compare at_ pi.1),
      pi.2.inst fits.2⟩
  | pi d dom body td tr u w _ dn _ rn domain range =>
    obtain ⟨domain, ht⟩ := domain fits.1
    obtain ⟨range, hr⟩ := range (fits.2.inst (x := .fvar d dom) fits.1)
    exact ⟨.pi d dom body td tr u w domain (head_move stage dn ht).1 range
      (head_move stage rn hr).1, trivial⟩
  | lam d dom body td ty u _ dn _ domain range =>
    obtain ⟨domain, ht⟩ := domain fits.1
    obtain ⟨range, hr⟩ := range (fits.2.inst (x := .fvar d dom) fits.1)
    exact ⟨.lam d dom body td ty u domain (head_move stage dn ht).1 range, fits.1, hr.abs⟩
  | letE d ty x b tty tv bty u _ tn _ agree _ annot value body =>
    obtain ⟨annot, ht⟩ := annot fits.1
    obtain ⟨value, hv⟩ := value fits.2.1
    obtain ⟨body, hb⟩ := body (fits.2.2.inst fits.2.1)
    exact ⟨.letE d ty x b tty tv bty u annot (head_move stage tn ht).1 value
      (compare_move stage view agree hv fits.1) body, hb⟩
  | nat d x i q ty pin read support bounded =>
    obtain ⟨name, address, typed, slots⟩ := lit.nat i ty q fits pin read support
    exact ⟨.nat d x i q ty address typed slots bounded, name⟩
  | string d x i q ty pin read support =>
    obtain ⟨name, address, typed, slots⟩ := lit.string i ty q fits pin read support
    exact ⟨.string d x i q ty address typed slots, name⟩

theorem spine_move {xs : List ConLeche.Expr}
    (lit : LiteralMoves Q s s') (stage : StageMoves Q Γ Δ) (view : ViewMoves Q v v')
    (read : SpineAt s Γ ps v d t xs) (fits : Fits Q t) (args : ∀ x ∈ xs, Fits Q x) :
    SpineAt s' Δ ps v' d t xs := by
  induction read with
  | nil => exact .nil _
  | cons ty body a ta tail arg agree _ rest =>
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp args
    obtain ⟨typed, kept⟩ := infer_move lit stage view arg ha
    exact .cons ty body a ta tail typed (compare_move stage view agree kept fits.1)
      (rest (fits.2.inst ha) ht)

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.infer_move
#print axioms VLean.EndToEnd.Selection.Nested.spine_move
