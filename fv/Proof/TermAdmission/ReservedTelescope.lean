import Spec.Rules.Families
import Proof.Families.Opening
import Proof.CoreSoundness.RecursiveFull
import Proof.CoreSoundness.LegacyInversion

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Families CoreSoundness

/-- A syntactic former telescope has a fixed sequence of Pi nodes, followed
by a sort. Its binder domains may be arbitrary terms. -/
def FormerSpine (t : Expr) := ∃ count u, PiTail t count (.sort u)

private theorem fixedSpine {e h : Expr} {xs : List Expr} (s : Spine e h xs) :
    ∀ {g ys}, Spine e g ys → g = h ∧ ys = xs := by
  induction s with
  | spine_head t notApp =>
    intro head args other
    cases other with
    | spine_head => exact ⟨rfl,rfl⟩
    | spine_app => exact (notApp _ _ rfl).elim
  | spine_app f x h args _ ih =>
    intro head ys other
    cases other with
    | spine_head _ notApp => exact (notApp _ _ rfl).elim
    | spine_app _ _ _ _ prev =>
      obtain ⟨rfl,rfl⟩ := ih prev; exact ⟨rfl,rfl⟩

theorem stripsUnique {annotations : Nat → Option Nat} {e a b : Expr}
    (left : Strips annotations e a) (right : Strips annotations e b) : a = b := by
  induction left generalizing b with
  | keep sp unchanged =>
    cases right with
    | keep => rfl
    | wrapper r ar _ =>
      obtain ⟨rfl,rfl⟩ := fixedSpine r sp
      exact (unchanged _ _ rfl ar).elim
  | wrapper sp ar _ ih =>
    cases right with
    | keep r unchanged =>
      obtain ⟨rfl,rfl⟩ := fixedSpine sp r
      exact (unchanged _ _ rfl ar).elim
    | wrapper r _ inner =>
      obtain ⟨_,eq⟩ := fixedSpine sp r
      cases eq
      exact ih inner

theorem noPiRed {Γ : Context} {a b out : Expr} (step : Core.Red Γ.1 Γ.2 (.pi a b) out) : False := by
  have h : Recursive.Full Γ.1 Γ.2 (.red (.pi a b) out) := step
  clear step
  have noSpine {c us xs} (sp : Spine (.pi a b) (.const c us) xs) : False := by cases sp
  have noIota {w} (p : RecursorRows.Prefix Γ.1 Γ.2 (.pi a b) w) : False := noSpine p.2.2.1
  generalize he : Core.Recursive.Fact.red (.pi a b) out = fact at h
  induction h generalizing out with
  | step _ row _ ih =>
    cases he
    cases row with
    | core row =>
      cases row with
      | reduce r => cases r
      | base row => cases row with | red_trans _ _ _ read _ _ => exact ih _ read rfl
    | iota row => cases row <;> (apply noIota; assumption)
    | lift row => cases row with | red_quot_lift _ _ _ _ _ _ _ _ _ _ fire _ _ => exact noSpine fire.1
    | ind row => cases row with | red_quot_ind _ _ _ _ _ _ _ _ fire _ => exact noSpine fire.1

theorem piTailSubst {t out : Expr} {u : Level} {n k : Nat} {xs : List Expr}
    (tail : PiTail t n (.sort u)) (inst : Inst t xs k out) : PiTail out n (.sort u) := by
  generalize eq : Expr.sort u = last at tail
  induction tail generalizing k out with
  | pi_tail_nil =>
    cases eq; cases inst; exact .pi_tail_nil _
  | pi_tail_step a b _ n prev ih =>
    cases inst with
    | inst_skip => exact .pi_tail_step _ _ _ _ (eq.symm ▸ prev)
    | inst_pi _ _ _ _ _ _ _ body => exact .pi_tail_step _ _ _ _ (ih body eq)
    | inst_pi_skip_domain _ _ _ _ _ _ body => exact .pi_tail_step _ _ _ _ (ih body eq)

theorem syntacticOpening {Γ : Context} {annotations : Nat → Option Nat} {raw : Bool} {shared : Nat}
    {t out : Expr} {xs ds : List Expr} (shape : FormerSpine t) (h : Opens annotations Γ raw shared t xs ds out) :
    Opens annotations Γ true shared t xs ds out := by
  induction h with
  | nil _ closed => exact .nil _ closed
  | @pi t A X B body z d shared xs ds head strip cv ty fresh varScope closed inst _ ih =>
    obtain ⟨len,u,tail⟩ := shape
    have same : t = .pi A B := by
      rcases head with h | ⟨_,red⟩
      · exact h
      · cases tail with
        | pi_tail_nil => exact (Core.Examples.Inversion.noSort red).elim
        | pi_tail_step => exact (noPiRed red).elim
    subst t
    cases tail with
    | pi_tail_step _ _ _ _ rest =>
      exact .pi (.inl rfl) strip cv ty fresh varScope closed inst (ih ⟨_,_,piTailSubst rest inst⟩)

/-- The level shift before opening a family can rename the terminal level
without changing the length of the syntactic telescope. -/
theorem shiftedFormer {t t' : Expr} {us : List Level} {n : Nat} {u : Level}
    (tail : PiTail t n (.sort u)) (shift : LInst t us t') : ∃ v, PiTail t' n (.sort v) := by
  generalize eq : Expr.sort u = last at tail
  induction tail generalizing t' with
  | pi_tail_nil =>
    cases eq; cases shift <;> exact ⟨_,.pi_tail_nil _⟩
  | pi_tail_step a b _ n prev ih =>
    cases shift with
    | linst_skip => exact ⟨_,.pi_tail_step _ _ _ _ (eq.symm ▸ prev)⟩
    | linst_pi _ _ _ _ _ _ _ body =>
      obtain ⟨v,hv⟩ := ih body eq
      exact ⟨v,.pi_tail_step _ _ _ _ hv⟩

/-- Two openings can use different constant indices and free-variable depths.
Once their translations and their supplied variables agree, their domains
and residual terms coincide in that common naming. -/
theorem alignedFormerOpenings {Γ Δ : Context} {ann ann' : Nat → Option Nat} {p q : Nat}
    {t t' z z' : Expr} {xs ys ds es : List Expr} (n n' : Names) (r r' : Nat → Nat)
    (ht : FormerSpine t) (ht' : FormerSpine t')
    (left : Opens ann Γ false p t xs ds z) (right : Opens ann' Δ false q t' ys es z')
    (same : term n r t = term n' r' t') (args : xs.map (term n r) = ys.map (term n' r')) :
    term n r z = term n' r' z' ∧ ds.map (term n r) = es.map (term n' r') := by
  have a := (syntacticOpening ht left).constructorTelescope n r
  have b := (syntacticOpening ht' right).constructorTelescope n' r'
  rw [same,args] at a
  exact ⟨Option.some.inj (a.1.symm.trans b.1),Option.some.inj (a.2.symm.trans b.2)⟩

end VLean.TermAdmission
