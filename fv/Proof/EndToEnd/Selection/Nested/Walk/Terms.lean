import Proof.EndToEnd.Selection.Nested.Infer
import Proof.EndToEnd.Selection.Nested.ClassRead

/-! The terms built by the positivity walk of a nested block. A walk
instantiates a constructor at a key, closes the walked telescope and reads
its holes back. Each step only uses names of its inputs, of the members and
of the containers of the enclosing frames. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested.Walk
open Core Core.Families Core.Families.Nested.PublicCheck

variable {Q : ConLeche.Name → Prop} {e t : ConLeche.Expr} {xs ds holes : List ConLeche.Expr}

theorem head_fits (h : Fits Q e) : Fits Q e.getAppFn := by
  induction e with
  | app _ _ ih _ => exact ih h.1
  | _ => exact h

theorem args_fit (h : Fits Q e) : ∀ x ∈ e.getAppArgs, Fits Q x := by
  induction e with
  | app _ _ ih _ =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih h.1 x hx
    · exact List.mem_singleton.mp hx ▸ h.2
  | _ => exact fun _ hx => nomatch hx

theorem apps_fit (h : Fits Q e) (all : ∀ x ∈ xs, Fits Q x) :
    Fits Q (ConLeche.Expr.mkAppN e xs) := by
  induction xs generalizing e with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp all
    exact ih (e := .app e x) ⟨h, hx⟩ hs

theorem replace_fits {f : Nat → Option ConLeche.Expr} (image : ∀ i x, f i = some x → Fits Q x)
    (h : Fits Q e) : Fits Q (e.replaceFVars f) := by
  induction e with
  | fvar i t _ =>
    change Fits Q ((f i).getD (.fvar i t))
    cases eq : f i with
    | none => exact h
    | some x => exact image i x eq
  | bvar | sort => trivial
  | const | lit => exact h
  | app _ _ iha ihb | lam _ _ iha ihb | forallE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ih => exact ih h

theorem close_fits {d : Nat} (all : ∀ x ∈ xs, Fits Q x) (h : Fits Q e) :
    Fits Q (ConLeche.closeTelescope xs d e) := by
  induction xs generalizing d with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp all
    exact ⟨hx, (ih hs).abs⟩

/-- Instantiating the leading binders of a telescope. -/
theorem pis_fit (all : ∀ x ∈ xs, Fits Q x) (h : Fits Q e)
    (run : ConLeche.instPisWith xs e = some t) : Fits Q t := by
  induction xs generalizing e with
  | nil => cases run; exact h
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp all
    cases e with
    | forallE dom body => exact ih hs (h.2.inst hx) run
    | _ => cases run

/-! ## The constructor of a key -/

theorem hole_fits {f : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr}
    (image : ∀ c us x, f c us = some x → Fits Q x) {b n : Nat} (h : Fits Q t) :
    Fits Q ((e.appHole? f b n).getD t) := by
  cases eq : e.appHole? f b n with
  | none => exact h
  | some x =>
    obtain ⟨p, -, eq⟩ := Option.bind_eq_some_iff.mp eq
    exact image _ _ _ eq

theorem abstract_fits {f : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr}
    (image : ∀ c us x, f c us = some x → Fits Q x) {b n : Nat} (h : Fits Q e) :
    Fits Q (e.replaceApps f b n) := by
  induction e with
  | app _ _ iha ihb => exact hole_fits image ⟨iha h.1, ihb h.2⟩
  | const => exact hole_fits image h
  | lam _ _ iha ihb | forallE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ih => exact ih h
  | bvar | sort => trivial
  | fvar | lit => exact h

/-- A stored constructor type at a key. -/
theorem crest_fits {names : List ConLeche.Name} {us : List ConLeche.Level}
    (args : ∀ x ∈ ds, Fits Q x) (vars : ∀ x ∈ holes, Fits Q x) (h : Fits Q e)
    (run : ConLeche.nestCrest names us ds holes e = some t) : Fits Q t := by
  obtain ⟨canon, abstracted, rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨body, opened, rfl⟩ := Option.map_eq_some_iff.mp abstracted
  refine replace_fits (fun i x eq => ?_) (abstract_fits (fun c vs x eq => ?_) (pis_fit ?_ h opened))
  · unfold ConLeche.nestKeyMap at eq
    split at eq
    · exact args x (List.mem_of_getElem? eq)
    · exact vars x (List.mem_of_getElem? eq)
  · unfold ConLeche.nestCanonSub at eq
    split at eq
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp eq
      trivial
    · cases eq
  · intro x hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
    trivial

/-! ## Reading holes back -/

/-- The enclosing frames instantiate retained containers at terms that fit. -/
def FramesFit (Q : ConLeche.Name → Prop) (prog : List ConLeche.NestHole) : Prop :=
  ∀ h ∈ prog, Q h.key.cname ∧ ∀ x ∈ h.key.ds, Fits Q x

variable {ctx : ConLeche.NestCtx} {prog : List ConLeche.NestHole}

theorem image_fits (names : ∀ n ∈ ctx.names, Q n) (params : ∀ x ∈ ctx.params, Fits Q x)
    (frames : FramesFit Q prog) :
    ∀ i x, ConLeche.nestHoleImg ctx prog i = some x → Fits Q x := by
  induction prog with
  | nil =>
    intro i x eq
    simp only [ConLeche.nestHoleImg] at eq
    split at eq
    · next range =>
      cases eq
      refine apps_fit (names _ ?_) params
      have inside : i - ctx.nP < ctx.names.length := by
        simp only [ConLeche.NestCtx.hiAt] at range
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
      exact List.getElem_mem inside
    · cases eq
  | cons h prog ih =>
    obtain ⟨⟨name, args⟩, rest⟩ := List.forall_mem_cons.mp frames
    intro i x eq
    simp only [ConLeche.nestHoleImg] at eq
    split at eq
    · cases eq
      refine apps_fit name fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact replace_fits (ih rest) (args z hz)
    · exact ih rest i x eq

/-- The recorded row of a walked constructor. -/
theorem row_fits (names : ∀ n ∈ ctx.names, Q n) (params : ∀ x ∈ ctx.params, Fits Q x)
    (frames : FramesFit Q prog) (args : ∀ x ∈ ds, Fits Q x) (fields : ∀ x ∈ xs, Fits Q x)
    (h : Fits Q e) {hi : Nat} {us : List ConLeche.Level} {cv : ConLeche.ConstantVal} :
    (∀ x ∈ (ConLeche.nestCtorNf ctx prog hi us ds cv xs e).ds, Fits Q x) ∧
      Fits Q (ConLeche.nestCtorNf ctx prog hi us ds cv xs e).ty := by
  have image := image_fits names params frames
  refine ⟨fun x hx => ?_, replace_fits image (close_fits fields h)⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact replace_fits image (args y hy)

end VLean.EndToEnd.Selection.Nested.Walk
