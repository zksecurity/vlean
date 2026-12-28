import Proof.K.History.Locality
import Proof.K.History.Closure.Ordinary

/-! Judgments, telescopes and generated equations of the family rules replay in
a context that agrees on a closed slice. Every subject must mention only
retained slots; the replayed judgment then has a retained result. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Families
open CoreSoundness
open CoreSoundness.Locality (Kept All plainKept levelsKept instKept openKept)
open Closure (beforeApps beforeClosePi)

/-- A closed slice of `Γ` on which `Δ` agrees with `Γ`. -/
structure Transfer (K : Nat → Prop) (Γ Δ : Context) : Prop where
  closed : CoreSoundness.Locality.Closed Γ.1 Γ.2 K
  agree : Agreement Γ.1 Γ.2 Δ.1 Δ.2 K

variable {K : Nat → Prop} {Γ Δ : Context}

/-- The declarations of this block are retained. Earlier typed declarations
need only be retained when they occur in the block or its dependencies. -/
def EntriesKept (K : Nat → Prop) (b : Block) : Prop :=
  ∀ e ∈ b.entries, K e.constant.index

theorem EntriesKept.recursor {b : Block} (entries : EntriesKept K b) {m : Member}
    (mem : m ∈ b.members) : K m.recursor.index := by
  obtain ⟨e, he, eq⟩ := Closure.recursorEntry mem
  exact eq ▸ entries e he

theorem EntriesKept.ctor {b : Block} (entries : EntriesKept K b) {m : Member}
    {c : Constructor} (mem : m ∈ b.members) (hc : c ∈ m.ctors) : K c.index := by
  obtain ⟨e, he, eq⟩ := Closure.ctorEntry mem hc
  have kept := entries e he
  rwa [eq] at kept

theorem lamTailKept {e tail : Expr} {n : Nat} (h : LamTail e n tail) (kept : Kept K e) : Kept K tail := by
  induction h with
  | lam_tail_nil => exact kept
  | lam_tail_step _ _ _ _ _ ih => exact ih kept.2

namespace Transfer
variable (T : Transfer K Γ Δ)
include T

theorem check {t a : Expr} (h : Core.Check Γ.1 Γ.2 t a) (kept : Kept K t) :
    Kept K a ∧ Core.Check Δ.1 Δ.2 t a :=
  replayChecked T.closed T.agree (f := .check t a) h kept

theorem infer {t a : Expr} (h : Core.Infer Γ.1 Γ.2 t a) (kept : Kept K t) :
    Kept K a ∧ Core.Infer Δ.1 Δ.2 t a :=
  replayChecked T.closed T.agree (f := .infer t a) h kept

theorem red {a b : Expr} (h : Core.Red Γ.1 Γ.2 a b) (kept : Kept K a) :
    Kept K b ∧ Core.Red Δ.1 Δ.2 a b :=
  replayChecked T.closed T.agree (f := .red a b) h kept

theorem reduces {a b : Expr} (h : Reduces Γ a b) (kept : Kept K a) : Reduces Δ a b :=
  h.imp id fun step => (T.red step kept).2

theorem converts {a b : Expr} (h : Converts Γ a b) (left : Kept K a) (right : Kept K b) :
    Converts Δ a b :=
  h.imp id fun same =>
    (replayChecked T.closed T.agree (f := .defeq a b false) same ⟨left, right⟩).2

theorem hasSort {t : Expr} {u : Level} (h : HasSort Γ t u) (kept : Kept K t) : HasSort Δ t u := by
  obtain ⟨a, check, sort⟩ := h
  obtain ⟨out, checked⟩ := T.check check kept
  exact ⟨a, checked, T.reduces sort out⟩

/-- A telescope replays with the same variables, domains and end term. -/
theorem opens {ann : Nat → Option Nat} {raw : Bool} {shared : Nat} {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ raw shared t xs ds z) (kept : Kept K t)
    (previous : ∀ x ∈ xs.take shared, Kept K x) : Opens ann Δ raw shared t xs ds z := by
  induction h with
  | nil t closed => exact .nil t closed
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst _ ih =>
    have bracket : Kept K (.pi A B) ∧ (t = .pi A B ∨ (raw = false ∧ Core.Red Δ.1 Δ.2 t (.pi A B))) := by
      rcases head with same | ⟨mode, step⟩
      · exact ⟨same ▸ kept, .inl same⟩
      · obtain ⟨out, moved⟩ := T.red step kept
        exact ⟨out, .inr ⟨mode, moved⟩⟩
    have var : Kept K X := by
      cases shared with
      | zero =>
        exact (strip rfl).subexpression (Kept K) (fun _ _ h => h.1) (fun _ _ h => h.2) bracket.1.1
      | succ k => exact previous (.fvar d X) List.mem_cons_self
    have smaller : ∀ x ∈ xs.take (shared-1), Kept K x := by
      cases shared with
      | zero => simp
      | succ k => exact fun x mem => previous x (List.mem_cons_of_mem _ mem)
    exact .pi bracket.2 strip (T.converts cv bracket.1.1 var)
      (typed.imp id fun ⟨u, sort⟩ => ⟨u, T.hasSort sort var⟩) fresh scope closed inst
      (ih (openKept inst bracket.1.2 var) smaller)

/-- The generated equation is checked against a type that mentions its prefix,
its fields and its result indices, so these must be retained. -/
theorem equation {arity : Nat} {prefixVars fields resultIndices : List Expr} {recHead ctorApp rhs : Expr}
    (h : IndexedEquation Γ arity prefixVars fields resultIndices recHead ctorApp rhs)
    (head : Kept K recHead) (binders : ∀ x ∈ prefixVars, Kept K x) (vars : ∀ x ∈ fields, Kept K x)
    (indices : ∀ x ∈ resultIndices, Kept K x) (ctor : Kept K ctorApp) (body : Kept K rhs) :
    IndexedEquation Δ arity prefixVars fields resultIndices recHead ctorApp rhs := by
  obtain ⟨shifted, tail, reduct, actual, expected, levels, strip, inst, left, right, same⟩ := h.check
  have reductKept : Kept K reduct := by
    refine instKept inst (lamTailKept strip (levelsKept levels body)) fun x mem => ?_
    exact (List.mem_append.mp (List.mem_reverse.mp mem)).elim (binders x) (vars x)
  have application : Kept K (.app (apps recHead (prefixVars ++ resultIndices)) ctorApp) :=
    ⟨appsKept head fun x mem => (List.mem_append.mp mem).elim (binders x) (indices x), ctor⟩
  obtain ⟨expectedKept, left⟩ := T.infer left application
  obtain ⟨actualKept, right⟩ := T.infer right reductKept
  exact ⟨shifted, tail, reduct, actual, expected, levels, strip, inst, left, right,
    T.converts same actualKept expectedKept⟩

/-- A generated recursor type and its shape. -/
theorem recursorShape {b : Block} {m : Member} {prefixVars indices : List Expr}
    {motive major majorType motiveType : Expr}
    (h : IndexedRecursorShape Γ b m prefixVars indices motive major majorType motiveType)
    (kept : Kept K m.recursor.type) :
    IndexedRecursorShape Δ b m prefixVars indices motive major majorType motiveType :=
  { h with formed := h.formed.imp fun _ check => (T.check check kept).2 }

/-- The sorts of the opened fields. -/
theorem fieldSorts {fields domains resultIndices : List Expr} {level : Level} {sorts : List Level}
    {erasable : Bool} (h : IndexedFieldSorts Γ fields domains resultIndices level sorts erasable)
    (kept : ∀ A ∈ domains, Kept K A) :
    IndexedFieldSorts Δ fields domains resultIndices level sorts erasable :=
  { h with formed := fun i a l at' hit =>
      (h.formed i a l at' hit).imp (fun sort => T.hasSort sort (kept a (List.mem_of_getElem? at'))) id }

end Transfer

/-- The three contexts in which a family step checks its judgments: before the
block, with the types of the formers, and with the types of every entry. -/
structure Stages (K : Nat → Prop) (roles : Roles) (Γ Δ : Context) (b : Block) : Prop where
  early : Transfer K Γ Δ
  formers : Transfer K (withTypes Γ b roles b.formers) (withTypes Δ b roles b.formers)
  entries : Transfer K (withTypes Γ b roles b.entries) (withTypes Δ b roles b.entries)

/-- The recursor's prefix, indices and major binder mention only retained slots. -/
theorem prefixKept {b : Block} {m : Member} {prefixVars indices : List Expr}
    {motive major majorType motiveType : Expr}
    (h : IndexedRecursorShape Γ b m prefixVars indices motive major majorType motiveType)
    (kept : Kept K m.recursor.type) : ∀ x ∈ prefixVars, Kept K x := fun x mem =>
  (beforeClosePi h.typeShape kept).2 x (List.mem_append_left _ (List.mem_append_left _ mem))

/-- An opened constructor has retained fields, domains and result indices. -/
theorem openingKept (closed : CoreSoundness.Locality.Closed Γ.1 Γ.2 K) {ann : Nat → Option Nat}
    {c : Constructor} {us : List Level} {head shifted : Expr}
    {params fields paramDomains domains resultIndices : List Expr}
    (shift : LInst c.type us shifted)
    (h : Opens ann Γ true params.length shifted (params ++ fields) (paramDomains ++ domains)
      (apps head (params ++ resultIndices)))
    (type : Kept K c.type) (shared : ∀ x ∈ params, Kept K x) :
    (∀ x ∈ fields, Kept K x) ∧ (∀ A ∈ domains, Kept K A) ∧ ∀ x ∈ resultIndices, Kept K x := by
  obtain ⟨vars, doms, last⟩ := h.references closed (plainKept shift type)
    (by simpa only [List.take_left] using shared)
  exact ⟨fun x mem => vars x (List.mem_append_right _ mem),
    fun A mem => doms A (List.mem_append_right _ mem),
    fun x mem => (beforeApps last).2 x (List.mem_append_right _ mem)⟩

end VLean.K.History.Locality
