import Proof.K.Nested.Leq
import Proof.K.Nested.Infer.Rows

/-! Level comparison does not depend on the universe names. The providers of
ClEq and ClEqL are interpreted with positional parameter names. The nested
certificate reads its levels with the names of an inference bundle, whose
index 0 is the motive universe for a large eliminator. Con-leche's comparison
only tests names for equality, so an injective naming gives the same result. -/

set_option autoImplicit false
namespace VLean.K.Nested.Apart
open Swirl Expressions
open ConLeche (Name)

/-- Two levels of the same shape whose parameters are related by `R`. -/
inductive Renamed (R : Name → Name → Prop) : ConLeche.Level → ConLeche.Level → Prop where
  | zero : Renamed R .zero .zero
  | param {a b : Name} (h : R a b) : Renamed R (.param a) (.param b)
  | succ {u v : ConLeche.Level} (h : Renamed R u v) : Renamed R (.succ u) (.succ v)
  | max {u v u' v' : ConLeche.Level} (l : Renamed R u u') (r : Renamed R v v') :
      Renamed R (.max u v) (.max u' v')
  | imax {u v u' v' : ConLeche.Level} (l : Renamed R u u') (r : Renamed R v v') :
      Renamed R (.imax u v) (.imax u' v')

/-- A partial bijection on names. -/
def Matching (R : Name → Name → Prop) : Prop :=
  ∀ {a b a' b'}, R a a' → R b b' → (a = b ↔ a' = b')

variable {R : Name → Name → Prop}

theorem Renamed.eq_iff (m : Matching R) {u u' : ConLeche.Level} (h : Renamed R u u') :
    ∀ {v v' : ConLeche.Level}, Renamed R v v' → (u = v ↔ u' = v') := by
  induction h with
  | zero => intro v v' g; cases g <;> simp
  | param h => intro v v' g; cases g with | param g => simpa using m h g | _ => simp
  | succ _ ih => intro v v' g; cases g with | succ g => simpa using ih g | _ => simp
  | max _ _ l r => intro v v' g; cases g with | max g h => simp [l g, r h] | _ => simp
  | imax _ _ l r => intro v v' g; cases g with | imax g h => simp [l g, r h] | _ => simp

theorem Renamed.combining {u u' : ConLeche.Level} (h : Renamed R u u') :
    ∀ {v v' : ConLeche.Level}, Renamed R v v' → Renamed R (u.combining v) (u'.combining v') := by
  induction h with
  | zero => intro v v' g; cases g <;> simp only [ConLeche.Level.combining] <;> constructor <;> assumption
  | succ h ih =>
    intro v v' g
    cases g with
    | succ g => simpa only [ConLeche.Level.combining] using .succ (ih g)
    | _ => simp only [ConLeche.Level.combining]; repeat (first | assumption | constructor)
  | _ =>
    intro v v' g
    cases g <;> simp only [ConLeche.Level.combining] <;> repeat (first | assumption | constructor)

theorem Renamed.simplify (m : Matching R) {u u' : ConLeche.Level} (h : Renamed R u u') :
    Renamed R u.simplify u'.simplify := by
  induction h with
  | zero => exact .zero
  | param h => exact .param h
  | succ _ ih => exact .succ ih
  | max _ _ l r => exact l.combining r
  | @imax u v u' v' _ _ l r =>
    simp only [ConLeche.Level.simplify]
    have z := l.eq_iff m .zero
    have o := l.eq_iff m (.succ .zero)
    by_cases c : u.simplify = .zero ∨ u.simplify = .succ .zero
    · have c' : u'.simplify = .zero ∨ u'.simplify = .succ .zero := c.imp z.mp o.mp
      simpa [c, c'] using r
    · have c' : ¬ (u'.simplify = .zero ∨ u'.simplify = .succ .zero) :=
        fun h => c (h.imp z.mpr o.mpr)
      simp only [Bool.or_eq_true, decide_eq_true_eq, c, c', ite_false]
      generalize v.simplify = b at r
      generalize v'.simplify = b' at r
      cases r with
      | zero => exact .zero
      | succ h => exact l.combining (.succ h)
      | param h => exact .imax l (.param h)
      | max a b => exact .imax l (.max a b)
      | imax a b => exact .imax l (.imax a b)

theorem Renamed.subst (m : Matching R) {p p' : Name} (hp : R p p') {w w' : ConLeche.Level}
    (hw : Renamed R w w') {u u' : ConLeche.Level} (h : Renamed R u u') :
    Renamed R (u.subst [p] [w]) (u'.subst [p'] [w']) := by
  induction h with
  | zero => exact .zero
  | param h =>
    simp only [ConLeche.Level.subst, ConLeche.Level.subst.go]
    have same := m hp h
    split
    · next e => rw [ite_eq_left (same.mp e)]; exact hw
    · next e => rw [ite_eq_right (fun e' => e (same.mpr e'))]; exact .param h
  | succ _ ih => exact .succ ih
  | max _ _ l r => exact .max l r
  | imax _ _ l r => exact .imax l r

/-- Agreement of the comparison at one fuel value. -/
private def SameLeq (R : Name → Name → Prop) (fuel : Nat) : Prop :=
  ∀ {l l' r r' : ConLeche.Level} {diff : Int}, Renamed R l l' → Renamed R r r' →
    ConLeche.Level.leqCore fuel l r diff = ConLeche.Level.leqCore fuel l' r' diff

private theorem byCases_same (m : Matching R) {fuel : Nat} (ih : SameLeq R fuel)
    {p p' : Name} (hp : R p p') {l l' r r' : ConLeche.Level} {diff : Int}
    (hl : Renamed R l l') (hr : Renamed R r r') :
    ConLeche.Level.byCases fuel p l r diff = ConLeche.Level.byCases fuel p' l' r' diff := by
  have side {w w' : ConLeche.Level} (hw : Renamed R w w') {u u' : ConLeche.Level} (h : Renamed R u u') :=
    (Renamed.subst m hp hw h).simplify m
  simp only [ConLeche.Level.byCases]
  rw [ih (side .zero hl) (side .zero hr),
    ih (side (.succ (.param hp)) hl) (side (.succ (.param hp)) hr)]

/-- Rebuild a renamed level from the renamed parts in the context. -/
local macro "rebuild" : tactic => `(tactic| repeat (first | assumption | constructor))

private theorem imaxRules_same (m : Matching R) {fuel : Nat} (ih : SameLeq R fuel)
    {l l' r r' : ConLeche.Level} {diff : Int} (hl : Renamed R l l') (hr : Renamed R r r') :
    ConLeche.Level.imaxRules fuel l r diff = ConLeche.Level.imaxRules fuel l' r' diff := by
  have hl0 := hl
  have hr0 := hr
  cases hl <;> (try rename_i _ b; cases b) <;> cases hr <;> (try rename_i _ d; cases d) <;>
    simp only [ConLeche.Level.imaxRules] <;>
    first
    | exact byCases_same m ih ‹R _ _› hl0 hr0
    | (refine ih (Renamed.simplify m ?_) hr0; rebuild)
    | (refine ih ?_ hr0; rebuild)
    | (refine ih hl0 (Renamed.simplify m ?_); rebuild)
    | (refine ih hl0 ?_; rebuild)

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private theorem rest_same (m : Matching R) {fuel : Nat} (ih : SameLeq R fuel)
    {l l' r r' : ConLeche.Level} {diff : Int} (hl : Renamed R l l') (hr : Renamed R r r') :
    ConLeche.Level.rest fuel l r diff = ConLeche.Level.rest fuel l' r' diff := by
  have hl0 := hl
  have hr0 := hr
  have rules := @imaxRules_same R m fuel ih
  have step {u u' v v' w w' z z' : ConLeche.Level} (a : Renamed R u u') (b : Renamed R v v')
      (c : Renamed R w w') (e : Renamed R z z') :
      ConLeche.Level.leqCore fuel u v diff = ConLeche.Level.leqCore fuel u' v' diff ∧
      ConLeche.Level.leqCore fuel w z diff = ConLeche.Level.leqCore fuel w' z' diff :=
    ⟨ih a b, ih c e⟩
  cases hl with
  | zero =>
    cases hr with
    | max a b => simp only [ConLeche.Level.rest]; rw [(step hl0 a hl0 b).1, (step hl0 a hl0 b).2]
    | _ => simp only [ConLeche.Level.rest] <;>
        first | (refine ih ?_ ?_ <;> rebuild) | exact rules hl0 hr0
  | param g =>
    cases hr with
    | param h => simp only [ConLeche.Level.rest, m g h]
    | max a b => simp only [ConLeche.Level.rest]; rw [(step hl0 a hl0 b).1, (step hl0 a hl0 b).2]
    | _ => simp only [ConLeche.Level.rest] <;>
        first | (refine ih ?_ ?_ <;> rebuild) | exact rules hl0 hr0
  | succ g =>
    cases hr <;> simp only [ConLeche.Level.rest] <;> refine ih ?_ ?_ <;> rebuild
  | max a b =>
    cases hr <;> simp only [ConLeche.Level.rest] <;>
      first
      | (refine ih ?_ ?_ <;> rebuild)
      | (rw [(step a hr0 b hr0).1, (step a hr0 b hr0).2])
  | imax a b =>
    cases hr with
    | imax a' b' =>
      simp only [ConLeche.Level.rest, a.eq_iff m a', b.eq_iff m b']
      rw [rules hl0 hr0]
    | _ => simp only [ConLeche.Level.rest] <;>
        first | (refine ih ?_ ?_ <;> rebuild) | exact rules hl0 hr0

theorem leqCore_renamed (m : Matching R) (fuel : Nat) {l l' r r' : ConLeche.Level} {diff : Int}
    (hl : Renamed R l l') (hr : Renamed R r r') :
    ConLeche.Level.leqCore fuel l r diff = ConLeche.Level.leqCore fuel l' r' diff := by
  suffices SameLeq R fuel from this hl hr
  clear hl hr
  induction fuel with
  | zero => intro l l' r r' diff _ _; simp only [ConLeche.Level.leqCore]
  | succ fuel ih =>
    intro l l' r r' diff hl hr
    simp only [ConLeche.Level.leqCore, hl.eq_iff m .zero, hr.eq_iff m .zero, rest_same m ih hl hr]

theorem isEquiv_renamed (m : Matching R) {l l' r r' : ConLeche.Level}
    (hl : Renamed R l l') (hr : Renamed R r r') :
    ConLeche.Level.isEquiv l r = ConLeche.Level.isEquiv l' r' := by
  have direct : (l == r) = (l' == r') := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact hl.eq_iff m hr
  have ls := hl.simplify m
  have rs := hr.simplify m
  simp only [ConLeche.Level.isEquiv, ConLeche.Level.leq, direct, ls.eq_iff m rs,
    leqCore_renamed m _ ls rs, leqCore_renamed m _ rs ls]

/-- Positional parameter names and the names of the bundle. -/
def ByIndex (names : CoreSoundness.Names) (a b : Name) : Prop :=
  ∃ i, a = .num .anonymous i ∧ b = names.levelParam i

theorem byIndex_matching {names : CoreSoundness.Names}
    (injective : Function.Injective names.levelParam) : Matching (ByIndex names) := by
  rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
  simp [injective.eq_iff]

theorem renamed_level (names : CoreSoundness.Names) (u : VLean.Level) :
    Renamed (ByIndex names) (Substitution.namedLevel u) (CoreSoundness.level names u) := by
  induction u with
  | zero => exact .zero
  | param i => exact .param ⟨i, rfl, rfl⟩
  | succ _ ih => exact .succ ih
  | max _ _ l r => exact .max l r
  | imax _ _ l r => exact .imax l r

theorem isEquiv_names {names : CoreSoundness.Names}
    (injective : Function.Injective names.levelParam) (u v : VLean.Level) :
    ConLeche.Level.isEquiv (Substitution.namedLevel u) (Substitution.namedLevel v) =
      ConLeche.Level.isEquiv (CoreSoundness.level names u) (CoreSoundness.level names v) :=
  isEquiv_renamed (byIndex_matching injective) (renamed_level names u) (renamed_level names v)

theorem isEquivList_names {names : CoreSoundness.Names}
    (injective : Function.Injective names.levelParam) (us vs : List VLean.Level) :
    ConLeche.Level.isEquivList (us.map Substitution.namedLevel) (vs.map Substitution.namedLevel) =
      ConLeche.Level.isEquivList (us.map (CoreSoundness.level names))
        (vs.map (CoreSoundness.level names)) := by
  induction us generalizing vs with
  | nil => cases vs <;> rfl
  | cons u us ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simp only [List.map_cons, ConLeche.Level.isEquivList, isEquiv_names injective, ih]

/-- The parameter names of an inference bundle, with the motive universe at
index 0 of a large eliminator, are pairwise distinct. -/
theorem bundle_levels_injective (B : Infer.Bundle) : Function.Injective B.names.levelParam := by
  intro i j same
  simp only [Infer.Bundle.names, Core.Families.Nested.PublicCheck.indexNames,
    Core.Families.Nested.PublicCheck.motiveName] at same
  cases large : B.large with
  | false => simpa [large, Core.Families.Nested.PublicCheck.indexNames] using same
  | true =>
    simp only [large, Bool.true_and, beq_iff_eq, Bool.toNat_true] at same
    split at same <;> split at same <;> simp at same <;> omega

end VLean.K.Nested.Apart
