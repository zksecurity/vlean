import Proof.K.Nested.Leq
import Spec.Rules.Families.NestedPublicLayout

/-! `ClEq` at an arbitrary injective naming of the universe parameters.

The level providers are interpreted at the positional names. A certificate
bundle names parameter 0 of a large eliminator by the motive. con-leche's
level comparison only tests names for equality, so its result does not depend
on the injective naming. -/

set_option autoImplicit false
namespace VLean.K.Nested.Compare
open Swirl Expressions CoreSoundness Substitution
open ConLeche.Level (combining simplify leqCore rest imaxRules byCases)

theorem level_inj {n : Names} (inj : Function.Injective n.levelParam) :
    Function.Injective (level n) := by
  intro u v h
  induction u generalizing v <;> cases v <;> simp_all [level] <;> grind [Function.Injective]

/-- `combining` on the decoded levels. -/
private def rawCombining : Level → Level → Level
  | .zero, r => r
  | l, .zero => l
  | .succ l, .succ r => .succ (rawCombining l r)
  | l, r => .max l r

/-- `simplify` on the decoded levels. -/
private def rawSimplify : Level → Level
  | .zero => .zero
  | .param n => .param n
  | .succ l => .succ (rawSimplify l)
  | .max l r => rawCombining (rawSimplify l) (rawSimplify r)
  | .imax l r =>
    if rawSimplify l = .zero ∨ rawSimplify l = .succ .zero then rawSimplify r
    else match rawSimplify r with
      | .zero => .zero
      | .succ s => rawCombining (rawSimplify l) (.succ s)
      | s => .imax (rawSimplify l) s

private theorem combining_level (n : Names) (u v : Level) :
    combining (level n u) (level n v) = level n (rawCombining u v) := by
  induction u generalizing v <;> cases v <;> simp_all [level, combining, rawCombining]

private theorem small_level (n : Names) (u : Level) :
    (level n u = .zero ∨ level n u = .succ .zero) ↔ (u = .zero ∨ u = .succ .zero) := by
  rcases u with _ | _ | u | _ | _ <;> simp [level]
  cases u <;> simp [level]

private theorem simplify_level (n : Names) (u : Level) :
    simplify (level n u) = level n (rawSimplify u) := by
  induction u with
  | imax u v hu hv =>
    simp only [level, simplify, rawSimplify, hu, hv, Bool.or_eq_true, decide_eq_true_eq, small_level]
    split
    · rfl
    · cases h : rawSimplify v <;> simp [level, ← combining_level]
  | _ => simp_all [level, simplify, rawSimplify, combining_level]

private theorem subst_level {n : Names} (inj : Function.Injective n.levelParam) (p : Nat)
    (v u : Level) : ConLeche.Level.subst [n.levelParam p] [level n v] (level n u) =
      level n (substLevel (singleLookup p v) u) := by
  induction u with
  | param i =>
    by_cases h : p = i <;>
      simp [substLevel, singleLookup, h, level, inj.eq_iff, ConLeche.Level.subst,
        ConLeche.Level.subst.go]
  | _ => simp_all [level, substLevel, ConLeche.Level.subst]

section Comparison

variable {n n' : Names} (inj : Function.Injective n.levelParam)
  (inj' : Function.Injective n'.levelParam)

private def Uniform (n n' : Names) (f : Nat) : Prop := ∀ (l r : Level) (d : Int),
  leqCore f (level n l) (level n r) d = leqCore f (level n' l) (level n' r) d

include inj inj'

private theorem byCases_level {f : Nat} (ih : Uniform n n' f) (p : Nat) (l r : Level) (d : Int) :
    byCases f (n.levelParam p) (level n l) (level n r) d =
      byCases f (n'.levelParam p) (level n' l) (level n' r) d := by
  have zero (m : Names) : ConLeche.Level.zero = level m .zero := rfl
  have succ (m : Names) : ConLeche.Level.succ (.param (m.levelParam p)) = level m (.succ (.param p)) := rfl
  simp only [byCases, succ, zero n, subst_level inj, simplify_level, ih _ _ d]
  simp only [show level n .zero = level n' .zero from rfl, subst_level inj', simplify_level]

private theorem imaxRules_level {f : Nat} (ih : Uniform n n' f) (l r : Level) (d : Int) :
    imaxRules f (level n l) (level n r) d = imaxRules f (level n' l) (level n' r) d := by
  have cased := byCases_level inj inj' ih
  have simpL (l r : Level) (d : Int) : leqCore f (simplify (level n l)) (level n r) d =
      leqCore f (simplify (level n' l)) (level n' r) d := by simp only [simplify_level, ih _ _ d]
  have simpR (l r : Level) (d : Int) : leqCore f (level n l) (simplify (level n r)) d =
      leqCore f (level n' l) (simplify (level n' r)) d := by simp only [simplify_level, ih _ _ d]
  have onRight (l r : Level) (other : ∀ x y, l = .imax x y → y = .zero ∨ ∃ z, y = .succ z) :
      imaxRules f (level n l) (level n r) d = imaxRules f (level n' l) (level n' r) d := by
    have left : (∀ x y, l ≠ .imax x y) ∨ (∃ x, l = .imax x .zero) ∨ ∃ x z, l = .imax x (.succ z) := by
      cases l with
      | imax x y =>
        rcases other x y rfl with rfl | ⟨z, rfl⟩
        · exact .inr (.inl ⟨x, rfl⟩)
        · exact .inr (.inr ⟨x, z, rfl⟩)
      | _ => simp
    cases r with
    | imax a b =>
      cases b with
      | param p =>
        have := cased p l (.imax a (.param p)) d
        rcases left with ne | ⟨x, rfl⟩ | ⟨x, z, rfl⟩ <;> [cases l; skip; skip] <;>
          simp_all [level, imaxRules]
      | imax j k =>
        have := ih l (.max (.imax a k) (.imax j k)) d
        rcases left with ne | ⟨x, rfl⟩ | ⟨x, z, rfl⟩ <;> [cases l; skip; skip] <;>
          simp_all [level, imaxRules]
      | max j k =>
        have := simpR l (.max (.imax a j) (.imax a k)) d
        rcases left with ne | ⟨x, rfl⟩ | ⟨x, z, rfl⟩ <;> [cases l; skip; skip] <;>
          simp_all [level, imaxRules]
      | _ =>
        rcases left with ne | ⟨x, rfl⟩ | ⟨x, z, rfl⟩ <;> [cases l; skip; skip] <;>
          simp_all [level, imaxRules]
    | _ =>
      rcases left with ne | ⟨x, rfl⟩ | ⟨x, z, rfl⟩ <;> [cases l; skip; skip] <;>
        simp_all [level, imaxRules]
  cases l with
  | imax a b =>
    cases b with
    | param p => simpa only [level, imaxRules] using cased p (.imax a (.param p)) r d
    | imax x y =>
      by_cases split : ∃ u p, r = .imax u (.param p)
      · obtain ⟨u, p, rfl⟩ := split
        simpa only [level, imaxRules] using cased p (.imax a (.imax x y)) (.imax u (.param p)) d
      · have := ih (.max (.imax a y) (.imax x y)) r d
        cases r with
        | imax u v => cases v <;> simp_all [level, imaxRules]
        | _ => simp_all [level, imaxRules]
    | max x y =>
      by_cases split : ∃ u p, r = .imax u (.param p)
      · obtain ⟨u, p, rfl⟩ := split
        simpa only [level, imaxRules] using cased p (.imax a (.max x y)) (.imax u (.param p)) d
      · have := simpL (.max (.imax a x) (.imax a y)) r d
        cases r with
        | imax u v => cases v <;> simp_all [level, imaxRules]
        | _ => simp_all [level, imaxRules]
    | zero => exact onRight _ r (by simp)
    | succ z => exact onRight _ r (by simp)
  | _ => exact onRight _ r (by simp)

private theorem rest_level {f : Nat} (ih : Uniform n n' f) (l r : Level) (d : Int) :
    rest f (level n l) (level n r) d = rest f (level n' l) (level n' r) d := by
  have eq (u v : Level) : level n u = level n v ↔ u = v := (level_inj inj).eq_iff
  have eq' (u v : Level) : level n' u = level n' v ↔ u = v := (level_inj inj').eq_iff
  have rules := imaxRules_level inj inj' ih l r d
  have i (u v : Level) (d : Int) := ih u v d
  cases l with
  | zero =>
    cases r with
    | succ r => simpa only [level, rest] using ih .zero r (d + 1)
    | max x y =>
      have hx := ih .zero x d
      have hy := ih .zero y d
      simp only [level] at hx hy
      simp only [level, rest, hx, hy]
    | _ => first | (simp only [level, rest]; done) | simpa only [level, rest] using rules
  | param p =>
    cases r with
    | succ r => simpa only [level, rest] using ih (.param p) r (d + 1)
    | max x y =>
      have hx := ih (.param p) x d
      have hy := ih (.param p) y d
      simp only [level] at hx hy
      simp only [level, rest, hx, hy]
    | param q => simp only [level, rest, inj.eq_iff, inj'.eq_iff]
    | _ => first | (simp only [level, rest]; done) | simpa only [level, rest] using rules
  | succ l => simpa only [level, rest] using ih l r (d - 1)
  | max a b =>
    have ha := ih a r d
    have hb := ih b r d
    cases r with
    | succ r => simpa only [level, rest] using ih (.max a b) r (d + 1)
    | _ =>
      simp only [level] at ha hb
      simp only [level, rest, ha, hb]
  | imax a b =>
    cases r with
    | succ r => simpa only [level, rest] using ih (.imax a b) r (d + 1)
    | imax x y =>
      simp only [level] at rules
      simp only [level, rest, eq, eq', rules]
    | _ => first | (simp only [level, rest]; done) | simpa only [level, rest] using rules

private theorem leqCore_level (f : Nat) : Uniform n n' f := by
  induction f with
  | zero => exact fun _ _ _ => by rw [leqCore, leqCore]
  | succ f ih =>
    intro l r d
    have zero (m : Names) (u : Level) : level m u = .zero ↔ u = .zero := by cases u <;> simp [level]
    simp only [leqCore, zero, rest_level inj inj' ih]

theorem isEquiv_level (l r : Level) :
    (level n l).isEquiv (level n r) = (level n' l).isEquiv (level n' r) := by
  simp only [ConLeche.Level.isEquiv, ConLeche.Level.leq, beq_iff_eq, simplify_level,
    (level_inj inj).eq_iff, (level_inj inj').eq_iff, leqCore_level inj inj' _ _ _ _]

end Comparison

/-- The inventories of the level providers below `ClEq`. -/
structure LevelChecks (key : OracleCircuit) : Prop where
  air : Levels.checkAir key = true
  neq : Nested.Levels.checkClNeq key = true
  subst1 : checkSubst1 key = true
  byCases : checkByCases key = true
  comb : checkComb key = true
  simp : checkSimp key = true
  leq : Leq.checkClLeq key = true
  top : checkLeqTop key = true
  equiv : checkEquiv key = true

/-- A unit `ClEq(l, r, 2)` lookup, at any injective naming of the parameters. -/
theorem clEq_true {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) (checks : LevelChecks key)
    {names : Names} (inj : Function.Injective names.levelParam) {l r : F}
    (sent : ((214, [l, r, 2]), (1 : F)) ∈ events) :
    (level names (Levels.read traces l)).isEquiv (level names (Levels.read traces r)) = some true := by
  have code := code_eq_two (clEq_of_request batch checks.air checks.neq checks.top checks.equiv
    (clSimp_of_request batch checks.air checks.comb checks.simp)
    (Leq.readsClLeq batch checks.air checks.neq checks.subst1 checks.byCases checks.comb checks.simp
      checks.leq) sent)
  rw [isEquiv_level inj (n' := positionalNames fun _ => .anonymous)
    (fun _ _ h => (ConLeche.Name.num.inj h).2)]
  exact code

/-- The level representation of the certificate
(`docs/nested-public/contract.md` §0, "Level representation") is injective:
with a large eliminator the motive is parameter 0 and the block's parameters
follow. -/
theorem bundleNames_injective (large : Bool) :
    Function.Injective fun i => if large && i == 0 then Core.Families.Nested.PublicCheck.motiveName
      else Core.Families.Nested.PublicCheck.indexNames.levelParam (i - large.toNat) := by
  intro i j h
  cases large
  · simpa [Core.Families.Nested.PublicCheck.indexNames] using h
  · rcases i with _ | i <;> rcases j with _ | j <;>
      simp_all [Core.Families.Nested.PublicCheck.indexNames, Core.Families.Nested.PublicCheck.motiveName]

end VLean.K.Nested.Compare
