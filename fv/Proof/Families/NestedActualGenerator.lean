import Proof.Families.NestedPublicRows

/-!
# The actual generator input against the public one

`genRecCheck` builds its generator input from the selected classes (with
their recorded rows `nfs`) and the constructor stage's data (the first row
of each constructor). The generator functions read a class only through
its key, counts, constructors and member, never through `nfs`. With every
datum related to the public one (`CtorsAgree`), the actual generator's
prefix is computed, and every closed generated type and rule of the public
generator is the actual generator's.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedActualGenerator
open ConLeche
open VLean.Families.NestedGeneratedRule (ER)
open VLean.FamilySoundness.NestedDatumIndependence
open VLean.FamilySoundness.NestedPublicRows

/-- A generator input with its classes' recorded rows erased. -/
def stripCls (g : ClassGen) : ClassGen := { g with cls := g.cls.map stripM }

theorem stripM_default : stripM default = default := rfl

theorem getD_strip (L : List TargetMajor) (c : Nat) :
    (L.map stripM).getD c default = stripM (L.getD c default) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[c]? <;> rfl

theorem major_strip (g : ClassGen) : (stripCls g).major = g.major := by
  funext c d
  simp only [ClassGen.major, stripCls, getD_strip]
  rfl

theorem motiveTy_strip (g : ClassGen) : (stripCls g).motiveTy = g.motiveTy := by
  funext c d
  simp only [ClassGen.motiveTy, major_strip]
  rfl

theorem ihParts_strip (g : ClassGen) : (stripCls g).ihParts = g.ihParts := by
  funext t tele w d
  simp only [ClassGen.ihParts, stripCls, getD_strip]
  rfl

theorem minorTy_strip (g : ClassGen) : (stripCls g).minorTy = g.minorTy := by
  funext c x d
  simp only [ClassGen.minorTy, ihParts_strip]
  simp only [stripCls, getD_strip]
  rfl

theorem prefixBinders_strip (g : ClassGen) : (stripCls g).prefixBinders = g.prefixBinders := by
  simp only [ClassGen.prefixBinders, motiveTy_strip, minorTy_strip]
  rfl

theorem classGenRecTy_strip (g : ClassGen) (c : Nat) : classGenRecTy (stripCls g) c = classGenRecTy g c := by
  simp only [classGenRecTy, major_strip]
  rfl

theorem classGenRule_strip (g : ClassGen) (recOf : Nat → Option Name) (rl : List ConLeche.Level) (c : Nat)
    (x : ClassCtor) : classGenRule (stripCls g) recOf rl c x = classGenRule g recOf rl c x := by
  simp only [classGenRule, ihParts_strip]
  rfl

theorem stripCls_pre (g : ClassGen) (pre : List ConLeche.Expr) :
    stripCls { g with pre := pre } = { stripCls g with pre := pre } := rfl

/-- A datum agreement reads its generator only through `ihParts`. -/
theorem datumAgree_transport {g g' : ClassGen} (h : g'.ihParts = g.ihParts) {x y : ClassCtor}
    (a : DatumAgree g x y) : DatumAgree g' x y :=
  ⟨a.cv, a.nF, a.kinds, a.tyD, by rw [h]; exact a.walk⟩

theorem agree_transport {g g' : ClassGen} (h : g'.ihParts = g.ihParts) :
    ∀ {l l' : List ClassCtor}, Agree g l l' → Agree g' l l'
  | _, _, .nil => .nil
  | _, _, .cons a as => .cons (datumAgree_transport h a) (agree_transport h as)

theorem agree_get {g : ClassGen} : ∀ {l l' : List ClassCtor}, Agree g l l' →
    ∀ {j : Nat} {x y : ClassCtor}, l[j]? = some x → l'[j]? = some y → DatumAgree g x y
  | _, _, .nil, _, _, _, hx, _ => by simp at hx
  | _, _, .cons a as, j, x, y, hx, hy => by
    cases j with
    | zero => simp at hx hy; subst hx; subst hy; exact a
    | succ j => exact agree_get as (by simpa using hx) (by simpa using hy)

/-- **The actual generator input, before its prefix**: the public one's
nesting count, parameters, former types, slots and elimination level, the
selected classes (equal to the public ones but for their recorded rows), and
the constructor stage's data. -/
def actualGen0 (g : ClassGen) (Ms : List TargetMajor) (yss : List (List ClassCtor)) : ClassGen :=
  ⟨g.nP, g.params, Ms, g.formerTys, g.slots, yss, g.elim, []⟩

/-- **The actual generator's prefix is computed, and every closed public output
is the actual generator's.** The public generator `g` has its prefix from its own
data (`g.pre` is `prefixBinders` of `g` with an empty prefix). -/
theorem actualGen_closed {g : ClassGen} {Ms : List TargetMajor} {yss : List (List ClassCtor)}
    (hcls : Ms.map stripM = g.cls.map stripM)
    (hpre : ({ g with pre := [] } : ClassGen).prefixBinders = some g.pre)
    (hctors : ∀ c, Agree g (g.ctors.getD c []) (yss.getD c [])) :
    ∃ pre', (actualGen0 g Ms yss).prefixBinders = some pre' ∧
      (∀ (c : Nat) (T : ConLeche.Expr), classGenRecTy g c = some T → T.hasFvar = false →
        classGenRecTy { actualGen0 g Ms yss with pre := pre' } c = some T) ∧
      (∀ (recOf : Nat → Option Name) (rl : List ConLeche.Level) (c j : Nat) (x y : ClassCtor)
        (R : ConLeche.Expr), (g.ctors.getD c [])[j]? = some x → (yss.getD c [])[j]? = some y →
        classGenRule g recOf rl c x = some R → R.hasFvar = false →
        classGenRule { actualGen0 g Ms yss with pre := pre' } recOf rl c y = some R) := by
  let gp : ClassGen := { g with pre := [] }
  let ga := actualGen0 g Ms yss
  have hs : SameGenUpTo (stripCls gp) (stripCls ga) := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    show Ms.map stripM = g.cls.map stripM
    exact hcls
  have hip : (stripCls gp).ihParts = g.ihParts := by rw [ihParts_strip]; rfl
  have hc : CtorsAgree (stripCls gp) (stripCls ga) := fun c => agree_transport hip (hctors c)
  have her := prefixBinders_er hs hc
  rw [prefixBinders_strip, prefixBinders_strip, hpre] at her
  obtain ⟨pre', hpre'⟩ : ∃ pre', ga.prefixBinders = some pre' := by
    cases h : ga.prefixBinders <;> rw [h] at her <;> simp at her ⊢
  have hsp : SameGenUpTo { stripCls gp with pre := g.pre } { stripCls ga with pre := pre' } :=
    sameGen_withPre hs hc (by rw [prefixBinders_strip]; exact hpre)
      (by rw [prefixBinders_strip]; exact hpre')
  have hg : ({ stripCls gp with pre := g.pre } : ClassGen) = stripCls g := rfl
  have hga : ({ stripCls ga with pre := pre' } : ClassGen) = stripCls { ga with pre := pre' } := rfl
  refine ⟨pre', hpre', ?_, ?_⟩
  · intro c T hT closed
    have := classGenRecTy_of_closed hsp (c := c) (T := T) (by rw [hg, classGenRecTy_strip]; exact hT)
      closed
    rwa [hga, classGenRecTy_strip] at this
  · intro recOf rl c j x y R hx hy hR closed
    have hxy : DatumAgree g x y := agree_get (hctors c) hx hy
    have hxy' : DatumAgree { stripCls gp with pre := g.pre } x y := datumAgree_transport (by
      show (stripCls gp).ihParts = g.ihParts
      exact hip) hxy
    have := classGenRule_of_closed hsp hxy' (recOf := recOf) (rl := rl) (c := c) (R := R)
      (by rw [hg, classGenRule_strip]; exact hR) closed
    rwa [hga, classGenRule_strip] at this

end VLean.FamilySoundness.NestedActualGenerator
