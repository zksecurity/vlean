import Proof.EndToEnd.Readback.Reserved.Catalog.Scope
import Proof.CoreLocality.Slices

/-! Reading a term with two histories gives the same result when they agree
at the constants and projection owners that the term mentions. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Core Core.Admission CoreSoundness TermAdmission
open CoreSoundness.Locality (Kept)
open K.History (Assignment Admitted)

/-- Every constant and projection owner of the term passes the test. -/
def within (ok : ConLeche.Name → Bool) : ConLeche.Expr → Bool
  | .const n _ => ok n
  | .proj n _ e => ok n && within ok e
  | .fvar _ t => within ok t
  | .app f a | .lam f a | .forallE f a => within ok f && within ok a
  | .letE t v b => within ok t && within ok v && within ok b
  | _ => true

def projectionFree : ConLeche.Expr → Bool
  | .proj .. => false
  | .fvar _ t => projectionFree t
  | .app f a | .lam f a | .forallE f a => projectionFree f && projectionFree a
  | .letE t v b => projectionFree t && projectionFree v && projectionFree b
  | _ => true

/-- The family checks do not track projection owners, but the reserved
families have no projections. -/
theorem references_of_kept {K : Nat → Prop} {names : Names} {e : Expr} (kept : Kept K e)
    (free : projectionFree (term names id e) = true) : References K e := by
  induction e <;> simp_all [References, Kept, term, projectionFree]

private theorem level_congr {a b : Names} (params : a.levelParam = b.levelParam) (l : Level) :
    level a l = level b l := by
  induction l <;> simp_all [level]

theorem term_congr {K : Nat → Prop} {ok : ConLeche.Name → Bool} {a b : Names}
    (agree : ∀ i, K i → ok (a.constant i) = true → a.constant i = b.constant i)
    (params : a.levelParam = b.levelParam) {e : Expr} (refs : References K e)
    (inside : within ok (term a id e) = true) : term a id e = term b id e := by
  have levels : level a = level b := funext (level_congr params)
  induction e with
  | const i us => simp only [term, agree i refs inside, levels]
  | proj i j e ih =>
    simp only [term, within, Bool.and_eq_true] at inside
    simp only [term, agree i refs.1 inside.1, ih refs.2 inside.2]
  | _ => simp_all [term, within, References]

variable {K : Nat → Prop} {ok : ConLeche.Name → Bool} {h h' : Reserved.History}

theorem named_congr (agree : ∀ i, K i → ok ((h i).getD .anonymous) = true → h i = h' i)
    {ps : List ConLeche.Name} {e : Expr} {r : ConLeche.Expr} (refs : References K e)
    (inside : within ok r = true) (matched : Reserved.namedTerm h ps e = r) :
    Reserved.namedTerm h' ps e = r := by
  let read (g : Reserved.History) : Names :=
    ⟨fun i => (g i).getD .anonymous, fun i => ps[i]?.getD .anonymous⟩
  refine Eq.trans (Eq.symm ?_) matched
  exact term_congr (a := read h) (b := read h')
    (fun i k mem => congrArg (·.getD .anonymous) (agree i k mem)) rfl refs
    (by rw [← matched] at inside; exact inside)

theorem type_congr (agree : ∀ i, K i → ok ((h i).getD .anonymous) = true → h i = h' i)
    {d : Core.Families.Constant} {u : Nat} {cv : ConLeche.ConstantVal} (refs : References K d.type)
    (inside : within ok cv.type = true) (matched : Reserved.matchesType h d u cv = true) :
    Reserved.matchesType h' d u cv = true := by
  simp only [Reserved.matchesType, Bool.and_eq_true, beq_iff_eq] at matched ⊢
  exact ⟨matched.1, named_congr agree refs inside matched.2⟩

/-- A typed slot whose name is in scope has that name in the canonical history. -/
theorem Covered.typed {ids : Assignment} {log : J0.Log} {ds : List Declaration}
    {Γ : Core.Families.Context} (covered : Covered ds) (admitted : Admitted ids log ds Γ)
    {i : Nat} (typed : HasType Γ i) (inside : ids.name i ∈ scope) :
    AllNamed ids i = canonical ds i := by
  obtain ⟨n, entry⟩ := (typeInHistory admitted.reaches i).mp typed
  cases admitted.recorded.named entry
  exact (covered entry inside).symm

end VLean.EndToEnd.ReservedNames.Catalog
