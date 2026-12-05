import ConLeche.Model.Env.Lfp

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- At fixed universes, a direct constructor has either no field, one
field independent of the family, or one field in the current carrier. -/
inductive DirectFitView (V : Type _) where
  | nullary
  | field (type : V)
  | recursive

variable {V : Type _} [ConLeche.SetTheory V]

def DirectFitView.fits (view : DirectFitView V) (carrier : V) (args : List V) : Prop :=
  match view with
  | .nullary => args = []
  | .field type => ∃ a, args = [a] ∧ a ∈ˢ type
  | .recursive => ∃ a, args = [a] ∧ a ∈ˢ carrier

/-- A direct constructor's fit depends on at most one element of one
fixed-point fibre. For a recursive constructor it is exactly its field.
The accessibility bound is a singleton, independent of the candidate. -/
theorem directFitAccessible (D : LfpDatum V) (φ : ConLeche.Name → Nat) (ps : List V)
    (one : D.N = 1) (noIdx : D.nIdx 0 = 0)
    (root : V) (inRoot : root ∈ˢ D.idx φ ps 0) (views : Nat → DirectFitView V)
    (read : ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ps) X → ∀ j, j < D.nctors 0 → ∀ fs,
      FitsS (D.fields φ 0 j ps (D.holes φ ps X)) fs ↔ (views j).fits (app (X 0) root) fs)
    (fixedResult : ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ps) X → ∀ j, j < D.nctors 0 → ∀ fs,
      (D.resIdx φ 0 j ps (D.holes φ ps X) fs).length = 0) :
    ∃ A, A ∈ˢ (tg (D.w φ) : V) ∧ D.FitAcc φ ps A := by
  refine ⟨unitSet,unitSet_mem_tg _,?_⟩
  intro X hx c hc t j fs hf
  obtain rfl : c = 0 := by omega
  have fit := (read X hx j hf.1 fs).mp hf.2.1
  have rebuild (Y) (hy : InTupleSpace (D.w φ) D.N (D.idx φ ps) Y)
      (fy : (views j).fits (app (Y 0) root) fs) : D.HFits φ ps Y t 0 j fs := by
    refine ⟨hf.1,(read Y hy j hf.1 fs).mpr fy,(fixedResult Y hy j hf.1 fs).trans noIdx.symm,?_⟩
    intro i hi
    omega
  cases view : views j with
  | nullary | field =>
    refine ⟨empty,fun _ => (0,root,empty),empty_subset _,fun a ha => (not_mem_empty a ha).elim,?_⟩
    intro Y hy _
    apply rebuild Y hy
    simpa only [view,DirectFitView.fits] using fit
  | recursive =>
    rw [view] at fit
    obtain ⟨a,rfl,mem⟩ := fit
    refine ⟨unitSet,fun _ => (0,root,a),fun _ h => h,fun _ _ => ⟨by omega,inRoot,mem⟩,?_⟩
    intro Y hy deps
    apply rebuild Y hy
    rw [view]
    exact ⟨a,rfl,(deps pt pt_mem_unitSet).2.2⟩

/-- The carrier of an unindexed former reads the distinguished empty-tuple
fibre. A recursive field can read that fibre even before X is a fixed point. -/
theorem directEmptyIndex (D : LfpDatum V) (φ : ConLeche.Name → Nat) (ps : List V)
    (X : Nat → V) (noIdx : D.nIdx 0 = 0) :
    (unitAt (D.u 0 φ) : V) ∈ˢ D.idx φ ps 0 ∧
      D.holeVal φ ps X 0 = app (X 0) (unitAt (D.u 0 φ)) := by
  constructor
  · have eq (k : Nat) (T : TeleS V k) (h : k = 0) :
        towerSet (D.u 0 φ) T = unitSetAt (D.u 0 φ) := by
      subst k
      rw [TeleS.eq_nil T,towerSet_nil]
    change (unitAt (D.u 0 φ) : V) ∈ˢ towerSet (D.u 0 φ) (D.ids 0 φ ps)
    rw [eq _ _ noIdx]
    exact unitAt_mem_unitSetAt _
  · have eq (k : Nat) (T : TeleS V k) (h : k = 0) :
        (lamTele T fun is => app (X 0) (ptAt (D.u 0 φ) (mkTower is))) = app (X 0) (unitAt (D.u 0 φ)) := by
      subst k
      rw [TeleS.eq_nil T,lamTele_nil]
      rfl
    exact eq _ _ noIdx

theorem directHoleRead (D : LfpDatum V) (φ : ConLeche.Name → Nat) (X : Nat → V)
    (one : D.k = 1) (noIdx : D.nIdx 0 = 0) :
    crestVal [] (D.holes φ [] X) 0 = app (X 0) (unitAt (D.u 0 φ)) := by
  change (((List.range D.k).map (D.holeVal φ [] X)).getD 0 empty) = _
  rw [one]
  exact (directEmptyIndex D φ [] X noIdx).2

end VLean.Core.Families
