import Proof.Families.SharedBinders
import Proof.Families.TelescopeModel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem OpensWith.sharePrefix {ann Γ raw t xs ds z} (opening : Opens ann Γ raw 0 t xs ds z)
    (p : Nat) (size : p ≤ xs.length) : Opens ann Γ raw p t xs ds z := by
  generalize eq : 0 = shared at opening
  induction opening generalizing p with
  | nil _ closed =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero size
    exact .nil _ closed
  | @pi t A X B body z d shared xs ds head strip cv ty fresh scope closed inst tail ih =>
    subst shared
    cases p with
    | zero => exact .pi head strip cv ty fresh scope closed inst tail
    | succ p =>
      exact .pi (shared := p+1) head (fun h => nomatch h) cv ty fresh scope closed inst
        (ih p (Nat.le_of_succ_le_succ size) rfl)

theorem OpensWith.takePrefix {ann Γ raw t xs ds z} (opening : Opens ann Γ raw 0 t xs ds z)
    (k : Nat) : ∃ tail, Opens ann Γ raw 0 t (xs.take k) (ds.take k) tail := by
  generalize eq : 0 = shared at opening
  induction opening generalizing k with
  | nil t closed => exact ⟨t,by simpa only [List.take_nil] using OpensWith.nil (annotations := ann) (Γ := Γ) (raw := raw) (typedBinder := true) t closed⟩
  | @pi t A X B body z d shared xs ds head strip cv ty fresh scope closed inst tail ih =>
    subst shared
    cases k with
    | zero => exact ⟨_,.nil _ closed⟩
    | succ k =>
      obtain ⟨u,op⟩ := ih k rfl
      exact ⟨u,.pi head strip cv ty fresh scope closed inst op⟩

theorem SharedLocals.take {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {n : Names} {w : World} {σ : Nat → V} {xs : List Expr}
    (loc : SharedLocals M φ n w σ xs) (p : Nat) : SharedLocals M φ n w σ (xs.take p) := by
  induction p generalizing xs w σ with
  | zero => trivial
  | succ p ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      cases x <;> try contradiction
      case fvar d A => exact ⟨loc.1,fun v hv => ih (loc.2 v hv)⟩

theorem OpensWith.rawDomainBounds {ann Γ t xs ds z} (opening : Opens ann Γ true 0 t xs ds z)
    {V : Type _} [ConLeche.SetTheory V] {n E} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (p bound : Nat) (size : p ≤ xs.length) {w : World} {σ : Nat → V}
    (formed : FormedAt m.M φ n w σ t)
    (sorts : ∀ a ∈ ds.drop p, ∃ l, HasSort Γ a l ∧ (level n l).eval φ ≤ bound) :
    BoundedFields bound p (evalTele m.M φ σ xs.length ConLeche.ρ₀ (term n w.index t)) :=
  (opening.sharePrefix p size).fieldUniverse m ag bound formed
    ((opening.sharedLocals m ag formed).take p) sorts

-- An empty downstream index can collapse a whole telescope to a truth
-- value. Bounds for partial fits therefore come from each domain's check.
theorem OpensWith.openDomainBounds {ann Γ raw t xs ds z} (opening : Opens ann Γ raw 0 t xs ds z)
    {V : Type _} [ConLeche.SetTheory V] {n E} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (p bound : Nat) (size : p ≤ xs.length) {w : World} {σ : Nat → V}
    (formed : FormedAt m.M φ n w σ t)
    (sorts : ∀ a ∈ ds.drop p, ∃ l, HasSort Γ a l ∧ (level n l).eval φ ≤ bound) :
    BoundedFields bound p (openTele m.M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs)) := by
  generalize eq : 0 = shared at opening
  induction opening generalizing w σ p with
  | nil =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero size
    trivial
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have pi := formed.reduce m ag (head.imp_right And.right)
    have domain := pi.domain
    have x := domain.stripped m ag (strip rfl) cv typed
    obtain ⟨equal,next⟩ := pi.openBody m ag x cv fresh.2 scope.2.2.1 inst
    cases p with
    | zero =>
      obtain ⟨l,check,small⟩ := sorts A List.mem_cons_self
      constructor
      · change eval m.M φ σ ConLeche.ρ₀ (term n w.index X) ∈ˢ _
        rw [← equal]
        exact univ_mono small _
          (check.denotation m ag (⟨w.available,w.index,w.depth,w.below,w.ordered⟩ : Reindexing)
            φ σ domain.scope domain.frame domain.leaves).2
      · intro v hv
        exact ih 0 (Nat.zero_le _) (next v hv)
          (fun a ha => sorts a (List.mem_cons_of_mem _ ha)) rfl
    | succ p =>
      intro v hv
      exact ih p (Nat.le_of_succ_le_succ size) (next v hv) sorts rfl

theorem combineDomainBounds {Γ : Context} {ds : List Expr}
    (checked : ∀ a ∈ ds, ∃ l, HasSort Γ a l) :
    ∃ bound : Level, ∀ a ∈ ds, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n bound).eval φ := by
  induction ds with
  | nil => exact ⟨.zero,by simp⟩
  | cons a rest ih =>
    obtain ⟨u,first⟩ := checked a List.mem_cons_self
    obtain ⟨v,others⟩ := ih (fun a h => checked a (List.mem_cons_of_mem _ h))
    refine ⟨.max u v,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact ⟨u,first,fun _ _ => Nat.le_max_left _ _⟩
    · obtain ⟨l,h,bound⟩ := others e inRest
      exact ⟨l,h,fun n φ => Nat.le_trans (bound n φ) (Nat.le_max_right _ _)⟩

end VLean.Core.Families
