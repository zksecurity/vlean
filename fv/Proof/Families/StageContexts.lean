import Spec.Rules.Families
import Proof.CoreSoundness.LocalFull
import Proof.TermAdmission.Publication

set_option autoImplicit false
namespace VLean.Core.Families
-- Reusing the same block columns does not change any observation.
theorem columnsStage (Γ : Context) (b : Block) (roles : Roles) (es : List Entry) :
    withTypes (withColumns Γ b roles) b roles es = withTypes Γ b roles es := by
  rcases Γ with ⟨s,t⟩
  unfold withColumns withTypes
  dsimp only
  congr 3
  all_goals funext i
  all_goals cases hit : b.entries.find? (fun e => e.constant.index == i) <;> simp [hit]

theorem emptyStage (Γ : Context) (b : Block) (roles : Roles) :
    withTypes Γ b roles [] = withColumns Γ b roles := by
  unfold withColumns withTypes
  simp

open CoreSoundness.Locality VLean.TermAdmission

theorem restrictStage {Γ : Context} {b : Block} {roles : Roles} {es visible : List Entry} {K : Nat → Prop}
    (own : OwnersTyped Γ) (prior : ∀ c, HasType Γ c → K c)
    (visibleExactly : ∀ e, e ∈ visible ↔ e ∈ es ∧ K e.constant.index) :
    let large := withTypes Γ b roles es
    (source large.1 K,tables large.2 K) = withTypes Γ b roles visible := by
  have ty (c n : Nat) (t : Expr) (q : Nat) :
      (K c ∧ (Γ.1.constType c n t q ∨ ∃ e ∈ es, e.constant.index = c ∧ e.universes = n ∧ e.constant.type = t)) ↔
      (Γ.1.constType c n t q ∨ ∃ e ∈ visible, e.constant.index = c ∧ e.universes = n ∧ e.constant.type = t) := by
    constructor
    · rintro ⟨keep,old | ⟨e,he,rfl,rfl,rfl⟩⟩
      · exact Or.inl old
      · exact Or.inr ⟨e,(visibleExactly e).mpr ⟨he,keep⟩,rfl,rfl,rfl⟩
    · rintro (old | ⟨e,he,rfl,rfl,rfl⟩)
      · exact ⟨prior _ (own.constType _ _ _ _ old),Or.inl old⟩
      · have ⟨he,k⟩ := (visibleExactly e).mp he
        exact ⟨k,Or.inr ⟨e,he,rfl,rfl,rfl⟩⟩
  have v c e q : (K c ∧ Γ.1.constValue c e q) ↔ Γ.1.constValue c e q :=
    and_iff_right_of_imp (fun h => prior _ (own.constValue _ _ _ h))
  have r c p i q : (K c ∧ Γ.1.recData c p i q) ↔ Γ.1.recData c p i q :=
    and_iff_right_of_imp (fun h => prior _ (own.recData _ _ _ _ h))
  have lk k c j : (K k ∧ K c ∧ Γ.2.ctorOf k c j) ↔ Γ.2.ctorOf k c j := by
    constructor
    · exact fun h => h.2.2
    · intro read
      obtain ⟨ctor,former⟩ := own.ctorOf _ _ _ read
      exact ⟨prior _ ctor,prior _ former,read⟩
  have i c p x j rf : (K c ∧ Γ.2.indData c p x j rf) ↔ Γ.2.indData c p x j rf :=
    and_iff_right_of_imp (fun h => prior _ (own.indData _ _ _ _ _ h))
  have c k p f q : (K k ∧ Γ.2.ctorData k p f q) ↔ Γ.2.ctorData k p f q :=
    and_iff_right_of_imp (fun h => prior _ (own.ctorData _ _ _ _ h))
  have flag rId p q : (K rId ∧ Γ.2.recK rId p q) ↔ Γ.2.recK rId p q :=
    and_iff_right_of_imp (fun h => prior _ (own.recK _ _ _ h))
  have item rId j f k body :
      (K rId ∧ K k ∧ Γ.2.recItem rId j f k body) ↔ Γ.2.recItem rId j f k body := by
    constructor
    · exact fun h => h.2.2
    · intro read
      obtain ⟨hr,hk⟩ := own.recItem _ _ _ _ _ read
      exact ⟨prior _ hr,prior _ hk,read⟩
  rcases Γ with ⟨s,ds⟩
  unfold withTypes source tables
  dsimp only
  congr 3 <;> funext <;> first
  | exact propext (ty ..)
  | exact propext (v ..)
  | exact propext (r ..)
  | exact propext (lk ..)
  | exact propext (i ..)
  | exact propext (c ..)
  | exact propext (flag ..)
  | exact propext (item ..)

theorem keepsMore {A K : Nat → Prop} (sub : ∀ i, A i → K i) {t : Expr} (h : Kept A t) : Kept K t := by
  induction t <;> simp_all [Kept]

theorem stageClosed {Γ : Context} {b : Block} {roles : Roles} {es : List Entry} {A K : Nat → Prop}
    (own : OwnersTyped Γ) (closed : CoreSoundness.Locality.Closed Γ.1 Γ.2 A) (prior : ∀ c, HasType Γ c → A c)
    (sub : ∀ c, A c → K c)
    (types : ∀ e ∈ es, K e.constant.index → Kept K e.constant.type)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (inside : ∀ e ∈ es, e ∈ b.entries) :
    let G := withTypes Γ b roles es
    CoreSoundness.Locality.Closed G.1 G.2 K := by
  intro G
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro c n t q k hit
    rcases hit with old | ⟨e,he,rfl,rfl,rfl⟩
    · exact keepsMore sub (closed.type _ _ _ _ (prior _ (own.constType _ _ _ _ old)) old)
    · exact types e he k
  · intro c v q _ hit
    exact keepsMore sub (closed.value _ _ _ (prior _ (own.constValue _ _ _ hit)) hit)
  · intro c n t q pin hit
    rcases hit with old | ⟨e,mem,rfl,rfl,rfl⟩
    · exact sub _ (prior _ (own.constType _ _ _ _ old))
    · cases hv : b.entries.find? (fun v => v.constant.index == e.constant.index) with
      | none => exact ((List.find?_eq_none.mp hv) e (inside e mem) (by simp)).elim
      | some v =>
        have none := ordinary v (List.mem_of_find?_eq_some hv)
        simp [ImplicitPin,G,withTypes,withColumns,hv,none] at pin
  · intro k c j hit
    obtain ⟨hk,hc⟩ := own.ctorOf _ _ _ hit
    exact ⟨fun _ => sub _ (prior _ hc),fun _ => sub _ (prior _ hk)⟩
  · intro r j nf k rhs _ hit
    exact keepsMore sub (closed.rhs _ _ _ _ _ (prior _ (own.recItem _ _ _ _ _ hit).1) hit)

theorem columnsPublished (Γ : Context) (b : Block) (roles : Roles) :
    published roles (withColumns Γ b roles) b = published roles Γ b := by
  unfold published
  rw [columnsStage]

theorem columnsFixed {Γ : Context} {b : Block} {roles : Roles}
    (fixed : withColumns Γ b roles = Γ) : withTypes Γ b roles [] = Γ :=
  (emptyStage Γ b roles).trans fixed

theorem columnsIdempotent (Γ : Context) (b : Block) (roles : Roles) :
    withColumns (withColumns Γ b roles) b roles = withColumns Γ b roles := by
  rw [← emptyStage (withColumns Γ b roles),columnsStage,emptyStage]

end VLean.Core.Families
