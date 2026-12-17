inductive Indexed : Bool → Type where
  | only : Indexed true

structure Field where
  access : (b : Bool) → Indexed b → Bool

noncomputable abbrev foldedMatch (b : Bool) (x : Indexed b) : Bool :=
  Indexed.rec (motive := fun _ _ => Bool) true x

noncomputable def packed : Field := ⟨fun b x => foldedMatch b x⟩

theorem projection_keeps_match_folded (b : Bool) (x : Indexed b) :
    packed.access b x = foldedMatch b x :=
  @Eq.refl Bool (packed.access b x)

theorem folded_match_equals_projection (b : Bool) (x : Indexed b) :
    foldedMatch b x = packed.access b x :=
  @Eq.refl Bool (foldedMatch b x)
