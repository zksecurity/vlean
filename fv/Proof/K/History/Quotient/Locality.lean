import Proof.K.History.Locality
import Proof.Families.PrefixReferences

/-! A quotient declaration checked with extra observations about later
slots can be published in the earlier context. The type template is
closed, so its check retains exactly the constants which it mentions.
In particular Quot and Quot.mk have already been declared when the later
members refer to them. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Admission TermAdmission
open Core.Admission.QuotientPackage (template)
open Core.Families (Context)
open CoreSoundness.Locality (Closed Kept)

theorem template_closed (e f m : Nat) (p : QuotientPackage.Part) : (template e f m p).fvb = 0 := by
  cases p <;> rfl

variable {Γ Δ : Context} {keep : Nat → Prop} {d : QuotientEntry}
  {read known : Nat → Option ConLeche.Name}

/-- The member type mentions Quot in every part but the first. -/
theorem former_kept (h : Kept keep (template d.eqIndex d.former d.ctor d.part))
    (part : d.part ≠ .former) : keep d.former := by
  cases p : d.part <;> rw [p] at h part <;>
    simp_all [template, QuotientPackage.TemplateSyntax.bindCarrierAndRelation,
      QuotientPackage.TemplateSyntax.quotientAt, QuotientPackage.TemplateSyntax.product,
      QuotientPackage.TemplateSyntax.applyTerm, Kept]

theorem ctor_kept (h : Kept keep (template d.eqIndex d.former d.ctor d.part))
    (part : d.part = .ind) : keep d.ctor := by
  rw [part] at h
  simp_all [template, QuotientPackage.TemplateSyntax.bindCarrierAndRelation,
    QuotientPackage.TemplateSyntax.product, QuotientPackage.TemplateSyntax.applyTerm, Kept]

/-- Replay every premise in the earlier context. The names of the
dependencies need only be right at slots with a published type. -/
theorem quotientStep (cl : Closed Δ.1 Δ.2 keep)
    (ag : Agreement Δ.1 Δ.2 Γ.1 Γ.2 keep)
    (typed : ∀ i, HasType Δ i → keep i) (fresh : Fresh Γ d.index)
    (names : ∀ {i n}, keep i → n ∈ Reserved.protectedNames → read i = some n → known i = some n)
    (step : QuotientStep read Δ d (publishQuotient Δ d)) :
    QuotientStep known Γ d (publishQuotient Γ d) := by
  cases step with
  | admit _ ind eqName eqType former ctor formation lift =>
    obtain ⟨t, check⟩ := formation
    have subject := Families.closedCheckKept typed check (template_closed ..)
    obtain ⟨q, eqType⟩ := eqType
    have eqKept := typed _ ⟨_, _, _, eqType⟩
    refine .admit fresh ((ag.isInd _ eqKept).trans ind) (names eqKept (by decide) eqName)
      ⟨q, ag.constType _ _ _ _ eqKept eqType⟩
      (fun p => names (former_kept subject p) (by decide) (former p))
      (fun p => names (ctor_kept subject p) (by decide) (ctor p))
      ⟨t, (replayChecked cl ag (f := .check _ t) check subject).2⟩ ?_
    intro p
    obtain ⟨name, kind, rank, ty⟩ := lift p
    have kept := typed _ ⟨_, _, _, ty⟩
    refine ⟨names kept (by decide) name, (ag.kind _ kept).trans kind, rank, ?_⟩
    rw [ag.slotType _ kept]
    exact ag.constType _ _ _ _ kept ty

end VLean.K.History.Locality
