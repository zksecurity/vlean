import Proof.K.History.Closure.Ordinary
import Proof.K.History.Closure.Nested
import Proof.TermAdmission.Ownership

/-! Every admitted context is closed under its own references. A slot typed in
the context has a type, and possibly a value, a parent family and equations,
that mention only typed slots. So a derivation in a longer history can be
replayed on the slice typed by an earlier prefix. The proof uses only the
checks of the declaration steps, and no model of the history. -/

set_option autoImplicit false
namespace VLean.K.History
open VLean.Core VLean.Core.Admission VLean.CoreSoundness VLean.CoreSoundness.Locality VLean.TermAdmission
open VLean.Core.Families (Context FamilyStep Closed closedCheckKept)
open Closure

/-- Every published type, value and equation mentions only typed constants. -/
structure Closure.TermsKept (Γ : Context) : Prop where
  type : ∀ c n t q, Γ.1.constType c n t q → Kept (HasType Γ) t
  value : ∀ c v q, Γ.1.constValue c v q → Kept (HasType Γ) v
  rhs : ∀ r j nf k body, Γ.2.recItem r j nf k body → Kept (HasType Γ) body

/-- Publishing one slot keeps the references when its type and value were
checked in the preceding context. -/
theorem Closure.publishKept {Γ : Context} (old : TermsKept Γ) {i ar op : Nat} {t : Expr} {value : Option Expr}
    {k : SlotKind} {eager elim : Bool} {sp : Option StringPin} {qp : Option QuotPin}
    (type : Kept (HasType Γ) t) (body : ∀ v, value = some v → Kept (HasType Γ) v) :
    TermsKept (publish Γ i ar t value k op eager elim sp qp) := by
  have lift : ∀ c, HasType Γ c → HasType (publish Γ i ar t value k op eager elim sp qp) c :=
    fun _ ⟨u,s,q,h⟩ => ⟨u,s,q,.inl h⟩
  refine ⟨?_,?_,fun _ _ _ _ _ h => keptMono lift (old.rhs _ _ _ _ _ h)⟩
  · rintro c n s q (h | ⟨_,_,rfl⟩)
    · exact keptMono lift (old.type _ _ _ _ h)
    · exact keptMono lift type
  · rintro c v q (h | ⟨_,h⟩)
    · exact keptMono lift (old.value _ _ _ h)
    · exact keptMono lift (body v h)

theorem Closure.pointKept {reserved : Point → Prop} {before after : Context} {d : Point}
    (step : PointStep reserved before d after) (old : TermsKept before) : TermsKept after := by
  cases step with
  | admit _ _ closed _ formed bodies =>
    obtain ⟨_,check,_⟩ := formed
    refine publishKept old (closedCheckKept (fun _ => id) check closed.1) ?_
    intro v published
    have body : d.value.body? = some v := by
      cases h : d.value <;> simp_all [PointValue.published?,PointValue.body?]
    obtain ⟨scope,_,typed,_⟩ := bodies v body
    exact closedCheckKept (fun _ => id) typed scope.1

theorem Closure.quotientKept {names : Nat → Option ConLeche.Name} {before after : Context} {d : QuotientEntry}
    (step : QuotientStep names before d after) (old : TermsKept before) : TermsKept after := by
  cases step with
  | admit _ _ _ _ _ _ check =>
    obtain ⟨_,check⟩ := check
    have type := closedCheckKept (fun _ => id) check (by cases d.part <;> rfl)
    rcases d with ⟨i,part,eq,quot,mk⟩
    cases part <;> exact publishKept old type (by simp)

theorem Closure.ordinaryKept {roles : Families.Roles} {ann : Nat → Option Nat} {before after : Context}
    {b : Families.Block} (step : FamilyStep roles ann before b after) (old : TermsKept before) :
    TermsKept after := by
  have members := familyKept step (publishedReceives (roles := roles))
  rw [familyResult step]
  have lift : ∀ c, HasType before c → HasType (Families.published roles before b) c :=
    publishedReceives.prior
  refine ⟨?_,fun _ _ _ h => keptMono lift (old.value _ _ _ h),?_⟩
  · rintro c n t q (h | ⟨e,mem,_,_,rfl⟩)
    · exact keptMono lift (old.type _ _ _ _ h)
    · obtain ⟨m,hm,eq | eq | ⟨d,hd,eq⟩⟩ := entryMember mem
      · exact eq ▸ (members m hm).former
      · exact eq ▸ (members m hm).recursor
      · rw [eq]; exact ((members m hm).ctors d hd).1
  · rintro r j nf k body (h | ⟨m,hm,d,hd,_,_,_,rfl⟩)
    · exact keptMono lift (old.rhs _ _ _ _ _ h)
    · exact ((members m hm).ctors d (List.mem_of_getElem? hd)).2

theorem Closure.nestedKept {roles : Families.Roles} {ann : Nat → Option Nat}
    {groups : List Families.Nested.SourceGroup} {before after : Context} {p : Families.Nested.PublicBlock}
    {src : Families.Nested.PublicCheck.Sources before groups} {w : Families.Nested.PublicCheck.RelaxedWitness}
    (step : Families.Nested.PublicCheck.RelaxedCertificate roles ann groups before p src w after)
    (old : TermsKept before) : TermsKept after := by
  rw [step.publication]
  refine ⟨?_,fun _ _ _ h => keptMono priorPublished (old.value _ _ _ h),?_⟩
  · rintro c n t q ((h | ⟨e,mem,_,_,rfl⟩) | ⟨_,r,mem,_,_,rfl⟩)
    · exact keptMono priorPublished (old.type _ _ _ _ h)
    · exact nestedConstantKept step (List.mem_append_left _ (List.mem_map_of_mem mem))
    · exact nestedConstantKept step (List.mem_append_right _ (List.mem_map_of_mem mem))
  · intro r j nf k body h
    rcases Families.RelaxedPrefixReferences.relaxedRecItemKept step h with h | h
    · exact keptMono priorPublished (old.rhs _ _ _ _ _ h)
    · exact h

theorem Closure.termsKept {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ) : TermsKept Γ := by
  induction ok with
  | empty => constructor <;> intros <;> contradiction
  | point _ _ step ih => exact pointKept step ih
  | quotient _ _ step ih => exact quotientKept step ih
  | family _ _ _ _ step ih => exact ordinaryKept step ih
  | nested _ _ _ step ih => exact nestedKept step ih

/-- The typed slots of an admitted context form a closed slice of it. -/
theorem closed_of_admits {ds Γ} (ok : Core.Admission.Admits ds Γ) :
    CoreSoundness.Locality.Closed Γ.1 Γ.2 (TermAdmission.HasType Γ) := by
  have kept := termsKept ok
  have owners := (owned ok).1
  exact {
    type := fun c n t q _ h => kept.type c n t q h
    value := fun c v q _ h => kept.value c v q h
    pinned := fun _ _ _ _ _ h => ⟨_,_,_,h⟩
    family := fun k c j h => ⟨fun _ => (owners.ctorOf k c j h).2,fun _ => (owners.ctorOf k c j h).1⟩
    rhs := fun r j nf k body _ h => kept.rhs r j nf k body h }

end VLean.K.History
