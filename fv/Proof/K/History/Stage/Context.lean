import Proof.K.History.Temporary
import Proof.K.History.Closure

/-! A staged family checks its types using the total columns of all slots.
The partial declaration tables still describe the earlier history. In
particular, assigning a type to a former cannot reveal its recursor. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl Core Core.Admission Core.Families TermAdmission
open CoreSoundness.Locality (Kept)
open Closure (Receives familyKept entryMember)

noncomputable def base (Γ : Context) (ids : Assignment) (params : Array F) (log : J0.Log)
    (arity : Nat → Nat) : Context :=
  let obs := temporary Γ ids params log arity
  ({obs.1 with recData := Γ.1.recData},
    {Γ.2 with universeCount := obs.2.universeCount, isInd := obs.2.isInd})

def Scope (Γ : Context) (B : Core.Families.Block) (i : Nat) : Prop :=
  HasType Γ i ∨ ∃ e ∈ B.entries, e.constant.index = i

variable {Γ : Context} {ids : Assignment} {params : Array F} {log : J0.Log}
  {arity : Nat → Nat} {B : Core.Families.Block} {ds : List Declaration} {roles : Roles}
  {ann : Nat → Option Nat} {es : List Core.Families.Entry}

local notation "Δ" => (base Γ ids params log arity)

theorem receives : Receives (Scope Γ B) Δ B :=
  ⟨fun _ h => .inl h, fun e he => .inr ⟨e, he, rfl⟩⟩

theorem agree (Γ : Context) (ids : Assignment) (params : Array F) (log : J0.Log)
    (arity : Nat → Nat) (B : Core.Families.Block) (roles : Roles) (es : List Core.Families.Entry) :
    let source := withTypes (base Γ ids params log arity) B roles es
    let target := withTypes Γ B roles es
    Locality.Agreement source.1 source.2 target.1 target.2 (Scope Γ B) := by
  intro source target
  have split : ∀ i, Scope Γ B i → HasType Γ i ∨
      ∃ e, B.entries.find? (fun x => x.constant.index == i) = some e := by
    rintro i (old | ⟨e, he, rfl⟩)
    · exact .inl old
    right
    cases found : B.entries.find? (fun x => x.constant.index == e.constant.index) with
    | some x => exact ⟨x, rfl⟩
    | none => exact absurd (List.find?_eq_none.mp found e he) (by simp)
  constructor
  all_goals try first | (intros; rfl) | (intros; assumption)
  all_goals
    intro i hi
    rcases split i hi with old | ⟨e, found⟩
    · simp only [source, target, withTypes, base, temporary, ite_eq_left old]
    · simp [source, target, withTypes, found]

theorem closed (ok : Admits ds Γ) {after : Context} (step : FamilyStep roles ann Δ B after)
    (inside : ∀ e ∈ es, e ∈ B.entries) :
    let s := withTypes Δ B roles es
    CoreSoundness.Locality.Closed s.1 s.2 (Scope Γ B) := by
  intro s
  have prior := Closure.termsKept ok
  have lift : ∀ i, HasType Γ i → Scope Γ B i := fun _ h => .inl h
  have kept := familyKept step receives
  have own := (owned ok).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro i n t q _ (old | ⟨e, he, _, _, rfl⟩)
    · exact keepsMore lift (prior.type _ _ _ _ old)
    obtain ⟨m, hm, eq | eq | ⟨k, hk, eq⟩⟩ := entryMember (inside e he)
    · rw [eq]; exact (kept _ hm).former
    · rw [eq]; exact (kept _ hm).recursor
    · rw [eq]; exact ((kept _ hm).ctors k hk).1
  · exact fun _ _ _ _ h => keepsMore lift (prior.value _ _ _ h)
  · rintro i n t q _ (old | ⟨e, he, eq, _⟩)
    · exact .inl ⟨_, _, _, old⟩
    · exact .inr ⟨_, inside _ he, eq⟩
  · intro k i j h
    exact ⟨fun _ => .inl (own.ctorOf k i j h).2, fun _ => .inl (own.ctorOf k i j h).1⟩
  · exact fun _ _ _ _ _ _ h => keepsMore lift (prior.rhs _ _ _ _ _ h)

end VLean.K.History.Stage
