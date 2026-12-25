import Proof.K.History.Locality.Family
import Proof.K.History.Locality.Witness
import Proof.Families.MutualPropExample
import Proof.TermAdmission.NatWitnessTrueFamily

/-! The premises of the family transfer are satisfiable by contexts that differ
outside the slice. For a step whose block lies in the slice, the premises at
the three stages follow from those before the block. -/

set_option autoImplicit false
namespace VLean.K.History.Locality.FamilyExample
open Core Core.Families Core.Families.Example
open CoreSoundness.Locality (Closed ImplicitPin Kept)
open TermAdmission (HasType)
open Closure (Receives MemberKept familyKept entryMember)

variable {K : Nat → Prop} {Γ Δ : Context} {roles : Roles} {ann : Nat → Option Nat} {b : Block}

theorem agreeTypes (ag : Agreement Γ.1 Γ.2 Δ.1 Δ.2 K) (es : List Entry) :
    Agreement (withTypes Γ b roles es).1 (withTypes Γ b roles es).2
      (withTypes Δ b roles es).1 (withTypes Δ b roles es).2 K where
  kind c k := congrArg (Option.getD _) (ag.kind c k)
  natOpClass c k := congrArg (Option.getD _) (ag.natOpClass c k)
  eliminator c k := congrArg (Option.getD _) (ag.eliminator c k)
  eagerReduce c k := congrArg (Option.getD _) (ag.eagerReduce c k)
  natAddress c k := congrArg (Option.getD _) (ag.natAddress c k)
  natCtorAddress c k := congrArg (Option.getD _) (ag.natCtorAddress c k)
  boolCtorAddress c k := congrArg (Option.getD _) (ag.boolCtorAddress c k)
  stringAddress c k := congrArg (Option.getD _) (ag.stringAddress c k)
  quotAddress c k := congrArg (Option.getD _) (ag.quotAddress c k)
  slotType c k := congrArg (Option.getD _) (ag.slotType c k)
  slotPrivate c k := congrArg (Option.getD _) (ag.slotPrivate c k)
  universeCount c k := congrArg (Option.getD _) (ag.universeCount c k)
  isInd c k := congrArg (Option.getD _) (ag.isInd c k)
  exprPrivate := ag.exprPrivate
  constType c n e p k h := h.imp_left (ag.constType c n e p k)
  constValue := ag.constValue
  recData := ag.recData
  ctorOf := ag.ctorOf
  indData := ag.indData
  ctorData := ag.ctorData
  recK := ag.recK
  recItem := ag.recItem

theorem agreeColumns (ag : Agreement Γ.1 Γ.2 Δ.1 Δ.2 K) :
    Agreement (withColumns Γ b roles).1 (withColumns Γ b roles).2
      (withColumns Δ b roles).1 (withColumns Δ b roles).2 K :=
  { agreeTypes (b := b) (roles := roles) ag [] with constType := ag.constType }

/-- The block changes the address observations of its own slots only. -/
theorem pinBefore (inside : ∀ e ∈ b.entries, K e.constant.index) {es : List Entry} {c n : Nat}
    (pin : ImplicitPin (withTypes Γ b roles es).1 c n) : K c ∨ ImplicitPin Γ.1 c n := by
  cases hit : b.entries.find? (fun e => e.constant.index == c) with
  | some e =>
    have eq : e.constant.index = c := by simpa using List.find?_some hit
    exact .inl (eq ▸ inside e (List.mem_of_find?_eq_some hit))
  | none => exact .inr (by simpa only [ImplicitPin, withTypes, hit, Option.map_none, Option.getD_none] using pin)

theorem closedTypes (closed : Closed Γ.1 Γ.2 K) (inside : ∀ e ∈ b.entries, K e.constant.index)
    {es : List Entry} (types : ∀ e ∈ es, K e.constant.index ∧ Kept K e.constant.type) :
    Closed (withTypes Γ b roles es).1 (withTypes Γ b roles es).2 K where
  type c n t q k h := h.elim (closed.type c n t q k) fun ⟨e, mem, _, _, same⟩ => same ▸ (types e mem).2
  value := closed.value
  pinned c n t q pin h := (pinBefore inside pin).elim id fun pin =>
    h.elim (closed.pinned c n t q pin) fun ⟨e, mem, same, _, _⟩ => same ▸ (types e mem).1
  family := closed.family
  rhs := closed.rhs

theorem closedColumns (closed : Closed Γ.1 Γ.2 K) (inside : ∀ e ∈ b.entries, K e.constant.index) :
    Closed (withColumns Γ b roles).1 (withColumns Γ b roles).2 K where
  type := closed.type
  value := closed.value
  pinned c n t q pin h := (pinBefore (es := []) (Γ := Γ) (roles := roles) inside pin).elim id
    fun pin => closed.pinned c n t q pin h
  family := closed.family
  rhs := closed.rhs

/-- The premises at the three stages follow from those before the block. -/
theorem sliceOfBase {after : Context} (base : Transfer K Γ Δ) (receives : Receives K Γ b)
    (step : FamilyStep roles ann Γ b after) : FamilySlice K roles Γ Δ b := by
  have kept := familyKept step receives
  have types : ∀ e ∈ b.entries, K e.constant.index ∧ Kept K e.constant.type := by
    intro e mem
    refine ⟨receives.entries e mem, ?_⟩
    obtain ⟨m, hm, eq | eq | ⟨c, hc, eq⟩⟩ := entryMember mem
    · exact eq ▸ (kept m hm).former
    · exact eq ▸ (kept m hm).recursor
    · rw [eq]; exact ((kept m hm).ctors c hc).1
  have closed := closedColumns (roles := roles) base.closed receives.entries
  have agree := agreeColumns (b := b) (roles := roles) base.agree
  exact ⟨receives, ⟨closed, agree⟩,
    ⟨closedTypes closed receives.entries fun e mem =>
      types e (List.mem_append_left _ (List.mem_append_left _ mem)), agreeTypes agree _⟩,
    ⟨closedTypes closed receives.entries types, agreeTypes agree _⟩⟩

/-! ### Contexts that differ at slot 9 -/

def keep (c : Nat) : Prop := c ≠ 9
instance : DecidablePred keep := fun c => inferInstanceAs (Decidable (c ≠ 9))

/-- Slot 9 carries a kind, a class and an address, but no type. -/
def before : Context := ({ Admission.empty.1 with
    kind := fun c => if c = 9 then .recursorSlot else .other
    natOpClass := fun c => if c = 9 then 15 else 0
    natAddress := fun c => c == 9 }, Admission.empty.2)

/-- A context in which every slot has a type and is an inductive type. -/
def other : Context := ({ Admission.empty.1 with
    kind := fun _ => .definition
    constType := fun _ n t p => n = 0 ∧ t = .sort .zero ∧ p = 0 },
  { Admission.empty.2 with isInd := fun _ => true })

/-- The earlier context, except that slot 9 comes from `other`. -/
def target (Γ : Context) : Context := (splice Γ.1 other.1 keep, spliceTables Γ.2 other.2 keep)

theorem baseTransfer (types : ∀ c n t q, ¬Γ.1.constType c n t q) (values : ∀ c v q, ¬Γ.1.constValue c v q)
    (parents : ∀ k c j, ¬Γ.2.ctorOf k c j) (rules : ∀ r j nf k body, ¬Γ.2.recItem r j nf k body) :
    Transfer keep Γ (target Γ) where
  closed :=
    { type := fun _ _ _ _ _ h => (types _ _ _ _ h).elim
      value := fun _ _ _ _ h => (values _ _ _ h).elim
      pinned := fun _ _ _ _ _ h => (types _ _ _ _ h).elim
      family := fun _ _ _ h => (parents _ _ _ h).elim
      rhs := fun _ _ _ _ _ _ h => (rules _ _ _ _ _ h).elim }
  agree := Agreement.splice Γ.1 other.1 Γ.2 other.2 keep

/-- The block of `True` is checked with untyped observations at slot 9. The
target gives the slot another kind, class and address, and a type. -/
theorem trueStep :
    FamilySlice keep roles before (target before) TermAdmission.NatTrueFamily.block ∧
    (target before).1.kind 9 ≠ before.1.kind 9 ∧
    (target before).1.natOpClass 9 ≠ before.1.natOpClass 9 ∧
    (target before).1.natAddress 9 ≠ before.1.natAddress 9 ∧
    HasType (target before) 9 ∧ ¬HasType before 9 ∧
    FamilyStep roles ann (target before) TermAdmission.NatTrueFamily.block
      (published roles (target before) TermAdmission.NatTrueFamily.block) := by
  have step := TermAdmission.NatTrueFamily.familyStep before roles ann
  have slice : FamilySlice keep roles before (target before) TermAdmission.NatTrueFamily.block :=
    sliceOfBase (baseTransfer (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h)) ⟨fun _ ⟨_, _, _, h⟩ => h.elim, by unfold keep; decide⟩ step
  exact ⟨slice, by simp [target, splice, keep, before, other],
    by simp [target, splice, keep, before, other, Admission.empty],
    by simp [target, splice, keep, before, other, Admission.empty], ⟨0, .sort .zero, 0, rfl, rfl, rfl⟩,
    fun ⟨_, _, _, h⟩ => h, familyStep slice step⟩

/-- A recursive mutual block admitted after the empty history also forms before
a target that types slot 9. -/
theorem mutualStep :
    FamilySlice keep MutualProp.historyRoles Admission.empty (target Admission.empty)
      MutualProp.block ∧
    HasType (target Admission.empty) 9 ∧
    FamilyStep MutualProp.historyRoles MutualProp.historyAnnotations (target Admission.empty)
      MutualProp.block
      (published MutualProp.historyRoles (target Admission.empty) MutualProp.block) := by
  have step := MutualProp.step
  have slice : FamilySlice keep MutualProp.historyRoles Admission.empty (target Admission.empty)
      MutualProp.block :=
    sliceOfBase (baseTransfer (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h)) ⟨fun _ ⟨_, _, _, h⟩ => h.elim, by unfold keep; decide⟩ step
  exact ⟨slice, ⟨0, .sort .zero, 0, rfl, rfl, rfl⟩, familyStep slice step⟩

end VLean.K.History.Locality.FamilyExample
