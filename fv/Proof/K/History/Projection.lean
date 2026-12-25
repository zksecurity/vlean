import Proof.K.History.Projection.Origins
import Proof.K.History.Replay

/-! A sublist of an admitted history, admitted on its own, publishes the same
facts at its slots. The sublist can use another order and other proofs of the
theorems. So a derivation about the retained slots can move from the full
context to the smaller one. -/

set_option autoImplicit false
namespace VLean.K
open VLean.Core VLean.Core.Admission VLean.TermAdmission VLean.CoreSoundness.Locality
open Core.Families (Context)
open History.Projection (Owns own total placed typed_iff owner_unique own_scoped)

variable {ds kept : List Declaration} {Γ Δ : Context}

theorem Replay.own {a b : Declaration} (h : Replay a b) :
    History.Projection.own a = History.Projection.own b := by
  cases h <;> rfl

theorem Replay.owns {a b : Declaration} (h : Replay a b) (i : Nat) : Owns a i ↔ Owns b i := by
  simp only [Owns,h.constants]

namespace Projection

/-- A declaration that owns a retained slot has a replay in the retained history. -/
theorem retained (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ)
    {i : Nat} (typed : HasType Δ i) {d : Declaration} (mem : d ∈ ds) (owns : Owns d i) :
    ∃ d' ∈ kept, Replay d d' := by
  obtain ⟨d',keptMem,owns'⟩ := (typed_iff small i).mp typed
  obtain ⟨source,earlier,replay⟩ := inc d' keptMem
  obtain rfl := owner_unique full mem earlier owns ((replay.owns i).mpr owns')
  exact ⟨d',keptMem,replay⟩

/-- A retained slot is typed in the full context. -/
theorem typed (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ)
    {i : Nat} (h : HasType Δ i) : HasType Γ i := by
  obtain ⟨d',mem,owns⟩ := (typed_iff small i).mp h
  obtain ⟨source,earlier,replay⟩ := inc d' mem
  exact (typed_iff full i).mpr ⟨source,earlier,(replay.owns i).mpr owns⟩

private theorem total_eq (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ)
    {i : Nat} (h : HasType Δ i) : total Δ i = total Γ i := by
  obtain ⟨d',mem,owns⟩ := (typed_iff small i).mp h
  obtain ⟨source,earlier,replay⟩ := inc d' mem
  rw [(placed small).total d' mem i owns,
    (placed full).total source earlier i ((replay.owns i).mpr owns),replay.own]

/-- An equation needs only its recursor to be retained. The constructor of a
nested auxiliary equation can belong to another block. -/
theorem recItem (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ) :
    ∀ r j nf k body, HasType Δ r → Γ.2.recItem r j nf k body → Δ.2.recItem r j nf k body := by
  intro r j nf k body h fact
  obtain ⟨d,mem,fact⟩ := ((placed full).recItem r j nf k body).mp fact
  obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).recItem _ _ _ _ _ fact)
  exact ((placed small).recItem r j nf k body).mpr ⟨d',keptMem,replay.own ▸ fact⟩

/-- A constructor and its family are introduced by the same declaration. -/
theorem ctorOf (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ) :
    ∀ k c j, Γ.2.ctorOf k c j → (HasType Δ k ↔ HasType Δ c) := by
  intro k c j fact
  obtain ⟨d,mem,fact⟩ := ((placed full).ctorOf k c j).mp fact
  obtain ⟨ownsCtor,ownsFamily⟩ := (own_scoped d).ctorOf _ _ _ fact
  constructor <;> intro h
  · obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ownsCtor
    exact (typed_iff small c).mpr ⟨d',keptMem,(replay.owns c).mp ownsFamily⟩
  · obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ownsFamily
    exact (typed_iff small k).mpr ⟨d',keptMem,(replay.owns k).mp ownsCtor⟩

/-- The full context and the smaller one agree on the slots typed in the
smaller one. No premise on reserved roles or on the order of `kept` is needed. -/
theorem agreement (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ) :
    History.Locality.Agreement Γ.1 Γ.2 Δ.1 Δ.2 (HasType Δ) where
  kind _ h := congrArg (·.kind) (inc.total_eq full small h)
  natOpClass _ h := congrArg (·.natOpClass) (inc.total_eq full small h)
  eliminator _ h := congrArg (·.eliminator) (inc.total_eq full small h)
  eagerReduce _ h := congrArg (·.eagerReduce) (inc.total_eq full small h)
  natAddress _ h := congrArg (·.natAddress) (inc.total_eq full small h)
  natCtorAddress _ h := congrArg (·.natCtorAddress) (inc.total_eq full small h)
  boolCtorAddress _ h := congrArg (·.boolCtorAddress) (inc.total_eq full small h)
  stringAddress _ h := congrArg (·.stringAddress) (inc.total_eq full small h)
  quotAddress _ h := congrArg (·.quotAddress) (inc.total_eq full small h)
  slotType _ h := congrArg (·.slotType) (inc.total_eq full small h)
  slotPrivate _ h := congrArg (·.slotPrivate) (inc.total_eq full small h)
  universeCount _ h := congrArg (·.universeCount) (inc.total_eq full small h)
  isInd _ h := congrArg (·.isInd) (inc.total_eq full small h)
  exprPrivate e _ := ((placed small).exprPrivate e).trans ((placed full).exprPrivate e).symm
  constType c n t q h fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).constType c n t q).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem (((own_scoped d).typed c).mp ⟨n,t,q,fact⟩)
    exact ((placed small).constType c n t q).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  constValue c v q h fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).constValue c v q).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).constValue _ _ _ fact)
    exact ((placed small).constValue c v q).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  recData c np ni q h fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).recData c np ni q).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).recData _ _ _ _ fact)
    exact ((placed small).recData c np ni q).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  ctorOf k c j h _ fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).ctorOf k c j).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).ctorOf _ _ _ fact).1
    exact ((placed small).ctorOf k c j).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  indData c np ni nc rf h fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).indData c np ni nc rf).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).indData _ _ _ _ _ fact)
    exact ((placed small).indData c np ni nc rf).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  ctorData k np nf q h fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).ctorData k np nf q).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).ctorData _ _ _ _ fact)
    exact ((placed small).ctorData k np nf q).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  recK r n q h fact := by
    obtain ⟨d,mem,fact⟩ := ((placed full).recK r n q).mp fact
    obtain ⟨d',keptMem,replay⟩ := inc.retained full small h mem ((own_scoped d).recK _ _ _ fact)
    exact ((placed small).recK r n q).mpr ⟨d',keptMem,replay.own ▸ fact⟩
  recItem r j nf k body h _ fact := inc.recItem full small r j nf k body h fact

/-- The retained slots form a closed slice of the full context when they
include every typed slot that a literal can name without a constant. That
premise cannot be derived: `ds` can type `Nat` and `kept` can omit it. -/
theorem closed (inc : Projection ds kept) (full : Admits ds Γ) (small : Admits kept Δ)
    (pinned : ∀ c n t q, ImplicitPin Γ.1 c n → Γ.1.constType c n t q → HasType Δ c) :
    Closed Γ.1 Γ.2 (HasType Δ) := by
  have ag := inc.agreement full small
  have terms := History.Closure.termsKept small
  exact {
    type := fun c n t q h fact => terms.type c n t q (ag.constType c n t q h fact)
    value := fun c v q h fact => terms.value c v q (ag.constValue c v q h fact)
    pinned := pinned
    family := inc.ctorOf full small
    rhs := fun r j nf k body h fact => terms.rhs r j nf k body (inc.recItem full small r j nf k body h fact) }

end Projection
end VLean.K
