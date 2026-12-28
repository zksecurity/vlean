import Proof.EndToEnd.Selection.Nested.Names
import Proof.EndToEnd.Selection.Nested.Sources
import Proof.EndToEnd.Selection.Nested.Generator

/-! The restricted source table of a nested block as a view. A lookup at an
available name finds the same record in both tables, since an entry of the
block's own slots would be typed in the preceding context. The records mention
only available names, and a family is available with its whole group. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Admission TermAdmission
open Core.Families (Context)
open Core.Families.Nested (PublicBlock)
open Core.Families.Nested.PublicCheck (indexNames)
open FamilySoundness.NestedSourcesBridge (env_find_entry entry_find)

variable {prior kept : List Declaration} {Γ Δ : Context} {p : PublicBlock}
  {src : Core.Families.Nested.PublicCheck.Sources Γ (sourceGroups prior)}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ (sourceGroups kept)}

open Classical in
/-- A record found at an available name comes from an entry of both tables. -/
private theorem available_entry (fresh : ∀ c ∈ p.constants, Fresh Γ c.index)
    (filter : dst.entries = src.entries.filter (fun e => decide (HasType Δ e.index)))
    {c : ConLeche.Name} {ci : ConLeche.ConstantInfo} (available : AvailableName Δ p c)
    (found : src.environment.find? c = some ci) :
    ∃ e ∈ dst.entries, ci = e.record ∧ c = indexNames.constant e.index := by
  obtain ⟨e, mem, record, rfl⟩ := env_find_entry src found
  refine ⟨e, ?_, record, rfl⟩
  rw [filter]
  refine List.mem_filter.mpr ⟨mem, decide_eq_true ?_⟩
  refine (name_slot.mp available).resolve_right ?_
  rintro ⟨own, inside, eq⟩
  obtain ⟨⟨q, type⟩, _⟩ := src.valid e mem
  exact fresh own inside _ _ _ (eq ▸ type)

private theorem scope_typed {e : VLean.Expr}
    (h : CoreSoundness.Locality.Kept (HasType Δ) e) :
    CoreSoundness.Locality.Kept (Scope (HasType Δ) p) e :=
  K.History.Closure.keptMono (fun _ => .inl) h

set_option linter.unusedVariables false in
open Classical in
/-- **The restricted table agrees with the full one at every available name,
and its records mention only available names.** -/
theorem source_view (old : Admits prior Γ) (small : Admits kept Δ)
    (shared : FamilyTransfer.Shared Γ Δ) (fresh : ∀ c ∈ p.constants, Fresh Γ c.index)
    (filter : dst.entries = src.entries.filter (fun e => decide (HasType Δ e.index)))
    (types : ∀ i u t q, Δ.1.constType i u t q → Literal.Safe Δ.1 t)
    (values : ∀ i v q, Δ.1.constValue i v q → Literal.Safe Δ.1 v) :
    ViewMoves (AvailableName Δ p) src.environment dst.environment := by
  refine ⟨fun c available => ?_, fun c ci available found => ?_,
    fun c cv body hint available found => ?_⟩
  · cases found : src.environment.find? c with
    | some ci =>
      obtain ⟨e, mem, rfl, rfl⟩ := available_entry fresh filter available found
      exact entry_find dst mem
    | none =>
      cases other : dst.environment.find? c with
      | none => rfl
      | some ci =>
        obtain ⟨e, mem, _, rfl⟩ := env_find_entry dst other
        rw [entry_find src (List.mem_filter.mp (filter ▸ mem)).1] at found
        cases found
  · obtain ⟨e, mem, rfl, _⟩ := available_entry fresh filter available found
    obtain ⟨⟨q, type⟩, _⟩ := dst.valid e mem
    rw [FamilySoundness.NestedSourcesBridge.record_value]
    exact fits_encode (scope_typed (shared.target.type _ _ _ _ type)) (types _ _ _ _ type)
  · obtain ⟨e, mem, record, _⟩ := available_entry fresh filter available found
    obtain ⟨_, _, rest⟩ := dst.valid e mem
    cases e with
    | typeOnly | former | ctor => cases record
    | «alias» i target u =>
      obtain ⟨_, _, _, q, _, value⟩ := rest
      cases record
      exact name_slot.mpr (.inl (shared.target.value _ _ _ value))
    | definition i arity type body =>
      obtain ⟨_, _, _, _, q, _, value⟩ := rest
      cases record
      exact fits_encode (scope_typed (shared.target.value _ _ _ value)) (values _ _ _ value)

set_option linter.unusedVariables false in
open Classical in
/-- **An available family is available with every family of its group and with
its constructors.** One retained declaration owns the group. -/
theorem source_group (old : Admits prior Γ) (small : Admits kept Δ)
    (shared : FamilyTransfer.Shared Γ Δ) (fresh : ∀ c ∈ p.constants, Fresh Γ c.index)
    (filter : dst.entries = src.entries.filter (fun e => decide (HasType Δ e.index))) :
    ∀ i cv caps, AvailableName Δ p i → src.environment.find? i = some (.indInfo cv caps) →
      ∀ c ∈ caps.all ++ caps.ctors, AvailableName Δ p c := by
  intro i cv caps available found c listed
  obtain ⟨e, mem, record, _⟩ := available_entry fresh filter available found
  cases e with
  | typeOnly | ctor | «alias» | definition => cases record
  | former g m =>
    obtain ⟨_, _, group, _, _⟩ := dst.valid _ mem
    cases record
    rcases List.mem_append.mp listed with family | constructor
    · obtain ⟨x, member, rfl⟩ := List.mem_map.mp family
      obtain ⟨d, retained, _, owns⟩ := group_owner group
      exact name_slot.mpr (.inl ((K.History.Projection.typed_iff small _).mpr
        ⟨d, retained, owns x member⟩))
    · obtain ⟨x, member, rfl⟩ := List.mem_map.mp constructor
      obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨nf, ctor⟩ := dst.complete _ mem g m rfl j x get
      obtain ⟨⟨q, type⟩, _⟩ := dst.valid _ ctor
      exact name_slot.mpr (.inl ⟨_, _, _, type⟩)

end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.source_view
#print axioms VLean.EndToEnd.Selection.Nested.source_group
