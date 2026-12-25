import Proof.K.Slot.FamilyIds
import Proof.K.History.RankReads
import Proof.K.History.Direct
import Proof.K.History.NestedPackage
import Proof.K.History.Quotient
import Proof.K.History.Staged

/-! The package step of the admission history. Every package is served
by a declaration in the old history or by checking its admission at the
current cut. Earlier packages remain available after each extension. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Expressions Core Core.Admission Core.Families

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {ds : List Declaration} {Γ : Context} {limit n : Nat}

structure PackageChecks (key : OracleCircuit) : Prop where
  interfaces : Slot.FamilyIds.Checks key
  spans : Quotient.checkSpans key = true
  staged : StagedChecks key
  direct : Direct.Checks key
  nested : NestedChecks key

/-- At the last cut, include exports even when no later row in this batch
asks for them. At a point declaration use only strictly earlier ranks. -/
structure Prefix (ids : Assignment) (ds : List Declaration) (Γ : Context) (limit n : Nat) :
    Prop where
  cut : b.Cut limit
  reaches : n < limit ∨ limit = 2 ^ 28 ∧ n = limit
  valid : Admitted ids log ds Γ
  imports : Supplies ids log ds b.events
  before : b.Earlier ids ds limit
  past : b.Covered ids ds n

/-- The obligations on a new block concern its own slots, staging
contexts and the history it extends. Selection of the export, recovery
of its block and interpretation of its rules are done here. -/
structure PackageInputs (ids : Assignment) : Prop where
  quotient : b.QuotientConditions ids
  staged : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {i r es},
    Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group i r →
    Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es →
    (cell r.cur 90).val ≤ n →
    Declaration.family (b.familyBlock ids r es) ∈ ds ∨ b.StagedInputs ids ds Γ r es
  direct : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {x : Package b},
    x.Needed n → ∀ s : Direct.Decoded b ids, Direct.Serves x s → s.last.val ≤ n →
      Declaration.family s.block ∈ ds ∨ Direct.Inputs ids ds Γ s
  nested : ∀ {ds Γ limit n}, b.Prefix ids ds Γ limit n → ∀ {j r H},
    Nested.Header.Row key params b.w.publicValues b.w.traces b.events Nested.Header.hdr j r →
    Nested.Header.Recovers key params b.w.publicValues b.w.traces b.events r H →
    Nested.Publication.Certified b.events r → (cell r.cur 167).val ≤ n →
    Declaration.nested (b.nestedBlock ids H r) ∈ ds ∨ b.NestedInputs ids ds Γ r H

theorem conditions_of_observed (layout : Layout key) (setup : Setup params log)
    (checks : PackageChecks key) (policy : b.Authorizes ids)
    (observations : ∀ {ds Γ}, Admitted ids log ds Γ → Supplies ids log ds b.events →
      b.Observed ids Γ) : b.Conditions ids := by
  refine ⟨policy, fun ok imports => ⟨_, b.pending_of_observed ids ?_ (observations ok imports)⟩⟩
  exact b.local_injective ids layout setup checks.nested.identity
    (b.familyIds layout setup checks.nested.identity.names checks.interfaces)

theorem step_of_packages (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
    (backed : Backing key params log b.events) (named : EndToEnd.Pins.Named params ids)
    (shared : b.Conditions ids) (inputs : b.PackageInputs ids)
    (cut : b.Cut limit) (reaches : n < limit ∨ limit = 2 ^ 28 ∧ n = limit) :
    b.StepAt ids limit n := by
  have families : b.FamilyIds := b.familyIds layout setup checks.nested.identity.names checks.interfaces
  have le : n ≤ limit := reaches.elim Nat.le_of_lt (fun h => h.2.le)
  apply b.stepAt_of_grouped layout setup checks.nested.members checks.spans named inputs.quotient shared le
  intro ds Γ valid imports before past x air need
  have front : b.Prefix ids ds Γ limit n := ⟨cut, reaches, valid, imports, before, past⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at air
  rcases air with staged | direct | ctor | nested
  · exact b.staged_package ids layout setup checks.staged backed named families valid
      x staged need (inputs.staged front)
  · exact Direct.direct_package layout setup checks.direct backed named families valid x
      (.inl direct) need le (fun s served rank _ => inputs.direct front need s served rank)
  · exact Direct.direct_package layout setup checks.direct backed named families valid x
      (.inr ctor) need le (fun s served rank _ => inputs.direct front need s served rank)
  · exact b.nested_package ids layout setup checks.nested named families valid imports shared before
      past le x nested need (inputs.nested front)

theorem install_of_packages (layout : Layout key) (setup : Setup params log)
    (checks : PackageChecks key) (backed : Backing key params log b.events)
    (named : EndToEnd.Pins.Named params ids)
    (shared : b.Conditions ids) (inputs : b.PackageInputs ids) : b.Install ids :=
  install_of_steps (b.step_of_packages ids layout setup checks backed named shared inputs)

end VLean.K.History.Batch
