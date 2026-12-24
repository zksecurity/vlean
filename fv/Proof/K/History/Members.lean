import Proof.K.Point.Quotient.Rows
import Proof.K.History.Completed
import Proof.K.GroupedExport

/-! A package publishes its member types once. Local type reads and
later consumers of exported entries use those same declarations. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core.Admission
open Core.Families (Context)
open FamilySoundness.NestedPublicContextFold
open ExportCore (Route ActiveRow ProviderRow)
open GroupedExport (Declared)

/-- The circuit compares ranks at each use. The published environment
has already checked the declaration and accepts every rank argument. -/
theorem type_at_rank {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    {i u : Nat} {t : VLean.Expr} {q : Nat} (h : Γ.1.constType i u t q) (k : Nat) :
    Γ.1.constType i u t k := by
  induction ok with
  | empty => contradiction
  | point _ _ step ih =>
    cases step
    exact h.imp_left ih
  | @quotient _ _ _ d _ _ step ih =>
    cases step
    cases hp : d.part <;> simp only [publishQuotient, hp, publish] at h ⊢ <;>
      exact h.imp_left ih
  | family _ _ _ _ step ih =>
    obtain ⟨rfl, _⟩ := familyStep_published step
    exact h.imp_left ih
  | nested _ _ _ step ih =>
    have pub := step.publication
    subst pub
    exact h.imp_left fun mid => mid.imp_left ih

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds later : List Declaration} {Γ : Context} {limit : Nat}

theorem extend_declared {i u : Nat} {t : VLean.Expr}
    (shown : Declared ds i u t) (inc : List.IsSuffix ds later) : Declared later i u t := by
  obtain ⟨added, rfl⟩ := inc
  apply Declared.published
  induction added with
  | nil => exact shown.fact
  | cons _ _ ih => exact List.mem_append_right _ ih

structure MemberChecks (key : OracleCircuit) : Prop where
  points : Completed.checkPoints key = true
  stages : Completed.checkStages key = true
  spans : Spans.checkInventory key = true
  grouped : GroupedExport.checkInventory key = true
  quotient : Point.Quotient.checkInventory key = true

namespace Batch
variable (b : Batch key params log)

/-- For a partial history only the locally requested package members
with a completed admission are needed. At the final cut it is also
possible to export a member with no local user. -/
def Members (ids : Assignment) (ds : List Declaration) (limit : Nat) : Prop :=
  ∀ {route : Route} {a : Air} {r : Frame} {out : List Event} {kind arity ty : F} {rest : List F},
    a ∈ key.circuit.airs → ActiveRow route a params r out b.events →
    route.air ∈ [211,212,213,214,242] →
    let id := cell r.cur route.occurrence
    ((7, id :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events →
    ((∃ v hasValue ax last tail, rest = v :: hasValue :: ax :: last :: tail ∧ last.val < limit ∧
        Slot.SourceRow key params b.events 26 id [last] route a r out) ∨
      (limit = 2 ^ 28 ∧ ∃ bus index core, ProviderRow route a params r out b.events bus index core)) →
    Declared ds (ids.slot (route.entry params r).address) arity.val
      (Expressions.readExpr (b.localReader ids) b.w.traces ty)

theorem Members.extend (members : b.Members ids ds limit) (inc : List.IsSuffix ds later) :
    b.Members ids later limit := by
  intro route a r out kind arity ty rest mem act package id read use
  exact extend_declared (members mem act package read use) inc

theorem stable_of_members (checks : MemberChecks key) (cut : b.Cut limit)
    (members : b.Members ids ds limit) : b.StableBlocks ids ds limit := by
  intro later Δ inc ok target same id arity ty rank kind value hasValue ax last tail route a r out
    selected _ read _ below _ _ available source address _ _
  have finalRank := cut.last_lt_of_available b checks.points checks.stages checks.spans available below
  have named := source.slot
  have sent : ((7, cell r.cur route.occurrence :: kind :: arity :: ty :: value :: hasValue ::
      ax :: last :: tail), (1 : F)) ∈ b.events := by rw [named]; exact read
  have complete := members source.member source.active selected sent
    (.inl ⟨_, _, _, _, _, rfl, finalRank, by rw [named]; exact source⟩)
  have old := (admits_inv ok.reaches).1 _ (extend_declared complete inc).fact
  rw [same]
  change Δ.1.constType (ids.slot (Address.read b.w.traces id)) _ _ _
  rw [address]
  exact type_at_rank ok.reaches old _

/-- Install completed packages in a history. Only their declarations
need to be carried to later cuts, independently of any later judgment. -/
def Install (ids : Assignment) : Prop :=
  ∀ {ds Γ n}, b.Cut n → Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds n → ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧
      b.Members ids later n

theorem packages_of_install (checks : MemberChecks key) (install : b.Install ids) :
    b.Packages ids := by
  intro ds Γ n cut ok inputs before
  obtain ⟨after, Δ, inc, valid, members⟩ := install cut ok inputs before
  exact ⟨after, Δ, inc, valid, b.stable_of_members checks cut members⟩

theorem serve_grouped (layout : Layout key) (setup : Setup params log)
    (checks : MemberChecks key) (functional : J0.Functional log)
    {route : Route} {a : Air} {r : Frame} {out : List Event} {bus : Nat} {index : F} {core : J0.Digest}
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out b.events bus index core)
    (grouped : route.air ∈ [212,213,214,242])
    (members : b.Members ids ds (2 ^ 28)) :
    Serves ids log ds core := by
  obtain ⟨_, replay⟩ := setup.replay
  have seed := ExportCore.SetupLogged.of_replay ExportCore.layout_checked replay
  obtain ⟨_, _, read, _⟩ := GroupedExport.slot_of_grouped checks.grouped member provider
    (GroupedExport.columns_of_grouped provider.listed grouped)
  have declared := members member provider.active (List.mem_cons_of_mem 211 grouped)
    read (.inr ⟨rfl, _, _, _, provider⟩)
  intro later Δ inc ok target ag
  refine ⟨_, provider.core_hash seed b.logged, ?_⟩
  refine declaration_agrees layout setup member provider.active b.logged ?_ ok ag ?_
  · simp at grouped ⊢
    omega
  exact GroupedExport.entryMeaning_of_admits b.evaluated checks.grouped
    layout.judgments.arrays layout.judgments.get member provider grouped b.logged
    setup.good functional (b.store ids layout setup).external ok.reaches (extend_declared declared inc)

end Batch
end VLean.K.History
