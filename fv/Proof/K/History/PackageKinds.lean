import Proof.K.History.Batch

/-! Constructors and eliminators are properties of a published slot.
The slot's address fixes the package role for all the batches that read it. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Families Core.Admission
open FamilySoundness.NestedPublicContextFold

private def Observed (env : Environment) (i : Nat) (k : F) : Prop :=
  (env.kind i = .ctorSlot → k = 5) ∧
  (env.eliminator i = true → k = 6 ∨ k = 9 ∨ k = 10)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {k : F} {i : Nat}
local notation "refs" => Judgment.references log ids.slot

private def RoleRead (log : J0.Log) (ids : Assignment) (i : Nat) (k : F) : Prop :=
  ∀ {tag role : F}, Point.PackageMember log (Judgment.references log ids.slot) i tag role →
    tag ∈ ([54, 56] : List F) → k = (if tag = 54 then 4 else 7) + role

private theorem published_roles {b : Block} {roles : Roles}
    (prior : Observed Γ.1 i k) (bound : Point.BoundFamily log refs b)
    (read : RoleRead log ids i k) : Observed (published roles Γ b).1 i k := by
  simp only [Observed, published, withTypes]
  cases found : b.entries.find? (fun e => e.constant.index == i) with
  | none => exact prior
  | some e =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun c : Core.Families.Entry => c.constant.index == i) found)
    have mem := bound e (List.mem_of_find?_eq_some found)
    rw [same] at mem
    have eq := read mem (by decide)
    cases pos : e.position <;>
      simp only [Point.familyRole, Core.Families.Entry.kind, Option.map_some, Option.getD_some, pos] at eq ⊢ <;>
      subst k <;> decide

private theorem observed (history : Admits ds Γ)
    (bound : ∀ {d}, d ∈ ds → Point.BoundDeclaration log refs d)
    (read : RoleRead log ids i k) : Observed Γ.1 i k := by
  induction history with
  | empty => simp [Observed, Core.Admission.empty]
  | @point prior before after d _ _ step ih =>
    cases step
    by_cases same : i = d.index
    · cases h : d.value <;> simp [Observed, publishPoint, publish, same, h, PointValue.kind]
    · simpa [Observed, publishPoint, publish, same] using
        ih (fun mem => bound (List.mem_cons_of_mem _ mem))
  | @quotient prior before after d _ _ step ih =>
    cases step
    by_cases same : i = d.index
    · have mem : Point.PackageMember log refs d.index 56 (Point.quotientRole d.part) :=
        bound List.mem_cons_self
      rw [← same] at mem
      have eq := read mem (by decide)
      cases h : d.part <;>
        simp only [Observed, publishQuotient, publish, same, h, Point.quotientRole, ite_true] at eq ⊢ <;>
        subst k <;> decide
    · cases h : d.part <;> simpa [Observed, publishQuotient, publish, h, same] using
        ih (fun mem => bound (List.mem_cons_of_mem _ mem))
  | family _ _ _ _ step ih =>
    obtain ⟨rfl, _⟩ := familyStep_published step
    exact published_roles (ih fun mem => bound (List.mem_cons_of_mem _ mem))
      (bound List.mem_cons_self) read
  | @nested prior before after p _ _ _ _ _ step ih =>
    rw [step.publication]
    have members : Point.BoundDeclaration log refs (.nested p) := bound List.mem_cons_self
    simp only [Observed, Nested.PublicBlock.published, Nested.PublicBlock.auxTypes]
    cases found : p.auxiliary.find? (fun e => e.constant.index == i) with
    | none =>
      exact published_roles (ih fun mem => bound (List.mem_cons_of_mem _ mem)) members.1 read
    | some e =>
      have same := beq_iff_eq.mp (List.find?_some
        (p := fun c : Nested.RecursorRecord => c.constant.index == i) found)
      have mem := members.2 e (List.mem_of_find?_eq_some found)
      rw [same] at mem
      have eq := read mem (by decide)
      subst k
      simp only [Option.map_some, Option.getD_some]
      decide

namespace Batch

variable (b : Batch key params log)

private theorem role_read (layout : Layout key) (setup : Setup params log) (ids : Assignment)
    {id : F} {tail : List F}
    (read : ((7, id :: k :: tail), (1 : F)) ∈ b.events) :
    RoleRead log ids (ids.slot (Address.read b.w.traces id)) k := by
  obtain ⟨_, replay⟩ := setup.replay
  intro tag role owner ok
  obtain ⟨a, same, header, rest, opened⟩ := owner
  have eq : Address.read b.w.traces id = a := ids.distinct same
  have package : Slot.Kind.tag log (Address.read b.w.traces id) ∈ ([54,56] : List F) := by
    rw [eq, Slot.Kind.tag, Expressions.blocks_of_absorb setup.good opened]
    exact ok
  have kind := Slot.Kind.package_kind b.evaluated layout.judgments.declarations
    layout.importKinds layout.grouped layout.groupedSlots layout.addresses layout.groupedExports
    layout.judgments.arrays layout.judgments.get layout.quotientRows
    (Bool.and_eq_true_iff.mp layout.judgments.constants).2
    (Judgment.Routing.of_batch b.evaluated layout.points.judgments layout.points.ranks)
    replay b.logged setup.good setup.functional b.producers read package
  rw [kind, eq, Slot.Kind.packageKind, Slot.Kind.tag, Expressions.blocks_of_absorb setup.good opened]
  rfl

theorem constructor_kind (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) {id : F} {tail : List F}
    (read : ((7, id :: k :: tail), (1 : F)) ∈ b.events)
    (ctor : Γ.1.kind ((b.localReader ids).slot id) = .ctorSlot) : k = 5 :=
  (observed ok.reaches ok.recorded.bound (b.role_read layout setup ids read)).1 ctor

theorem eliminator_kind (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) {trace : Trace} {j : Nat} {id : F} {tail : List F}
    (row : Stores.ReadAt b.w.traces .slot trace j id (k :: tail))
    (elim : Γ.1.eliminator (ids.slot ((k :: tail).drop 15)) = true) :
    k = 6 ∨ k = 9 ∨ k = 10 := by
  have read := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations row
  rw [← NatOp.read_row b.evaluated row] at elim
  exact (observed ok.reaches ok.recorded.bound (b.role_read layout setup ids read)).2 elim

end Batch
end VLean.K.History
