import Proof.K.History.PublishedKinds
import Proof.K.History.PackageKinds
import Proof.K.History.PointKinds
import Proof.K.Nested.Formation.Sources
import Proof.K.Nested.View.Negative

/-! Recover the block and the entry behind each inductive or constructor
observation. Its location in the address fixes the slot kind in a batch
even if that batch only asks for a negative declaration view. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Families Core.Admission
open FamilySoundness.NestedSourceEnv (Origin former_entry ctor_entry)
open FamilySoundness.NestedPublicContextFold (familyStep_published)
open private RoleRead Batch.role_read from Proof.K.History.PackageKinds

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {i : Nat}

structure Origins (ds : List Declaration) (Γ : Context) : Prop where
  ind : ∀ {i np ni nc flag}, Γ.2.indData i np ni nc flag →
    ∃ b, Origin ds b ∧ ∃ m ∈ b.members, m.former.index = i ∧ np = b.numParams ∧
      ni = m.numIndices ∧ nc = m.ctors.length ∧ flag = b.recursive.toNat
  ctor : ∀ {i p j}, Γ.2.ctorOf i p j →
    ∃ b, Origin ds b ∧ ∃ m ∈ b.members, ∃ d, m.ctors[j]? = some d ∧
      m.former.index = p ∧ d.index = i

private theorem earlier {d : Declaration} {b : Block} (h : Origin ds b) :
    Origin (d :: ds) b := by
  rcases h with mem | ⟨p, mem, rfl⟩
  · exact .inl (List.mem_cons_of_mem _ mem)
  · exact .inr ⟨p, List.mem_cons_of_mem _ mem, rfl⟩

private theorem Origins.extend (h : Origins ds Γ) (d : Declaration) : Origins (d :: ds) Γ where
  ind data := by
    obtain ⟨b, old, found⟩ := h.ind data
    exact ⟨b, earlier old, found⟩
  ctor data := by
    obtain ⟨b, old, found⟩ := h.ctor data
    exact ⟨b, earlier old, found⟩

private theorem Origins.add (h : Origins ds Γ) {b : Block} (roles : Roles) (mem : Origin ds b) :
    Origins ds (published roles Γ b) where
  ind data := by
    rcases data with past | here
    · exact h.ind past
    · exact ⟨b, mem, here⟩
  ctor data := by
    rcases data with past | here
    · exact h.ctor past
    · exact ⟨b, mem, here⟩

theorem origins_of_admits (ok : Admits ds Γ) : Origins ds Γ := by
  induction ok with
  | empty => exact ⟨fun h => h.elim, fun h => h.elim⟩
  | point _ _ step ih =>
    cases step
    exact ⟨(ih.extend _).ind, (ih.extend _).ctor⟩
  | quotient _ _ step ih =>
    cases step
    exact ⟨(ih.extend _).ind, (ih.extend _).ctor⟩
  | family _ _ _ _ step ih =>
    obtain ⟨rfl, _⟩ := familyStep_published step
    exact (ih.extend _).add _ (.inl List.mem_cons_self)
  | @nested prior before after p _ _ _ _ _ step ih =>
    rw [step.publication]
    have present : Origin (.nested p :: prior) p.original := .inr ⟨p, List.mem_cons_self, rfl⟩
    have old := ih.extend (.nested p)
    exact ⟨(old.add (Reserved.roles (canonical prior)) present).ind, (old.add (Reserved.roles (canonical prior)) present).ctor⟩

theorem Admitted.bound_origin (ok : Admitted ids log ds Γ) {b : Block} (h : Origin ds b) :
    Point.BoundFamily log (Judgment.references log ids.slot) b := by
  rcases h with mem | ⟨p, mem, rfl⟩
  · exact ok.recorded.bound mem
  · exact (ok.recorded.bound mem).1

namespace Batch
variable (b : Batch key params log) {id code : F} {tail : List F}

theorem former_code (layout : Layout key) (setup : Setup params log) (ok : Admitted ids log ds Γ)
    (read : ((7, id :: code :: tail), (1 : F)) ∈ b.events) {np ni nc flag : Nat}
    (ind : Γ.2.indData ((b.localReader ids).slot id) np ni nc flag) : code = 4 := by
  obtain ⟨B, origin, m, inside, same, _⟩ := (origins_of_admits ok.reaches).ind ind
  obtain ⟨j, at_⟩ := List.getElem?_of_mem inside
  have location : Point.PackageMember log (Judgment.references log ids.slot) m.former.index 54 0 :=
    ok.bound_origin origin _ (former_entry at_)
  rw [same] at location
  exact Batch.role_read b layout setup ids read location (by decide)

theorem constructor_code (layout : Layout key) (setup : Setup params log) (ok : Admitted ids log ds Γ)
    (read : ((7, id :: code :: tail), (1 : F)) ∈ b.events) {p j : Nat}
    (ctor : Γ.2.ctorOf ((b.localReader ids).slot id) p j) : code = 5 := by
  obtain ⟨B, origin, m, inside, k, hk, _, same⟩ := (origins_of_admits ok.reaches).ctor ctor
  obtain ⟨j, at_⟩ := List.getElem?_of_mem inside
  have location : Point.PackageMember log (Judgment.references log ids.slot) k.index 54 1 :=
    ok.bound_origin origin _ (ctor_entry at_ hk)
  rw [same] at location
  exact Batch.role_read b layout setup ids read location (by decide)

open private ordinary from Proof.K.History.PointKinds

theorem definition_code (layout : Layout key) (setup : Setup params log) (ok : Admitted ids log ds Γ)
    (read : ((7, id :: code :: tail), (1 : F)) ∈ b.events)
    (defn : Γ.1.kind ((b.localReader ids).slot id) = .definition) : code = 1 := by
  have visible : Γ.1.isDefOrThm ((b.localReader ids).slot id) = true := by
    simp [Core.Environment.isDefOrThm, defn]
  obtain ⟨p, mem, same, _⟩ := ordinary ok.reaches _ visible
  have typed : TermAdmission.HasType Γ ((b.localReader ids).slot id) := by
    rw [← same]
    exact (TermAdmission.typeInHistory ok.reaches _).mpr
      ⟨_, List.mem_flatMap.mpr ⟨.point p, mem, List.mem_singleton_self _⟩⟩
  have observed := (b.published_kind layout setup ok read typed).1
  rcases b.slotKinds layout setup ok layout.importKinds layout.grouped read visible with h | h
  · exact h
  · rw [defn, h] at observed
    exact (by decide : Core.SlotKind.definition ≠ slotMeaning 2) observed |>.elim

/-- At the start of a block a negative view may reject a late publication.
The other branches follow from the roles of the actual published entries. -/
theorem negativeReads (layout : Layout key) (setup : Setup params log) (ok : Admitted ids log ds Γ)
    {first : Nat} {entries : List Core.Families.Nested.PublicCheck.SourceEntry}
    (early : ∀ {i kind u ty v hasValue ax rank tail n t q},
      ((7, i :: kind :: u :: ty :: v :: hasValue :: ax :: rank :: tail), (1 : F)) ∈ b.events →
      Γ.1.constType ((b.localReader ids).slot i) n t q →
      ∀ e ∈ entries, e.index = (b.localReader ids).slot i → rank.val < first) :
    K.Nested.View.NegativeReads (b.localReader ids) b.events Γ first entries where
  ind := fun read => b.former_code layout setup ok read
  ctor := fun read => b.constructor_code layout setup ok read
  defn := fun read => b.definition_code layout setup ok read
  published := early

end Batch
end VLean.K.History
