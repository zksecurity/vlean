import Proof.K.History.PackageKinds

/-! A slot's kind, eliminator flag and inductive role after publication.
The premise on the type rules out an unrelated row for a future declaration. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl Core Core.Families Core.Admission TermAdmission
open FamilySoundness.NestedPublicContextFold
open FamilySoundness.NestedPublicSourceCertificate (Fact)
open private RoleRead Batch.role_read from Proof.K.History.PackageKinds

def slotMeaning (k : F) : SlotKind :=
  match k.val with
  | 0 => .axiomSlot
  | 1 => .definition
  | 2 => .theoremSlot
  | 3 => .opaqueSlot
  | 5 => .ctorSlot
  | 6 => .recursorSlot
  | 8 => .quotMkSlot
  | 9 => .quotLiftSlot
  | 10 => .quotIndSlot
  | _ => .other

def slotEliminator (k : F) : Bool := k == 6 || k == 9 || k == 10

private def Observations (facts : List Fact) (i : Nat) (k : F) : Prop :=
  .kind i (slotMeaning k) ∈ facts ∧ .elim i (slotEliminator k) ∈ facts ∧
  (k = 4 → .isInd i ∈ facts)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {k : F} {i : Nat}
local notation "refs" => Judgment.references log ids.slot

private theorem Observations.mono {f g : List Fact}
    (obs : Observations f i k) (sub : f ⊆ g) : Observations g i k :=
  ⟨sub obs.1, sub obs.2.1, fun h => sub (obs.2.2 h)⟩

private theorem family_observations {b : Block} {roles : Roles}
    (bound : Point.BoundFamily log refs b) (read : RoleRead log ids i k)
    {e : Core.Families.Entry} (mem : e ∈ b.entries) (same : e.constant.index = i) :
    Observations (familyFacts roles b) i k := by
  subst i
  have eq := read (bound e mem) (by decide)
  refine Observations.mono (f := entryFacts roles b e) ?_
    (fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, mem, h⟩))
  cases pos : e.position <;>
    simp only [Point.familyRole, pos, ite_true] at eq <;> subst k <;>
    simp [Observations, entryFacts, Core.Families.Entry.kind, isRecursorPos, pos,
      show (4 : F) + 0 = 4 by decide, show (4 : F) + 1 = 5 by decide, show (4 : F) + 2 = 6 by decide,
      slotMeaning, slotEliminator]

private def PointRead (log : J0.Log) (ids : Assignment) (i : Nat) (k : F) : Prop :=
  ∀ {addr p}, Point.Binding log (Judgment.references log ids.slot) addr p →
    p.index = i → Point.tag p.value = k + 48

private theorem observations {decl : Declaration} {name : ConLeche.Name}
    (roles : Roles) (bound : Point.BoundDeclaration log refs decl)
    (read : RoleRead log ids i k) (pRead : PointRead log ids i k)
    (entry : (i, name) ∈ decl.constants) :
    Observations (declFacts roles decl) i k := by
  cases decl with
  | point p =>
    obtain ⟨addr, binding⟩ := bound
    simp only [Declaration.constants, List.mem_singleton, Prod.mk.injEq] at entry
    have eq := pRead binding entry.1.symm
    rw [entry.1]
    cases h : p.value <;> simp only [Point.tag, h] at eq
    all_goals
      first
      | have ek : k = 0 := add_right_cancel (b := (48 : F)) eq.symm
      | have ek : k = 1 := add_right_cancel (b := (48 : F)) eq.symm
      | have ek : k = 2 := add_right_cancel (b := (48 : F)) eq.symm
      | have ek : k = 3 := add_right_cancel (b := (48 : F)) eq.symm
      subst k
      simp [Observations, declFacts, pointFacts, publishFacts, h, PointValue.kind, slotMeaning,
        slotEliminator]
  | quotient d =>
    simp only [Declaration.constants, List.mem_singleton, Prod.mk.injEq] at entry
    rw [entry.1] at read ⊢
    have eq := read bound (by decide)
    cases h : d.part <;>
      simp only [Point.quotientRole, h, ite_eq_right (by decide : (56 : F) ≠ 54)] at eq <;>
      subst k <;> simp [Observations, declFacts, quotFacts, h, publishFacts, slotMeaning,
        slotEliminator]
  | family b =>
    obtain ⟨e, mem, h⟩ := List.mem_map.mp entry
    exact family_observations bound read mem (congrArg Prod.fst h)
  | nested p =>
    simp only [Declaration.constants, Nested.PublicBlock.constants, List.map_append,
      List.mem_append, List.map_map] at entry
    rcases entry with e | e
    · obtain ⟨a, mem, h⟩ := List.mem_map.mp e
      exact (family_observations (roles := roles) bound.1 read mem (congrArg Prod.fst h)).mono
        (fun _ t => List.mem_append_right _ t)
    · obtain ⟨a, mem, h⟩ := List.mem_map.mp e
      have idx : a.constant.index = i := congrArg Prod.fst h
      subst i
      have eq := read (bound.2 a mem) (by decide)
      have k6 : k = 6 := eq
      subst k
      refine Observations.mono (f := auxFacts p) ?_ (fun _ t => List.mem_append_left _ t)
      refine ⟨List.mem_flatMap.mpr ⟨a, mem, ?_⟩, List.mem_flatMap.mpr ⟨a, mem, ?_⟩, fun bad => absurd bad (by decide : (6 : F) ≠ 4)⟩ <;>
        simp [slotMeaning, slotEliminator]

private theorem listed {d : Declaration} (mem : d ∈ ds) :
    ∃ roles, declFacts roles d ⊆ foldFacts ds := by
  induction ds with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨_, fun _ h => List.mem_append_left _ h⟩
    obtain ⟨roles, sub⟩ := ih earlier
    exact ⟨roles, fun _ h => List.mem_append_right _ (sub h)⟩

theorem Batch.published_kind (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) {id : F} {tail : List F}
    (read : ((7, id :: k :: tail), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot id)) :
    Γ.1.kind ((b.localReader ids).slot id) = slotMeaning k ∧
    Γ.1.eliminator ((b.localReader ids).slot id) = slotEliminator k ∧
    (k = 4 → Γ.2.isInd ((b.localReader ids).slot id) = true) := by
  let addr := Address.read b.w.traces id
  obtain ⟨name, entry⟩ := (typeInHistory ok.reaches (ids.slot addr)).mp typed
  obtain ⟨d, mem, item⟩ := List.mem_flatMap.mp entry
  obtain ⟨roles, sub⟩ := listed mem
  have points : PointRead log ids (ids.slot addr) k := by
    intro address p binding same
    have eq : addr = address := ids.distinct (same.symm.trans binding.index)
    obtain ⟨_, _, _, _, opened, _⟩ := binding.fields
    have code : Slot.Kind.tag log addr = Point.tag p.value := by
      rw [eq, Slot.Kind.tag, Expressions.blocks_of_absorb setup.good opened]
      rfl
    obtain ⟨_, replay⟩ := setup.replay
    rw [← code]
    apply Slot.Kind.point_kind b.evaluated layout.points layout.judgments.declarations
      layout.importKinds layout.grouped layout.addresses replay b.logged setup.good b.producers read
    rw [code]
    cases p.value <;> simp only [Point.tag] <;> decide
  have facts := (observations roles (ok.recorded.bound mem)
    (Batch.role_read b layout setup ids read) points item).mono sub
  have holds := (admits_inv ok.reaches).1
  exact ⟨holds _ facts.1, holds _ facts.2.1, fun h => holds _ (facts.2.2 h)⟩

end VLean.K.History
