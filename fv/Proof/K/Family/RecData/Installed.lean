import Proof.K.Family.RecData.Published

/-! A history that contains the block of a recursor has the data of the
recursor. No later admission removes a RecData or RecK fact. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Core Core.Families Core.Admission TermAdmission

/-- The recursor `i` belongs to the declaration, with this prefix and index
count. -/
def Records (i pre ni : Nat) : Declaration → Prop
  | .family b => BlockRecord b i pre ni
  | .nested p => NestedRecord p i pre ni
  | _ => False

/-- The recursor `i` belongs to the declaration and has the K rule. -/
def RecordsK (i np : Nat) : Declaration → Prop
  | .family b => BlockK b i np
  | _ => False

/-- The recursor facts of the first context are facts of the second. -/
def Keeps (Γ Δ : Context) : Prop :=
  (∀ i pre ni q, Γ.1.recData i pre ni q → Δ.1.recData i pre ni q) ∧
    ∀ i np q, Γ.2.recK i np q → Δ.2.recK i np q

private theorem keeps_quotient (Γ : Context) (d : QuotientEntry) : Keeps Γ (publishQuotient Γ d) := by
  cases part : d.part <;> simp only [publishQuotient, part] <;>
    exact ⟨fun _ _ _ _ h => h, fun _ _ _ h => h⟩

/-- A step keeps the facts, and the new declaration adds its own. -/
private theorem step {d : Declaration} {ds : List Declaration} {Δ : Context} (run : Admits (d :: ds) Δ) :
    ∃ Γ, Admits ds Γ ∧ Keeps Γ Δ ∧ (∀ i pre ni q, Records i pre ni d → Δ.1.recData i pre ni q) ∧
      ∀ i np q, RecordsK i np d → Δ.2.recK i np q := by
  cases run with
  | point previous _ step =>
    cases step
    exact ⟨_, previous, ⟨fun _ _ _ _ h => h, fun _ _ _ h => h⟩, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  | quotient previous _ step =>
    cases step
    exact ⟨_, previous, keeps_quotient _ _, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  | family previous _ _ _ step =>
    obtain ⟨rfl, _⟩ := FamilySoundness.NestedPublicContextFold.familyStep_published step
    exact ⟨_, previous, ⟨fun _ _ _ _ h => .inl h, fun _ _ _ h => .inl h⟩,
      fun _ _ _ q h => h.recData _ _ q, fun _ _ q h => h.recK _ _ q⟩
  | nested previous _ _ step =>
    have same := step.publication
    subst same
    exact ⟨_, previous, ⟨fun _ _ _ _ h => .inl h, fun _ _ _ h => .inl h⟩,
      fun _ _ _ q h => h.recData _ _ q, fun _ _ _ h => h.elim⟩

theorem recData_of_records {d : Declaration} {i pre ni q : Nat} (records : Records i pre ni d) :
    ∀ {ds : List Declaration} {Γ : Context}, Admits ds Γ → d ∈ ds → Γ.1.recData i pre ni q
  | [], _, _, mem => (List.not_mem_nil mem).elim
  | _ :: _, _, run, mem => by
    obtain ⟨_, previous, keeps, own, _⟩ := step run
    rcases List.mem_cons.mp mem with rfl | older
    · exact own _ _ _ _ records
    · exact keeps.1 _ _ _ _ (recData_of_records records previous older)

theorem recK_of_records {d : Declaration} {i np q : Nat} (records : RecordsK i np d) :
    ∀ {ds : List Declaration} {Γ : Context}, Admits ds Γ → d ∈ ds → Γ.2.recK i np q
  | [], _, _, mem => (List.not_mem_nil mem).elim
  | _ :: _, _, run, mem => by
    obtain ⟨_, previous, keeps, _, own⟩ := step run
    rcases List.mem_cons.mp mem with rfl | older
    · exact own _ _ _ records
    · exact keeps.2 _ _ _ (recK_of_records records previous older)

end VLean.K.Family.RecData
